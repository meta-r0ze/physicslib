import E8Transitions.RootHop

/-!
# Head-on conversion on the silent links

Use the link-phase coupling and second-order resolvent of tools/silent_light.py.
The input fields have the specified link amplitudes, without photon normalization.
The light rate m is supplied on shell. The full interacting time evolution
would also have to account for depletion of these input modes.
-/
noncomputable section
namespace E8Transitions.SilentPair
open Matrix E8Action ConcreteFermion PinAction RootHop SilentLight

/-- Momentum along the first axis. -/
def K (q : ℝ) : Fin 3 → ℝ := ![q,0,0]

/-- The two oriented link derivatives after including the midpoint phases.
Here x is the incoming momentum plus half the photon momentum, dotted with r. -/
theorem paired_link (x b : ℝ) (n : Fin 3 → ℝ) :
    (2 * Complex.I * b) •
      (Complex.exp (-((x : ℂ) * Complex.I)) • link 1 n -
       Complex.exp ((x : ℂ) * Complex.I) • (link 1 n)ᴴ) =
    ((-2 * b : ℝ) : ℂ) • ((Real.cos x : ℂ) • spatial n + (Real.sin x : ℂ) • beta) := by
  rw [link_back, link, show -((x : ℂ) * Complex.I) = (↑(-x : ℝ) * Complex.I) by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.sin_neg, Real.cos_neg]
  push_cast
  match_scalars <;> ring_nf <;> simp [Complex.I_sq]

/-- For an opposite pair of hops the momentum-dependent term is
2(sin x · spatial(r/√2) − cos x · β). In the first variation the midpoint
field combines the incoming and outgoing phases at x = (k+k')·r/2.
Both legs through the same intermediate momentum have this same midpoint. -/
def vertex (p : Fin 3) (q : ℝ) : Spin :=
  ∑ a, let x := q / 2 * (six a 0 : ℝ)
       ((-2 * six a p : ℝ) : ℂ) •
         ((Real.cos x : ℂ) • spatial (fun j => six a j / Real.sqrt 2) +
          (Real.sin x : ℂ) • beta)

/-- Recover the directed-hop expression with no trigonometric simplification. -/
theorem vertex_links (p : Fin 3) (q : ℝ) : vertex p q =
    ∑ a, let x := q / 2 * (six a 0 : ℝ)
         let S := link 1 (fun j => six a j / Real.sqrt 2)
         (2 * Complex.I * (six a p : ℝ)) •
           (Complex.exp (-((x : ℂ) * Complex.I)) • S -
            Complex.exp ((x : ℂ) * Complex.I) • Sᴴ) := by
  unfold vertex
  apply Finset.sum_congr rfl
  intro a _
  exact (paired_link _ _ _).symm

/-- The mixed second variation at zero total momentum. The two midpoint
phases cancel, and the odd part at rest vanishes. -/
def contact (p r : Fin 3) : Spin :=
  ∑ a, ((2 * six a p * six a r : ℝ) : ℂ) • beta

theorem contact_links (p r : Fin 3) : contact p r =
    ∑ a, let S := link 1 (fun j => six a j / Real.sqrt 2)
         ((-2 * six a p * six a r : ℝ) : ℂ) • (S + Sᴴ) := by
  unfold contact
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  rw [link_back, link]
  push_cast
  module

def H (m q : ℝ) := total (motion 1 (K q)) (lift 1 m (K q))
def omega (m q : ℝ) := rate (motion 1 (K q)) (lift 1 m (K q))

/-- The initial rate −m plus either incident rate m is zero. -/
def middle (m q : ℝ) : Spin := -((omega m q : ℂ)^2)⁻¹ • H m q

theorem middle_inverse {m : ℝ} (hm : 0 < m) (q : ℝ) :
    (-H m q) * middle m q = 1 ∧ middle m q * (-H m q) = 1 := by
  have pos : 0 < omega m q := lt_of_lt_of_le (show (0:ℝ) < 1*m by simpa using hm)
    (least (c := 1) zero_le_one hm.le (K q))
  have h : H m q * H m q = (omega m q : ℂ)^2 • (1 : Spin) := by
    simpa [H, omega] using rate_square (motion 1 (K q)) (lift 1 m (K q))
  have n : (omega m q : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  simp [middle, neg_smul, h, smul_smul, n]

/-- The contact and both orders, before selecting a spin. -/
def amplitude (m q : ℝ) : Spin := contact 1 2 +
  vertex 2 q * middle m q * vertex 1 q +
  vertex 1 (-q) * middle m (-q) * vertex 2 (-q)

def A (q : ℝ) := 2 * Real.sqrt 2 * (1 + Real.cos (q/2))

private theorem inv_two : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
  apply inv_eq_of_mul_eq_one_right
  rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

set_option maxHeartbeats 1500000 in
theorem transverse (q : ℝ) :
    vertex 1 q = -(A q : ℂ) • alpha 1 ∧ vertex 2 q = -(A q : ℂ) • alpha 2 := by
  constructor <;>
    simp [vertex, spatial, Fin.sum_univ_succ, six, A, div_eq_mul_inv, inv_two] <;>
    module

theorem no_contact : contact 1 2 = 0 := by
  simp [contact, six, Fin.sum_univ_succ]

theorem axis (q : ℝ) : motion 1 (K q) = K (4 * Real.sqrt 2 * Real.sin q) := by
  funext j
  fin_cases j <;> simp [motion, K, six, Fin.sum_univ_succ, div_eq_mul_inv, inv_two]
  ring

theorem even (m q : ℝ) : lift 1 m (K (-q)) = lift 1 m (K q) := by
  simp [lift, K, six, Fin.sum_univ_succ]

theorem same_rate (m q : ℝ) : omega m (-q) = omega m q := by
  unfold omega rate
  rw [axis, axis, even]
  simp [K, Fin.sum_univ_three]

theorem axis_H (m q : ℝ) : H m q =
    ((4 * Real.sqrt 2 * Real.sin q : ℝ) : ℂ) • alpha 0 +
    (lift 1 m (K q) : ℂ) • beta := by
  rw [H, total, axis]
  generalize 4 * Real.sqrt 2 * Real.sin q = u
  simp [spatial, K, Fin.sum_univ_three]

private theorem odd_product : alpha 2 * alpha 0 * alpha 1 - alpha 1 * alpha 0 * alpha 2 =
    (2 * Complex.I) • gamma := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [alpha, gamma] <;> ring

private theorem even_product : alpha 2 * beta * alpha 1 + alpha 1 * beta * alpha 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [alpha, beta]

/-- The odd terms reinforce and the two mass terms cancel. -/
theorem formula (m q : ℝ) : amplitude m q =
    (-Complex.I * ((2 * A q ^ 2 * (4 * Real.sqrt 2 * Real.sin q) / omega m q ^ 2 : ℝ) : ℂ)) • gamma := by
  have a : A (-q) = A q := by simp [A, neg_div]
  rw [amplitude, no_contact, (transverse q).1, (transverse q).2,
      (transverse (-q)).1, (transverse (-q)).2, a, middle, middle, same_rate,
      axis_H, axis_H, even, Real.sin_neg]
  have b := sub_eq_iff_eq_add.mp odd_product
  have c := eq_neg_of_add_eq_zero_left even_product
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, b, c]
  push_cast
  module

theorem positive {m q : ℝ} (hm : 0 < m) (hq : 0 < q) (hp : q < Real.pi) :
    0 < 2 * A q ^ 2 * (4 * Real.sqrt 2 * Real.sin q) / omega m q ^ 2 := by
  have s := Real.sin_pos_of_pos_of_lt_pi hq hp
  have c := Real.cos_pos_of_mem_Ioo (show q / 2 ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith, by linarith⟩)
  have o : 0 < omega m q := lt_of_lt_of_le (show (0:ℝ) < 1*m by simpa using hm)
    (least (c := 1) zero_le_one hm.le (K q))
  unfold A
  positivity

/-- Every lower rest spin is carried to an upper rest spin with the stated
norm ratio. In this wall basis γ reverses the sign of β. -/
theorem conversion {m q : ℝ} (hm : 0 < m) (hq : 0 < q) (hp : q < Real.pi)
    {v : Fin 4 → ℂ} (hv : v ≠ 0) (low : H m 0 *ᵥ v = -(m : ℂ) • v) :
    let w := amplitude m q *ᵥ v
    w ≠ 0 ∧ H m 0 *ᵥ w = (m : ℂ) • w ∧
    ‖w‖ = (2 * A q ^ 2 * (4 * Real.sqrt 2 * Real.sin q) / omega m q ^ 2) * ‖v‖ := by
  let B := 2 * A q ^ 2 * (4 * Real.sqrt 2 * Real.sin q) / omega m q ^ 2
  have pos : 0 < B := positive hm hq hp
  have h : H m 0 = (m : ℂ) • beta := by
    have z : K 0 = 0 := by funext i; fin_cases i <;> rfl
    rw [axis_H, z]; simp [lift]
  have anti : H m 0 * gamma = -(gamma * H m 0) := by
    rw [h, smul_mul_assoc, mul_smul_comm]
    have a : beta * gamma = -(gamma * beta) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [beta, gamma, Matrix.mul_apply, Fin.sum_univ_four]
    rw [a, smul_neg]
  have iso : ‖gamma *ᵥ v‖ = ‖v‖ := by
    rw [Pi.norm_def, Pi.norm_def]
    congr 2
    funext i
    fin_cases i <;> simp [gamma, mulVec, dotProduct, Fin.sum_univ_four]
  intro w
  have norm : ‖w‖ = B * ‖v‖ := by
    rw [show w = (-Complex.I * (B : ℂ)) • (gamma *ᵥ v) by simp only [w, formula, B, smul_mulVec],
      norm_smul, iso, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg pos.le]
  refine ⟨norm_pos_iff.mp (norm.symm ▸ mul_pos pos (norm_pos_iff.mpr hv) : 0 < ‖w‖), ?_, norm⟩
  have ha : H m 0 *ᵥ (gamma *ᵥ v) = (m : ℂ) • (gamma *ᵥ v) := by
    rw [mulVec_mulVec, anti, neg_mulVec, ← mulVec_mulVec, low, mulVec_smul, neg_smul, neg_neg]
  dsimp only [w]
  rw [formula, smul_mulVec, mulVec_smul, ha, smul_comm]

/-- Triangle stiffness in midpoint coordinates for momentum (q,0,0).
In the two triangles a=b+c the midpoints of a,b are separated by ±c/2,
and likewise for the other two pairs. The two phases sum to twice a cosine.
The incidence signs are + for a, − for b and c. -/
def stiffness (q : ℝ) (f : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  ∑ t, let (a,b,c) := triangle t
       let d := fun j => Real.cos (q / 2 * six j 0)
       2 * ((if i = a then f a - d c * f b - d b * f c else 0) +
            (if i = b then f b - d c * f a + d a * f c else 0) +
            (if i = c then f c - d b * f a + d a * f b else 0))

/-- The real coefficients after removing the midpoint phase. -/
def transverseField (p : Fin 3) (i : Fin 6) : ℝ := six i p

set_option maxHeartbeats 2000000 in
theorem light_mode (q : ℝ) {p : Fin 3} (hp : p = 1 ∨ p = 2) :
    stiffness q (transverseField p) =
      (4 * (1 - Real.cos (q/2))) • transverseField p := by
  funext i
  rcases hp with rfl | rfl <;> fin_cases i <;>
    simp [stiffness, triangle, transverseField, six, Fin.sum_univ_four] <;> ring

open PersistenceMechanics HeldRecord

/-- A scalar rest pulse loses the distinction between walls. Thus the
nonzero coefficient alone cannot imply held endpoints at every mass. -/
theorem half_turn {m : ℝ} (h : Real.sin m = 0) (v : Fin 4 → ℂ) (z : ℂ) :
    ¬ Held (OnePulse.pulse (H m 0)) z v wall := by
  have zero : K 0 = 0 := by funext i; fin_cases i <;> rfl
  have e : H m 0 = (m : ℂ) • beta := by rw [axis_H, zero]; simp [lift]
  apply HeldRecord.apart_not
  intro i j hij
  have ne : i ≠ j := fun he => hij (congrArg wall he)
  rw [OnePulse.pulse, e, smul_smul,
    show -Complex.I * (m : ℂ) = Complex.I * ((-m : ℝ) : ℂ) by push_cast; ring,
    NativeObservation.exp_involution beta beta_square, LocalUnitary.rotation]
  simp [Real.sin_neg, h, ne]

/-- Below the first half-turn each nonzero rest eigenspin passes the
two-wall test. Cutting off one wall destroys the pulse eigenstate. -/
theorem rest_held {m : ℝ} (hm : 0 < m) (small : m < Real.pi)
    {v : Fin 4 → ℂ} (ne : v ≠ 0) {s : ℂ} (eig : beta *ᵥ v = s • v) :
    Held (OnePulse.pulse (H m 0))
      (Real.cos m - Complex.I * Real.sin m * s) v wall := by
  have z : K 0 = 0 := by funext i; fin_cases i <;> rfl
  have h : H m 0 = (m : ℂ) • beta := by rw [axis_H, z]; simp [lift]
  have sn : (Real.sin m : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi hm small).ne'
  have eq (w : Fin 4 → ℂ) : OnePulse.pulse (H m 0) *ᵥ w =
      (Real.cos m - Complex.I * Real.sin m * s) • w ↔ beta *ᵥ w = s • w := by
    rw [OnePulse.pulse, h, smul_smul,
      show -Complex.I * (m : ℂ) = Complex.I * ((-m : ℝ) : ℂ) by push_cast; ring,
      NativeObservation.exp_involution beta beta_square, LocalUnitary.rotation,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_smul, ← sub_eq_add_neg,
      sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec, sub_smul, sub_right_inj,
      mul_smul (Complex.I * (Real.sin m : ℂ)) s w, smul_right_inj (mul_ne_zero Complex.I_ne_zero sn)]
  refine ⟨ne, (eq v).2 eig, fun hcut => ne ?_⟩
  have c := (eq _).1 hcut
  have a := congrFun c 2
  have b := congrFun c 3
  simp [HeldRecord.cut, wall, beta, mulVec, dotProduct, Fin.sum_univ_four] at a b
  have e := congrFun eig 0
  have f := congrFun eig 1
  simp [beta, mulVec, dotProduct, Fin.sum_univ_four, a, b] at e f
  funext j
  fin_cases j <;> simp [a,b,e,f]

/-- An occupied lower spin and its actual promoted spin are held by the
same rest update. The missing lower spin is the hole in the filled reading. -/
theorem held_channel {m q : ℝ} (hm : 0 < m) (small : m < Real.pi)
    (hq : 0 < q) (hp : q < Real.pi) :
    ∃ v, Held (OnePulse.pulse (H m 0)) (Real.cos m + Complex.I * Real.sin m) v wall ∧
      Held (OnePulse.pulse (H m 0)) (Real.cos m - Complex.I * Real.sin m)
        (amplitude m q *ᵥ v) wall := by
  let v : Fin 4 → ℂ := ![1,0,-1,0]
  have ne : v ≠ 0 := fun h => by simpa [v] using congrFun h 0
  have e : beta *ᵥ v = (-1 : ℂ) • v := by
    funext i; fin_cases i <;> simp [v, beta, mulVec, dotProduct, Fin.sum_univ_four]
  have z : K 0 = 0 := by funext i; fin_cases i <;> rfl
  have h : H m 0 = (m : ℂ) • beta := by rw [axis_H, z]; simp [lift]
  have low : H m 0 *ᵥ v = -(m : ℂ) • v := by rw [h, smul_mulVec, e, smul_smul]; simp
  obtain ⟨up, eig, _⟩ := conversion hm hq hp ne low
  rw [h, smul_mulVec, smul_right_inj (show (m : ℂ) ≠ 0 by exact_mod_cast hm.ne')] at eig
  refine ⟨v, ?_, ?_⟩
  · simpa using rest_held hm small ne e
  · simpa using rest_held hm small up (s := 1) (by simpa using eig)

end E8Transitions.SilentPair
