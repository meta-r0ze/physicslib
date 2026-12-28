import E8Transitions.SilentPair

/-!
# One pulse for the two silent-link orders

A compression to the four sectors needed for this second-order coefficient.
At fixed continuous momentum q the electron has momentum q before and after,
so removing the lower electron leaves a vacancy of momentum −q. The modes
are y at +k and z at −k. In sector order the numbers are (n+1,l+1),
(n,l+1), (n+1,l), (n,l). Other modes and occupations are omitted, not
claimed invariant. Use the normalized oscillator ladder, unit link amplitudes
as in SilentPair, and the link-phase coupling through second order.
-/
noncomputable section
namespace E8Transitions.LightMatter
open Matrix E8Action ConcreteFermion PinAction RootHop SilentPair OnePulse

/-- The oscillator commutator on number states, with no lowering from zero,
determines the squared raising weight. Integrality alone leaves it open. -/
theorem oscillator {w : ℕ → ℝ} (empty : w 0 = 0)
    (comm : ∀ n, w (n+1)^2 - w n ^ 2 = 1) (n : ℕ) : w n ^ 2 = n := by
  induction n with
  | zero => simp [empty]
  | succ n ih => push_cast; linarith [comm n]

/-- Counts above zero in each of the two modes. -/
def counts (n l : ℕ) : Fin 4 → ℕ × ℕ := ![(n+1,l+1),(n,l+1),(n+1,l),(n,l)]

def energy (n l : ℕ) (r : ℝ) (i : Fin 4) : ℝ :=
  ((counts n l i).1 + (counts n l i).2 : ℕ) * r

def momenta (q k : ℝ) : Fin 4 → ℝ := ![q,q+k,q-k,q]

/-- The four single absorptions and the mixed vertex (zero for y,z).
For a moving electron the midpoint argument is twice the electron momentum
plus the signed photon momentum. Links with both y and z have x=0, so
the mixed vertex is unchanged. -/
def absorb (q k : ℝ) (n l : ℕ) : Fin 4 → Fin 4 → Spin :=
  let y := (Real.sqrt (n+1) : ℂ)
  let z := (Real.sqrt (l+1) : ℂ)
  !![0,0,0,0;
     y • vertex 1 (2*q+k),0,0,0;
     z • vertex 2 (2*q-k),0,0,0;
     (y*z) • contact 1 2,z • vertex 2 (2*q+k),y • vertex 1 (2*q-k),0]

abbrev Joint := Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ

def diagBill (f : Fin 4 → Spin) : Joint :=
  fun i j => if i.1 = j.1 then f i.1 i.2 j.2 else 0

def light (n l : ℕ) (r : ℝ) : Joint :=
  diagBill fun i => (energy n l r i : ℂ) • 1

def matter (m q k : ℝ) : Joint := diagBill fun i => H m (momenta q k i)

def interaction (q k : ℝ) (n l : ℕ) : Joint :=
  let D : Joint := Matrix.of fun i j => absorb q k n l i.1 j.1 i.2 j.2
  D + Dᴴ

/-- g scales each single-light vertex. The mixed contact vanishes here. -/
def generator (m q k r g : ℝ) (n l : ℕ) : Joint :=
  light n l r + matter m q k + (g : ℂ) • interaction q k n l

theorem self_adjoint (m q k r g : ℝ) (n l : ℕ) :
    (generator m q k r g n l)ᴴ = generator m q k r g n l := by
  have diag (f : Fin 4 → Spin) (h : ∀ i, (f i)ᴴ = f i) :
      (diagBill f)ᴴ = diagBill f := by
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases e : i = j
    · subst j; simpa [diagBill] using congrFun (congrFun (h i) a) b
    · simp [diagBill, e, Ne.symm e]
  have L : (light n l r)ᴴ = light n l r := diag _ fun i => by simp
  have M : (matter m q k)ᴴ = matter m q k := diag _ fun i => by
    simp only [H, total, conjTranspose_add, (spatial_hermitian _).eq,
      conjTranspose_smul, beta_hermitian.eq, Complex.star_def, Complex.conj_ofReal]
  have V : (interaction q k n l)ᴴ = interaction q k n l := by
    dsimp only [interaction]; rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  rw [generator, conjTranspose_add, conjTranspose_add, L, M, conjTranspose_smul, V, Complex.star_def, Complex.conj_ofReal]

theorem kept (m q k r g : ℝ) (n l : ℕ) :
    let G := generator m q k r g n l
    (pulse G)ᴴ * pulse G = 1 ∧ G * pulse G = pulse G * G :=
  ⟨pulse_unitary (self_adjoint ..), pulse_keeps _⟩

/-- Exact at every duration in ticks. Free matter alone gains the light
loss whenever the mean interaction returns to its initial value. -/
theorem balance (m q k r g : ℝ) (n l : ℕ) (v : Fin 4 × Fin 4 → ℂ) (t : ℕ) :
    let u := (pulse (generator m q k r g n l) ^ t) *ᵥ v
    mean (light n l r) v - mean (light n l r) u =
      mean (matter m q k) u - mean (matter m q k) v +
      (g : ℂ) * (mean (interaction q k n l) u - mean (interaction q k n l) v) := by
  intro u
  have h : mean (generator m q k r g n l) u = mean (generator m q k r g n l) v :=
    mean_kept (self_adjoint ..) v t
  simp only [generator, mean, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul] at h
  unfold mean
  linear_combination -h

/-- Every strictly lowering block can be read back from the total. -/
theorem read_vertex (m q k r g : ℝ) (n l : ℕ) (i j : Fin 4) (h : j < i) (a b : Fin 4) :
    generator m q k r g n l (i,a) (j,b) = (g : ℂ) * absorb q k n l i j a b := by
  have z : absorb q k n l j i = 0 := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by revert h; decide)
  simp [generator, light, matter, diagBill, interaction, h.ne', z]

/-- The interaction contributes no diagonal work on a definite pair of
occupation numbers, regardless of its spin state. -/
theorem definite (q k : ℝ) (n l : ℕ) (i : Fin 4)
    (v : Fin 4 × Fin 4 → ℂ) (only : ∀ x, v x ≠ 0 → x.1 = i) :
    mean (interaction q k n l) v = 0 := by
  have z : absorb q k n l i i = 0 := by fin_cases i <;> rfl
  unfold mean dotProduct
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : v a = 0
  · simp [ha]
  refine mul_eq_zero_of_right _ ?_
  simp only [mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro b _
  by_cases hb : v b = 0
  · simp [hb]
  simp [interaction, only a ha, only b hb, z]

/-- Exact transfer between definite input and output occupations. This does
not require that every initial state converts completely at some tick. -/
theorem paid (m q k r g : ℝ) (n l : ℕ) (v : Fin 4 × Fin 4 → ℂ) (t : ℕ)
    (initial : ∀ x, v x ≠ 0 → x.1 = 0) :
    let u := (pulse (generator m q k r g n l) ^ t) *ᵥ v
    (∀ x, u x ≠ 0 → x.1 = 3) →
    mean (light n l r) v - mean (light n l r) u =
      mean (matter m q k) u - mean (matter m q k) v := by
  intro u final
  have h := balance m q k r g n l v t
  dsimp only at h
  rw [definite q k n l 0 v initial, definite q k n l 3 u final, sub_zero, mul_zero, add_zero] at h
  exact h

/-- The two endpoint light bills differ by precisely the electron plus
vacancy rate. Both intermediate sectors have the same total light energy. -/
theorem on_shell (m q : ℝ) (n l : ℕ) :
    let E := omega m q
    energy n l E 0 - energy n l E 3 = E + omega m (-q) ∧
    energy n l E 0 - E = energy n l E 1 ∧
    energy n l E 0 - E = energy n l E 2 := by
  simp [energy, counts, same_rate]; constructor <;> try constructor
  all_goals ring

/-- Read the two paths out of the lowering blocks. The intermediate
available energy is zero by on_shell, so middle_inverse applies. -/
def transition (m q k : ℝ) (n l : ℕ) : Spin :=
  let D := absorb q k n l
  D 3 0 + D 3 1 * middle m (q+k) * D 1 0 + D 3 2 * middle m (q-k) * D 2 0

theorem at_rest (m k : ℝ) : transition m 0 k 0 0 = amplitude m k := by
  simp [transition, absorb, amplitude]

theorem scale (m q k : ℝ) (n l : ℕ) : transition m q k n l =
    ((Real.sqrt (n+1) : ℂ) * Real.sqrt (l+1)) • transition m q k 0 0 := by
  simp [transition, absorb, no_contact, ← Complex.ofReal_mul, Complex.coe_smul, smul_smul,
    smul_add, mul_comm]

/-- Reverse matrix elements for two distinct outgoing modes. This is a
squared coefficient at fixed order, not an all-time probability law. -/
theorem stimulated (m q k : ℝ) (n l : ℕ) (v w : Fin 4 → ℂ) :
    ‖star v ⬝ᵥ ((transition m q k n l)ᴴ *ᵥ w)‖ ^ 2 =
      ((n : ℝ)+1) * ((l : ℝ)+1) * ‖star v ⬝ᵥ ((transition m q k 0 0)ᴴ *ᵥ w)‖ ^ 2 := by
  rw [scale, conjTranspose_smul, smul_mulVec, dotProduct_smul, norm_smul, norm_star,
    norm_mul, mul_pow, mul_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

end E8Transitions.LightMatter
