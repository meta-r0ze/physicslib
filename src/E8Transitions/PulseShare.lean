import E8Transitions.LightMatter
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Does the pulse itself take light over to a pair?

`SilentPair` gives the amplitude to second order, and `LightMatter` has one total for light and matter. This module asks what the whole pulse does, at each strength `g` of the light and to all orders.

**Yes** (`some_tick`). The matter starts in a lower wave at rest, with two waves of light. Let `g` be anything but zero. **Then at some tick the pulse has a part in which both waves of light are gone and the matter is in the upper wave.** The number of light that was there before does not matter.

Why, in two steps:
* `cube`: the third power of the total has this part exactly. It is `g²` times a number that is not zero, and no higher power of `g` comes in. The first and the second power have none (`square_none`).
* `reads_all`: if the rates of the total are all below `π` for each tick, then the ticks tell them apart, and each power of the total is a sum of ticks. So if no tick had the part, no power had it.

**The condition** is that no rate of the whole passes `π` for each tick. This is what Capacity asks of a record on one line. It is an assumption here.

**What it does not say:** at which tick, and how much. By number the share swings between zero and a little less than one half, at a pace that goes as `g²`. For one tick, one mass and `0 < g ≤ 1/1000` there is a bound by whole-number intervals (`tools/silent_pulse_bound.py`). The total has the four sectors of `LightMatter`.
-/

noncomputable section
namespace E8Transitions.PulseShare
open Matrix E8Action ConcreteFermion PinAction RootHop SilentPair LightMatter OnePulse
open scoped ComplexOrder

/-! ## Ticks read each power of the total -/

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- One polynomial takes each phase to the power of its rate, if equal phases have equal rates. -/
theorem through {z e : ι → ℂ} {n : ℕ} (inj : ∀ i j, z i = z j → e i = e j) : ∃ p : Polynomial ℂ, ∀ i, p.eval (z i) = e i ^ n := by
  classical
  have ch : ∀ w : ℂ, ∃ c : ℂ, ∀ i, z i = w → e i ^ n = c := fun w => by
    by_cases hw : ∃ i, z i = w
    · obtain ⟨j, hj⟩ := hw
      exact ⟨e j ^ n, fun i hi => by rw [inj i j (hi.trans hj.symm)]⟩
    · exact ⟨0, fun i hi => absurd ⟨i, hi⟩ hw⟩
  choose back hb using ch
  refine ⟨Lagrange.interpolate (Finset.univ.image z) id back, fun i => ?_⟩
  have := Lagrange.eval_interpolate_at_node back (s := Finset.univ.image z) (v := id) (Set.injOn_id _) (Finset.mem_image_of_mem z (Finset.mem_univ i))
  exact this.trans (hb (z i) i rfl).symm

/-- **The ticks read each power of the total**, if all its rates are below `π`. What no tick shows, no power has. -/
theorem reads_all {G : Matrix ι ι ℂ} (h : G.IsHermitian) (small : ∀ i, |h.eigenvalues i| < Real.pi) {u v : ι → ℂ} (none : ∀ t : ℕ, u ⬝ᵥ (pulse G ^ t *ᵥ v) = 0) (n : ℕ) : u ⬝ᵥ (G ^ n *ᵥ v) = 0 := by
  let Q : Matrix ι ι ℂ := h.eigenvectorUnitary
  have QQ : star Q * Q = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have QQ' : Q * star Q = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  let e : ι → ℂ := fun i => (h.eigenvalues i : ℂ)
  let z : ι → ℂ := fun i => Complex.exp (-(Complex.I * e i))
  have spec : G = Q * diagonal e * star Q := h.spectral_theorem
  have pow (d : ι → ℂ) (k : ℕ) : (Q * diagonal d * star Q) ^ k = Q * diagonal (fun i => d i ^ k) * star Q := by
    induction k with
    | zero => simp [QQ']
    | succ k ih =>
      rw [pow_succ, ih]
      calc _ = Q * diagonal (fun i => d i ^ k) * (star Q * Q) * diagonal d * star Q := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [QQ, Matrix.mul_one, Matrix.mul_assoc Q, diagonal_mul_diagonal]; rfl
  have pul : pulse G = Q * diagonal z * star Q := by
    have inv : Q⁻¹ = star Q := Matrix.inv_eq_right_inv QQ'
    have unit : IsUnit Q := (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse QQ')
    have m : (-Complex.I) • G = Q * diagonal (fun i => -(Complex.I * e i)) * Q⁻¹ := by
      rw [inv, spec, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
      congr 3; funext i; simp
    rw [pulse, m, Matrix.exp_conj _ _ unit, Matrix.exp_diagonal, inv]
    congr 3; funext i; rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  -- the phases tell the rates apart
  have inj : ∀ i j, z i = z j → e i = e j := fun i j hij => by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hij
    have r : h.eigenvalues j - h.eigenvalues i = k * (2 * Real.pi) := by
      have : Complex.I * ((h.eigenvalues j - h.eigenvalues i : ℝ) : ℂ) = Complex.I * ((k * (2 * Real.pi) : ℝ) : ℂ) := by
        push_cast; simp only [e] at hk; linear_combination hk
      exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero this
    have a := abs_lt.1 (small i); have b := abs_lt.1 (small j)
    have k0 : k = 0 := by
      have p := Real.pi_pos
      have l : (k : ℝ) < 1 := by nlinarith
      have l' : (-1 : ℝ) < k := by nlinarith
      have : k < 1 := by exact_mod_cast l
      have : -1 < k := by exact_mod_cast l'
      omega
    rw [k0] at r
    simp only [e]; congr 1; push_cast at r; linarith
  obtain ⟨p, hp⟩ := through (n := n) inj
  have dsum : diagonal (fun i => e i ^ n) = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • diagonal (fun i => z i ^ k) := by
    ext i j
    rw [Matrix.sum_apply]
    by_cases ij : i = j
    · subst ij
      simp only [diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      rw [← hp i, Polynomial.eval_eq_sum_range]
    · simp [diagonal_apply_ne _ ij]
  have all : G ^ n = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • pulse G ^ k := by
    have l : G ^ n = Q * diagonal (fun i => e i ^ n) * star Q := by rw [spec]; exact pow e n
    have m (k : ℕ) : pulse G ^ k = Q * diagonal (fun i => z i ^ k) * star Q := by rw [pul]; exact pow z k
    rw [l, dsum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [m, Matrix.mul_smul, Matrix.smul_mul]
  rw [all, sum_mulVec, dotProduct_sum]
  exact Finset.sum_eq_zero fun k _ => by rw [smul_mulVec, dotProduct_smul, none k, smul_zero]
end

/-! ## The powers of the total -/

/-- A block of a joint matrix, from one sector to another. -/
def block (M : Joint) (i j : Fin 4) : Spin := fun a b => M (i, a) (j, b)

theorem block_mul (M N : Joint) (i j : Fin 4) : block (M * N) i j = ∑ k, block M i k * block N k j := by
  ext a b
  simp [block, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

section
variable (m k r g : ℝ) (n l : ℕ)

/-- The matter in each sector, with the light. -/
def own (i : Fin 4) : Spin := (energy n l r i : ℂ) • 1 + H m (momenta 0 k i)

theorem blocks :
    let G := generator m 0 k r g n l
    let y := ((g * Real.sqrt (n + 1) * A k : ℝ) : ℂ)
    let z := ((g * Real.sqrt (l + 1) * A k : ℝ) : ℂ)
    (∀ i, block G i i = own m k r n l i) ∧ block G 1 0 = -y • alpha 1 ∧ block G 2 0 = -z • alpha 2 ∧ block G 3 0 = 0 ∧
      block G 3 1 = -z • alpha 2 ∧ block G 3 2 = -y • alpha 1 ∧ block G 1 2 = 0 ∧ block G 2 1 = 0 := by
  have a : A (-k) = A k := by simp [A, neg_div]
  have t1 := (transverse k).1; have t2 := (transverse k).2
  have u1 := (transverse (-k)).1; have u2 := (transverse (-k)).2
  rw [a] at u1 u2
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext a b
    have z : absorb 0 k n l i i = 0 := by fin_cases i <;> rfl
    simp [block, generator, light, matter, diagBill, interaction, own, z]
  · ext a b
    rw [block, read_vertex _ _ _ _ _ _ _ _ _ (by decide)]
    change (g : ℂ) * ((Real.sqrt (n + 1) : ℂ) • vertex 1 (2 * 0 + k)) a b = _
    rw [mul_zero, zero_add, t1]; simp; ring
  · ext a b
    rw [block, read_vertex _ _ _ _ _ _ _ _ _ (by decide)]
    change (g : ℂ) * ((Real.sqrt (l + 1) : ℂ) • vertex 2 (2 * 0 - k)) a b = _
    rw [mul_zero, zero_sub, u2]; simp; ring
  · ext a b
    rw [block, read_vertex _ _ _ _ _ _ _ _ _ (by decide)]
    change (g : ℂ) * (((Real.sqrt (n + 1) : ℂ) * Real.sqrt (l + 1)) • contact 1 2) a b = _
    rw [no_contact]; simp
  · ext a b
    rw [block, read_vertex _ _ _ _ _ _ _ _ _ (by decide)]
    change (g : ℂ) * ((Real.sqrt (l + 1) : ℂ) • vertex 2 (2 * 0 + k)) a b = _
    rw [mul_zero, zero_add, t2]; simp; ring
  · ext a b
    rw [block, read_vertex _ _ _ _ _ _ _ _ _ (by decide)]
    change (g : ℂ) * ((Real.sqrt (n + 1) : ℂ) • vertex 1 (2 * 0 - k)) a b = _
    rw [mul_zero, zero_sub, u1]; simp; ring
  · ext a b
    have z : absorb 0 k n l 1 2 = 0 := rfl
    have z' : absorb 0 k n l 2 1 = 0 := rfl
    simp [block, generator, light, matter, diagBill, interaction, z, z']
  · ext a b
    have z' : absorb 0 k n l 2 1 = 0 := rfl
    rw [block, read_vertex _ _ _ _ _ _ _ _ _ (by decide), z']; simp

theorem anti : alpha 2 * alpha 1 + alpha 1 * alpha 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [alpha]

/-- **In two powers there is no such part**: the two orders cancel. -/
theorem square_none : block (generator m 0 k r g n l * generator m 0 k r g n l) 3 0 = 0 := by
  obtain ⟨_, b1, b2, b3, b4, b5, _, _⟩ := blocks m k r g n l
  rw [block_mul]
  simp only [Fin.sum_univ_four, b1, b2, b3, b4, b5, zero_mul, mul_zero, add_zero, zero_add, neg_smul, neg_mul_neg, smul_mul_smul_comm]
  have := eq_neg_of_add_eq_zero_left anti
  rw [this]; module

/-- **In three powers it is there, exactly.** -/
theorem cube : block (generator m 0 k r g n l * (generator m 0 k r g n l * generator m 0 k r g n l)) 3 0 =
    (Complex.I * ((2 * g ^ 2 * (Real.sqrt (n + 1) * Real.sqrt (l + 1)) * A k ^ 2 * (4 * Real.sqrt 2 * Real.sin k) : ℝ) : ℂ)) • gamma := by
  obtain ⟨d, b1, b2, b3, b4, b5, b6, b7⟩ := blocks m k r g n l
  rw [block_mul]
  simp only [Fin.sum_univ_four, square_none, b3, b4, b5, zero_mul, mul_zero, add_zero, zero_add]
  rw [block_mul, block_mul]
  simp only [Fin.sum_univ_four, b1, b2, b3, b6, b7, d, zero_mul, mul_zero, add_zero]
  have odd : alpha 2 * alpha 0 * alpha 1 = alpha 1 * alpha 0 * alpha 2 + (2 * Complex.I) • gamma := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [alpha, gamma] <;> ring
  have ev : alpha 2 * beta * alpha 1 = -(alpha 1 * beta * alpha 2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [alpha, beta]
  have an := eq_neg_of_add_eq_zero_left anti
  have o0 : own m k r n l 0 = ((energy n l r 0 : ℂ)) • 1 + (m : ℂ) • beta := by
    have a : lift 1 m (K 0) = m := by simp [lift, K, SilentLight.six, Fin.sum_univ_succ]
    simp [own, momenta, axis_H, a]
  have o1 : own m k r n l 1 = (energy n l r 1 : ℂ) • 1 + (((4 * Real.sqrt 2 * Real.sin k : ℝ) : ℂ) • alpha 0 + (lift 1 m (K k) : ℂ) • beta) := by
    simp [own, momenta, axis_H]
  have o2 : own m k r n l 2 = (energy n l r 1 : ℂ) • 1 + (-((4 * Real.sqrt 2 * Real.sin k : ℝ) : ℂ) • alpha 0 + (lift 1 m (K k) : ℂ) • beta) := by
    have e : energy n l r 2 = energy n l r 1 := by
      change (((n + 1) + l : ℕ) : ℝ) * r = ((n + (l + 1) : ℕ) : ℝ) * r
      push_cast; ring
    rw [own, e]
    simp only [momenta, zero_sub, Matrix.cons_val, axis_H, SilentPair.even, Real.sin_neg, mul_neg, Complex.ofReal_neg]
  rw [o0, o1, o2]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, neg_smul, neg_mul, mul_neg, Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc, odd, ev, an]
  push_cast
  module
end

/-! ## The pulse -/

/-- Matter in the wave `v`, in the sector `s`. -/
def within (s : Fin 4) (v : Fin 4 → ℂ) : Fin 4 × Fin 4 → ℂ := fun x => if x.1 = s then v x.2 else 0

theorem overlap (M : Joint) (i j : Fin 4) (u v : Fin 4 → ℂ) : within i u ⬝ᵥ (M *ᵥ within j v) = u ⬝ᵥ (block M i j *ᵥ v) := by
  simp [within, dotProduct, mulVec, block, Fintype.sum_prod_type, ite_mul, mul_ite]

/-- **At some tick the pulse has a part in which both waves of light are gone and the matter is in the upper wave.** Any strength `g ≠ 0`, any light that was there before. -/
theorem some_tick {m k g : ℝ} (r : ℝ) (n l : ℕ) (hg : g ≠ 0) (hk : 0 < k) (hp : k < Real.pi)
    (small : ∀ i, |(show (generator m 0 k r g n l).IsHermitian from self_adjoint ..).eigenvalues i| < Real.pi)
    {v : Fin 4 → ℂ} (ne : v ≠ 0) (low : beta *ᵥ v = -v) :
    beta *ᵥ (gamma *ᵥ v) = gamma *ᵥ v ∧ ∃ t : ℕ, within 3 (star (gamma *ᵥ v)) ⬝ᵥ (pulse (generator m 0 k r g n l) ^ t *ᵥ within 0 v) ≠ 0 := by
  constructor
  · have a : beta * gamma = -(gamma * beta) := beta_gamma
    rw [mulVec_mulVec, a, neg_mulVec, ← mulVec_mulVec, low, mulVec_neg, neg_neg]
  by_contra none
  push Not at none
  have z := reads_all _ small none 3
  rw [pow_succ', pow_two, overlap, cube, smul_mulVec, dotProduct_smul, smul_eq_mul] at z
  have gv : gamma *ᵥ v ≠ 0 := fun h => ne (by
    have := congrArg (gamma *ᵥ ·) h
    simpa [mulVec_mulVec, gamma_square] using this)
  have a : 0 < A k := by
    have c := Real.cos_pos_of_mem_Ioo (show k / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith, by linarith⟩)
    unfold A; positivity
  have s := Real.sin_pos_of_pos_of_lt_pi hk hp
  have g2 : 0 < g ^ 2 := by positivity
  have pos : 0 < 2 * g ^ 2 * (Real.sqrt (n + 1) * Real.sqrt (l + 1)) * A k ^ 2 * (4 * Real.sqrt 2 * Real.sin k) := by positivity
  rcases mul_eq_zero.1 z with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact Complex.I_ne_zero h
    · exact pos.ne' (by exact_mod_cast h)
  · exact gv (dotProduct_star_self_eq_zero.1 h)

end E8Transitions.PulseShare
