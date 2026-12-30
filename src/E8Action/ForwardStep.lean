import E8Action.OneHop
import E8Action.ConcreteFermion

/-!
# The step of the six forward ticks

A node of the substrate has six forward ticks in spacetime, `±eⱼ`, and none of them stays (`E8Transitions.RestTicks.every_tick_hops`). So a step of one tick is `U(k) = Σⱼ (e^{ikⱼ} Aⱼ + e^{−ikⱼ} Cⱼ)` (`six`). A constant unitary in front can be
split off, so take `U(0) = 1`.

**What unitarity alone gives** (`clifford_forced`). Let `Kⱼ = Aⱼ − Cⱼ`, the change of the step along axis `j`. For each register: `Kⱼ` is Hermitian, `Kᵢ Kⱼ = −Kⱼ Kᵢ`, and `K₀² + K₁² + K₂² = 1`. **So the Clifford algebra is a result and not a choice.** With
equal axes `Kⱼ² = 1/3`: the massless speed is `1/√3` of a hop for each tick, in all directions.

**The step** (`walk`, on the four components of `Spin`). Its five directions are the three `α`, `β` and `side = iβγ`. All five anticommute.
* `walk_unitary`, `walk_is_six`: it is exactly unitary, and each part is one forward tick.
* `walk_wave`: `cos ω = (cos k₀ + cos k₁ + cos k₂)/3`. `light_cone`: the same as `3 sin²(ω/2) = Σ sin²(kⱼ/2)`.
* `one_rest`, `one_twin`: `ω = 0` only at `k = 0`, and `ω = π` only at `(π, π, π)`. **There is no other massless wave and no Wilson term was put in.** The part with `β` and `side` is there because the step is unitary: without it the step loses norm.
* `mirror₀₁`, `mirror₁₂`, `flip₀₁`, `flip₁₂`: it has the symmetry of the twelve slice reflections.
* `unique`: with this symmetry, acting on `Spin` by these four matrices, unitarity and `U(0) = 1` leave this step up to two signs. One is the sense of space, the other the sense of `β` and `side`.

**No mass in one sector** (`coin_trivial`). An on-site unitary with the same symmetry is a phase. So the symmetry forbids a mass on `Spin`.

**A mass needs a second sector** (`pair`). Put the step on one sector and its mirror on the other. The exchange of the two sectors with an angle `μ` is allowed.
* `pair_unitary`, `pair_wave`: it is exactly unitary, with `cos ω = cos μ (cos k₀ + cos k₁ + cos k₂)/3`.
* `pair_rest`, `pair_rises`: the rest phase is `μ`, and in motion the phase is larger. **So the curvature is positive.**
* `parity`: full space inversion exchanges the two sectors.

**For free matter only.** With a phase around a square the walk does not keep the norm, and a step with a forced hop keeps no bill (`E8Transitions.WhichHop.no_bill`). So it is not the matter of the links; that is `E8Transitions.RootHop`.

**Not derived here.** That the fermion's tick is one of the six and keeps the sector key. The other choice, a step by the root of the particle, is out: it would move the generations in different ways (`ParticleAction.MassHop.packet_is_not_step`). That the bridge between the sectors exists, and its angle `μ`. The relation of `μ` to the coin of the root walk.
-/

noncomputable section
open Matrix
namespace E8Action.ForwardStep
open ConcreteFermion OneHop

/-! ## For each register -/

section general
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A step of the six ticks. -/
def six (A C : Fin 3 → Matrix n n ℂ) (k : Fin 3 → ℝ) : Matrix n n ℂ := ∑ j, (Complex.exp (Complex.I * k j) • A j + Complex.exp (-(Complex.I * k j)) • C j)

/-- One choice of a sense on each axis. -/
def pick (s : Fin 3 → Bool) (A C : Fin 3 → Matrix n n ℂ) : Matrix n n ℂ := ∑ j, if s j then A j else C j

omit [Fintype n] [DecidableEq n] in
theorem six_diagonal (A C : Fin 3 → Matrix n n ℂ) (s : Fin 3 → Bool) (t : ℝ) : six A C (fun j => if s j then t else -t) = line (pick s A C) 0 (pick s C A) t := by
  simp only [six, line, pick, add_zero, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases s j <;> simp [add_comm]

/-- **On each diagonal the step is a pure shift.** -/
theorem diagonal_shift (A C : Fin 3 → Matrix n n ℂ) (h : ∀ k, (six A C k)ᴴ * six A C k = 1) (h0 : six A C 0 = 1) (s : Fin 3 → Bool) :
    (pick s A C - pick s C A)ᴴ = pick s A C - pick s C A ∧ (pick s A C - pick s C A) * (pick s A C - pick s C A) = 1 := by
  set P := pick s A C with hP
  set Q := pick s C A with hQ
  have o : Pᴴ * Q = 0 := ends_right (B := 0) fun t => by rw [← six_diagonal]; exact h _
  have u : P + Q = 1 := by
    have := six_diagonal A C s 0
    rw [show (fun j => if s j then (0 : ℝ) else -0) = 0 by funext j; simp, h0] at this
    rw [this]; simp [line, hP, hQ]
  have hq : Q = 1 - P := by rw [← u]; abel
  have pp : Pᴴ = Pᴴ * P := by rw [hq, mul_sub, mul_one, sub_eq_zero] at o; exact o
  have ph : Pᴴ = P := by
    have := congrArg conjTranspose pp
    rw [conjTranspose_mul, conjTranspose_conjTranspose] at this
    exact pp.trans this.symm
  rw [ph] at pp
  have d : P - Q = P + P - 1 := by rw [hq]; abel
  rw [d]
  refine ⟨by rw [conjTranspose_sub, conjTranspose_add, ph, conjTranspose_one], ?_⟩
  simp only [sub_mul, mul_sub, add_mul, mul_add, ← pp, mul_one, one_mul]; abel

/-- **The Clifford algebra is forced.** -/
theorem clifford_forced (A C : Fin 3 → Matrix n n ℂ) (h : ∀ k, (six A C k)ᴴ * six A C k = 1) (h0 : six A C 0 = 1) :
    (∀ j, (A j - C j)ᴴ = A j - C j) ∧ (∀ i j, i ≠ j → (A i - C i) * (A j - C j) = -((A j - C j) * (A i - C i))) ∧ ∑ j, (A j - C j) * (A j - C j) = 1 := by
  have d (s : Fin 3 → Bool) : pick s A C - pick s C A = ∑ j, if s j then A j - C j else -(A j - C j) := by
    simp only [pick, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by cases s j <;> simp
  have D (s) := diagonal_shift A C h h0 s
  simp only [d] at D
  have a := D ![true, true, true]
  have b := D ![false, true, true]
  have c := D ![true, false, true]
  have e := D ![true, true, false]
  simp only [Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val, ite_true, Bool.false_eq_true, ite_false] at a b c e
  set x := A 0 - C 0
  set y := A 1 - C 1
  set z := A 2 - C 2
  have two {M N : Matrix n n ℂ} (h : (2 : ℂ) • M = (2 : ℂ) • N) : M = N := smul_right_injective _ (two_ne_zero) h
  have four {M N : Matrix n n ℂ} (h : (4 : ℂ) • M = (4 : ℂ) • N) : M = N := smul_right_injective _ (by norm_num) h
  have hx : xᴴ = x := two (by
    have := congrArg₂ (· - ·) a.1 b.1
    simp only [conjTranspose_add, conjTranspose_neg] at this
    refine Eq.trans ?_ (this.trans ?_) <;> module)
  have hy : yᴴ = y := two (by
    have := congrArg₂ (· - ·) a.1 c.1
    simp only [conjTranspose_add, conjTranspose_neg] at this
    refine Eq.trans ?_ (this.trans ?_) <;> module)
  have hz : zᴴ = z := two (by
    have := congrArg₂ (· - ·) a.1 e.1
    simp only [conjTranspose_add, conjTranspose_neg] at this
    refine Eq.trans ?_ (this.trans ?_) <;> module)
  have a2 := a.2
  have b2 := b.2
  have c2 := c.2
  have e2 := e.2
  simp only [add_mul, mul_add, neg_mul, mul_neg] at a2 b2 c2 e2
  have sq : x * x + y * y + z * z = 1 := four (by
    have := congrArg₂ (· + ·) (congrArg₂ (· + ·) a2 b2) (congrArg₂ (· + ·) c2 e2)
    refine Eq.trans ?_ (this.trans ?_) <;> module)
  have xy : x * y = -(y * x) := four (by
    have := congrArg₂ (· - ·) (congrArg₂ (· + ·) a2 e2) (congrArg₂ (· + ·) b2 c2)
    rw [← sub_eq_zero]
    refine Eq.trans ?_ (this.trans ?_) <;> module)
  have xz : x * z = -(z * x) := four (by
    have := congrArg₂ (· - ·) (congrArg₂ (· + ·) a2 c2) (congrArg₂ (· + ·) b2 e2)
    rw [← sub_eq_zero]
    refine Eq.trans ?_ (this.trans ?_) <;> module)
  have yz : y * z = -(z * y) := four (by
    have := congrArg₂ (· - ·) (congrArg₂ (· + ·) a2 b2) (congrArg₂ (· + ·) c2 e2)
    rw [← sub_eq_zero]
    refine Eq.trans ?_ (this.trans ?_) <;> module)
  refine ⟨fun j => by fin_cases j <;> assumption, fun i j hij => ?_, by rw [Fin.sum_univ_three]; exact sq⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | (simp only [eq_neg_iff_add_eq_zero] at *; rwa [add_comm])

end general

/-! ## The step on four components -/

/-- The fifth direction. -/
def side : Spin := Complex.I • (beta * gamma)

/-- A vector in the five directions. -/
def five (p : Fin 3 → ℝ) (g h : ℝ) : Spin := !![(p 2 : ℂ), p 0 - Complex.I * p 1, g - Complex.I * h, 0; p 0 + Complex.I * p 1, -p 2, 0, g - Complex.I * h; g + Complex.I * h, 0, -p 2, -p 0 + Complex.I * p 1; 0, g + Complex.I * h, -p 0 - Complex.I * p 1, p 2]

theorem five_eq (p : Fin 3 → ℝ) (g h : ℝ) : five p g h = ∑ j, (p j : ℂ) • alpha j + (g : ℂ) • beta + (h : ℂ) • side := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [five, side, alpha, beta, gamma, Fin.sum_univ_three] <;> ring

theorem five_square (p : Fin 3 → ℝ) (g h : ℝ) : five p g h * five p g h = ((p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + g ^ 2 + h ^ 2 : ℝ) : ℂ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [five, Matrix.mul_apply, Fin.sum_univ_four] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem five_hermitian (p : Fin 3 → ℝ) (g h : ℝ) : (five p g h)ᴴ = five p g h := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [five, conjTranspose_apply, sub_eq_add_neg]

/-- The mean of the three cosines. -/
def mean (k : Fin 3 → ℝ) : ℝ := (Real.cos (k 0) + Real.cos (k 1) + Real.cos (k 2)) / 3

/-- The parts with `β` and `side`. -/
def tilt (k : Fin 3 → ℝ) : ℝ := (2 * Real.cos (k 0) - Real.cos (k 1) - Real.cos (k 2)) / (3 * √2)

def tilt' (k : Fin 3 → ℝ) : ℝ := (Real.cos (k 1) - Real.cos (k 2)) / (√2 * √3)

def turn (k : Fin 3 → ℝ) : Spin := five (fun j => Real.sin (k j) / √3) (tilt k) (tilt' k)

/-- **The step.** -/
def walk (k : Fin 3 → ℝ) : Spin := (mean k : ℂ) • 1 + Complex.I • turn k

theorem turn_square (k : Fin 3 → ℝ) : turn k * turn k = ((1 - mean k ^ 2 : ℝ) : ℂ) • 1 := by
  rw [turn, five_square]
  congr 2
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s0 := Real.sin_sq_add_cos_sq (k 0)
  have s1 := Real.sin_sq_add_cos_sq (k 1)
  have s2 := Real.sin_sq_add_cos_sq (k 2)
  simp only [tilt, tilt', mean, div_pow, mul_pow, h2, h3]
  linear_combination (s0 + s1 + s2) / 3

theorem walk_adjoint (k : Fin 3 → ℝ) : (walk k)ᴴ = (mean k : ℂ) • 1 - Complex.I • turn k := by
  simp [walk, turn, five_hermitian, sub_eq_add_neg]

/-- **The step is exactly unitary.** -/
theorem walk_unitary (k : Fin 3 → ℝ) : (walk k)ᴴ * walk k = 1 := by
  rw [walk_adjoint, walk]
  simp only [sub_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, turn_square, smul_smul, Complex.I_mul_I]
  push_cast; module

/-- Twice the parts of the six ticks. -/
def forward (j : Fin 3) : Spin :=
  (3 : ℂ)⁻¹ • 1 + (√3 : ℂ)⁻¹ • alpha j + Complex.I • ((3 * √2 : ℂ)⁻¹ • ((![2, -1, -1] : Fin 3 → ℂ) j) • beta + (√2 * √3 : ℂ)⁻¹ • ((![0, 1, -1] : Fin 3 → ℂ) j) • side)

def back (j : Fin 3) : Spin :=
  (3 : ℂ)⁻¹ • 1 - (√3 : ℂ)⁻¹ • alpha j + Complex.I • ((3 * √2 : ℂ)⁻¹ • ((![2, -1, -1] : Fin 3 → ℂ) j) • beta + (√2 * √3 : ℂ)⁻¹ • ((![0, 1, -1] : Fin 3 → ℂ) j) • side)

/-- **Each part of the step is one forward tick.** -/
theorem walk_is_six (k : Fin 3 → ℝ) : walk k = six (fun j => (2 : ℂ)⁻¹ • forward j) (fun j => (2 : ℂ)⁻¹ • back j) k := by
  have e (x : ℝ) : Complex.exp (Complex.I * x) = Real.cos x + Complex.I * Real.sin x := by rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have e' (x : ℝ) : Complex.exp (-(Complex.I * x)) = Real.cos x - Complex.I * Real.sin x := by
    rw [show -(Complex.I * (x : ℂ)) = Complex.I * ((-x : ℝ) : ℂ) by push_cast; ring, e, Real.cos_neg, Real.sin_neg]; push_cast; ring
  simp only [six, walk, turn, five_eq, e, e', forward, back, mean, tilt, tilt', Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val, div_eq_mul_inv]
  push_cast
  module

/-! ### Waves -/

/-- A phase of a unitary with `U + Uᴴ = 2a`. -/
theorem phase_of {m : Type*} [Fintype m] [DecidableEq m] {U : Matrix m m ℂ} (hU : Uᴴ * U = 1) {a : ℝ} (h : U + Uᴴ = ((2 * a : ℝ) : ℂ) • 1) {v : m → ℂ} (hv : v ≠ 0) {ω : ℝ}
    (e : U *ᵥ v = Complex.exp (-(Complex.I * ω)) • v) : Real.cos ω = a := by
  have e' : Uᴴ *ᵥ v = Complex.exp (Complex.I * ω) • v := by
    have : Uᴴ *ᵥ (U *ᵥ v) = v := by rw [mulVec_mulVec, hU, one_mulVec]
    rw [e, mulVec_smul] at this
    calc Uᴴ *ᵥ v = Complex.exp (Complex.I * ω) • (Complex.exp (-(Complex.I * ω)) • Uᴴ *ᵥ v) := by rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
      _ = _ := by rw [this]
  have s := congrArg (· *ᵥ v) h
  simp only [add_mulVec, e, e', smul_mulVec, one_mulVec, ← add_smul] at s
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have t := mul_right_cancel₀ hi (congrFun s i)
  have c : Complex.exp (-(Complex.I * ω)) + Complex.exp (Complex.I * ω) = ((2 * Real.cos ω : ℝ) : ℂ) := by
    push_cast; rw [Complex.cos]; ring_nf
  rw [c] at t
  have : 2 * Real.cos ω = 2 * a := by exact_mod_cast t
  linarith

theorem walk_double (k : Fin 3 → ℝ) : walk k + (walk k)ᴴ = ((2 * mean k : ℝ) : ℂ) • 1 := by
  rw [walk_adjoint, walk]; push_cast; module

/-- **The wave.** -/
theorem walk_wave (k : Fin 3 → ℝ) {v : Fin 4 → ℂ} (hv : v ≠ 0) {ω : ℝ} (e : walk k *ᵥ v = Complex.exp (-(Complex.I * ω)) • v) : Real.cos ω = mean k :=
  phase_of (walk_unitary k) (walk_double k) hv e

/-- **The exact light cone.** -/
theorem light_cone (k : Fin 3 → ℝ) (ω : ℝ) : Real.cos ω = mean k ↔ 3 * Real.sin (ω / 2) ^ 2 = Real.sin (k 0 / 2) ^ 2 + Real.sin (k 1 / 2) ^ 2 + Real.sin (k 2 / 2) ^ 2 := by
  have h (x : ℝ) : Real.sin (x / 2) ^ 2 = (1 - Real.cos x) / 2 := by rw [Real.sin_sq_eq_half_sub]; ring_nf
  rw [h, h, h, h, mean]
  constructor <;> intro e <;> linarith

/-- **One massless wave.** -/
theorem one_rest (k : Fin 3 → ℝ) : mean k = 1 ↔ ∀ j, Real.cos (k j) = 1 := by
  have a := Real.cos_le_one (k 0)
  have b := Real.cos_le_one (k 1)
  have c := Real.cos_le_one (k 2)
  rw [Fin.forall_fin_succ, Fin.forall_fin_two]
  unfold mean
  constructor
  · intro h; exact ⟨by linarith, by change Real.cos (k 1) = 1; linarith, by change Real.cos (k 2) = 1; linarith⟩
  · rintro ⟨x, y, z⟩; change Real.cos (k 1) = 1 at y; change Real.cos (k 2) = 1 at z; rw [x, y, z]; norm_num

/-- **One twin**, at the far corner. -/
theorem one_twin (k : Fin 3 → ℝ) : mean k = -1 ↔ ∀ j, Real.cos (k j) = -1 := by
  have a := Real.neg_one_le_cos (k 0)
  have b := Real.neg_one_le_cos (k 1)
  have c := Real.neg_one_le_cos (k 2)
  rw [Fin.forall_fin_succ, Fin.forall_fin_two]
  unfold mean
  constructor
  · intro h; exact ⟨by linarith, by change Real.cos (k 1) = -1; linarith, by change Real.cos (k 2) = -1; linarith⟩
  · rintro ⟨x, y, z⟩; change Real.cos (k 1) = -1 at y; change Real.cos (k 2) = -1 at z; rw [x, y, z]; norm_num

/-! ### Symmetry -/

/-- Exchange of the first two axes, on `Spin`. -/
def mirror₀₁ : Spin := (alpha 0 - alpha 1) * ((√3 : ℂ) • beta - side)

/-- Exchange of the last two axes. -/
def mirror₁₂ : Spin := (alpha 1 - alpha 2) * side

/-- Both senses of the first two axes. -/
def flip₀₁ : Spin := alpha 0 * alpha 1

def flip₁₂ : Spin := alpha 1 * alpha 2

theorem mirror₀₁_five (p : Fin 3 → ℝ) (g h g' h' : ℝ) (e : 2 * g' = √3 * h - g) (e' : 2 * h' = √3 * g + h) : mirror₀₁ * five p g h = five ![p 1, p 0, p 2] g' h' * mirror₀₁ := by
  have r : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have I3 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
  have eg : (g' : ℂ) = (√3 * h - g) / 2 := by rw [show g' = (√3 * h - g) / 2 by linarith]; push_cast; ring
  have eh : (h' : ℂ) = (√3 * g + h) / 2 := by rw [show h' = (√3 * g + h) / 2 by linarith]; push_cast; ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mirror₀₁, five, side, alpha, beta, gamma, Matrix.mul_apply, Fin.sum_univ_four, eg, eh] <;> ring_nf <;> simp only [Complex.I_sq, I3, r] <;> ring_nf

theorem mirror₁₂_five (p : Fin 3 → ℝ) (g h : ℝ) : mirror₁₂ * five p g h = five ![p 0, p 2, p 1] g (-h) * mirror₁₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mirror₁₂, five, side, alpha, beta, gamma, Matrix.mul_apply, Fin.sum_univ_four] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem flip₀₁_five (p : Fin 3 → ℝ) (g h : ℝ) : flip₀₁ * five p g h = five ![-p 0, -p 1, p 2] g h * flip₀₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flip₀₁, five, alpha, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem flip₁₂_five (p : Fin 3 → ℝ) (g h : ℝ) : flip₁₂ * five p g h = five ![p 0, -p 1, -p 2] g h * flip₁₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flip₁₂, five, alpha, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- **The symmetry of space.** Two exchanges of axes and two double changes of sense. They generate the 24 symmetries of the slice reflections. -/
theorem walk_symmetric (k : Fin 3 → ℝ) : mirror₀₁ * walk k = walk ![k 1, k 0, k 2] * mirror₀₁ ∧ mirror₁₂ * walk k = walk ![k 0, k 2, k 1] * mirror₁₂ ∧
    flip₀₁ * walk k = walk ![-k 0, -k 1, k 2] * flip₀₁ ∧ flip₁₂ * walk k = walk ![k 0, -k 1, -k 2] * flip₁₂ := by
  have key (R : Spin) (k k' : Fin 3 → ℝ) (m : mean k = mean k') (t : R * turn k = turn k' * R) : R * walk k = walk k' * R := by
    rw [walk, walk, m, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, t, one_mul, mul_one]
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h20 : √2 ≠ 0 := by positivity
  have h30 : √3 ≠ 0 := by positivity
  refine ⟨key _ _ _ ?_ ?_, key _ _ _ ?_ ?_, key _ _ _ ?_ ?_, key _ _ _ ?_ ?_⟩
  · simp [mean]; ring
  · rw [turn, mirror₀₁_five _ _ _ (tilt ![k 1, k 0, k 2]) (tilt' ![k 1, k 0, k 2])]
    · rw [turn]; congr 2; funext j; fin_cases j <;> simp
    · simp only [tilt, tilt', cons_val_zero, cons_val_one, cons_val]; field_simp; ring
    · simp only [tilt, tilt', cons_val_zero, cons_val_one, cons_val]; field_simp; rw [show √3 ^ 2 = 3 by rw [sq, h3]]; ring
  · simp [mean]; ring
  · rw [turn, mirror₁₂_five, turn]
    congr 2
    · funext j; fin_cases j <;> simp
    · simp [tilt]; ring
    · simp [tilt']; ring
  · simp [mean]
  · rw [turn, flip₀₁_five, turn]
    congr 2
    · funext j; fin_cases j <;> simp [neg_div]
    · simp [tilt]
    · simp [tilt']
  · simp [mean]
  · rw [turn, flip₁₂_five, turn]
    congr 2
    · funext j; fin_cases j <;> simp [neg_div]
    · simp [tilt]
    · simp [tilt']

/-! ### No freedom but two signs -/

/-- **No mass in one sector.** An on-site matrix with the symmetry is a multiple of the identity. -/
theorem coin_trivial (M : Spin) (h01 : mirror₀₁ * M = M * mirror₀₁) (h12 : mirror₁₂ * M = M * mirror₁₂) (f01 : flip₀₁ * M = M * flip₀₁) (f12 : flip₁₂ * M = M * flip₁₂) : ∃ c : ℂ, M = c • 1 := by
  have a (i j) := congrFun (congrFun f01 i) j
  have b (i j) := congrFun (congrFun f12 i) j
  have c (i j) := congrFun (congrFun h12 i) j
  have d (i j) := congrFun (congrFun h01 i) j
  have a1 := a 0 1; have a2 := a 0 3; have a3 := a 1 0; have a4 := a 1 2; have a5 := a 2 1; have a6 := a 2 3; have a7 := a 3 0; have a8 := a 3 2
  simp [flip₀₁, alpha, Matrix.mul_apply, Fin.sum_univ_four] at a1 a2 a3 a4 a5 a6 a7 a8
  have I2 := Complex.I_mul_I
  have z1 : M 0 1 = 0 := by linear_combination (-Complex.I / 2) * a1 + M 0 1 * I2
  have z2 : M 0 3 = 0 := by linear_combination (-Complex.I / 2) * a2 + M 0 3 * I2
  have z3 : M 1 0 = 0 := by linear_combination (Complex.I / 2) * a3 + M 1 0 * I2
  have z4 : M 1 2 = 0 := by linear_combination (Complex.I / 2) * a4 + M 1 2 * I2
  have z5 : M 2 1 = 0 := by linear_combination (-Complex.I / 2) * a5 + M 2 1 * I2
  have z6 : M 2 3 = 0 := by linear_combination (-Complex.I / 2) * a6 + M 2 3 * I2
  have z7 : M 3 0 = 0 := by linear_combination (Complex.I / 2) * a7 + M 3 0 * I2
  have z8 : M 3 2 = 0 := by linear_combination (Complex.I / 2) * a8 + M 3 2 * I2
  have b1 := b 0 1; have b2 := b 0 3; have b3 := b 2 1; have b4 := b 2 3
  have c1 := c 0 2; have c2 := c 0 0; have d1 := d 0 1; have d2 := d 0 3
  simp [flip₁₂, alpha, Matrix.mul_apply, Fin.sum_univ_four] at b1 b2 b3 b4
  simp [mirror₁₂, side, alpha, beta, gamma, Matrix.mul_apply, Fin.sum_univ_four, z1, z2, z3, z4, z7, z8] at c1 c2
  simp [mirror₀₁, side, alpha, beta, gamma, Matrix.mul_apply, Fin.sum_univ_four, z1, z2, z5, z6] at d1 d2
  have I0 := Complex.I_ne_zero
  have w1 : M 1 1 = M 0 0 := mul_left_cancel₀ I0 (by rw [b1, mul_comm])
  have w4 : M 3 3 = M 2 2 := mul_left_cancel₀ I0 (by rw [b4, mul_comm])
  have w2 : M 1 3 = M 0 2 := mul_left_cancel₀ I0 (by rw [b2, mul_comm])
  have w3 : M 3 1 = M 2 0 := mul_left_cancel₀ I0 (by rw [b3, mul_comm])
  have w5 : M 2 2 = M 0 0 := mul_left_cancel₀ I0 (by rw [c1, mul_comm])
  have w6 : M 2 0 = M 0 2 := mul_left_cancel₀ I0 (by rw [c2, mul_comm])
  have w7 : M 0 2 = 0 := by
    rw [w3, w6] at d1
    have t : (√3 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : √3 ≠ 0)
    have n : (1 + Complex.I) * (2 * (√3 : ℂ)) ≠ 0 := mul_ne_zero (fun h => by simpa using congrArg Complex.im h) (mul_ne_zero two_ne_zero t)
    exact (mul_eq_zero.1 (by linear_combination d1 : (1 + Complex.I) * (2 * (√3 : ℂ)) * M 0 2 = 0)).resolve_left n
  refine ⟨M 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [*]

/-- The unit vector of an axis in the plane of `β` and `side`. The three are at 120 degrees. -/
def dir (j : Fin 3) : Spin := (2 : ℂ)⁻¹ • ((![2, -1, -1] : Fin 3 → ℂ) j • beta + (√3 : ℂ) • (![0, 1, -1] : Fin 3 → ℂ) j • side)

/-- A part with the symmetry of its axis. -/
def part (x y z w : ℂ) (j : Fin 3) : Spin := x • 1 + y • alpha j + z • dir j + w • (alpha j * dir j)

macro "entries" : tactic => `(tactic| (
  ext i j
  fin_cases i <;> fin_cases j <;> simp [part, dir, mirror₀₁, mirror₁₂, flip₀₁, flip₁₂, side, alpha, beta, gamma, Matrix.mul_apply, Fin.sum_univ_four] <;> (try ring_nf) <;>
    (try simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four, show ((√3 : ℝ) : ℂ) ^ 2 = 3 by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]) <;> (try ring_nf)))

theorem part_mirror₀₁ (x y z w : ℂ) : mirror₀₁ * part x y z w 0 = part x y z w 1 * mirror₀₁ := by entries
theorem part_mirror₁₂ (x y z w : ℂ) : mirror₁₂ * part x y z w 1 = part x y z w 2 * mirror₁₂ := by entries
theorem part_flip₀ (x y z w : ℂ) : flip₀₁ * part x y z w 0 = part x (-y) z (-w) 0 * flip₀₁ := by entries
theorem part_flip₁ (x y z w : ℂ) : flip₀₁ * part x y z w 1 = part x (-y) z (-w) 1 * flip₀₁ := by entries
theorem part_flip₂ (x y z w : ℂ) : flip₁₂ * part x y z w 2 = part x (-y) z (-w) 2 * flip₁₂ := by entries

theorem cancel_mirror₀₁ : mirror₀₁ * mirror₀₁ = (-8 : ℂ) • 1 := by entries
theorem cancel_mirror₁₂ : mirror₁₂ * mirror₁₂ = (-2 : ℂ) • 1 := by entries
theorem cancel_flip₀₁ : flip₀₁ * flip₀₁ = (-1 : ℂ) • 1 := by entries
theorem cancel_flip₁₂ : flip₁₂ * flip₁₂ = (-1 : ℂ) • 1 := by entries

theorem cancel {R M N : Spin} {c : ℂ} (hR : R * R = c • 1) (hc : c ≠ 0) (h : M * R = N * R) : M = N := by
  have := congrArg (· * R) h
  simp only [mul_assoc, hR, mul_smul_comm, mul_one] at this
  exact smul_right_injective _ hc this

/-- A matrix that commutes with the symmetry of the first axis. -/
theorem axis_form (M : Spin) (h12 : mirror₁₂ * M = M * mirror₁₂) (f12 : flip₁₂ * M = M * flip₁₂) : ∃ x y z w, M = part x y z w 0 := by
  have b (i j) := congrFun (congrFun f12 i) j
  have c (i j) := congrFun (congrFun h12 i) j
  have b00 := b 0 0; have b01 := b 0 1; have b02 := b 0 2; have b03 := b 0 3; have b20 := b 2 0; have b21 := b 2 1; have b22 := b 2 2; have b23 := b 2 3
  have c00 := c 0 0; have c01 := c 0 1; have c02 := c 0 2; have c03 := c 0 3
  clear b c
  simp [flip₁₂, alpha, Matrix.mul_apply, Fin.sum_univ_four] at b00 b01 b02 b03 b20 b21 b22 b23
  simp [mirror₁₂, side, alpha, beta, gamma, Matrix.mul_apply, Fin.sum_univ_four] at c00 c01 c02 c03
  have I0 := Complex.I_ne_zero
  have I2 := Complex.I_mul_I
  have u0 : M 1 0 = M 0 1 := mul_left_cancel₀ I0 (by linear_combination b00)
  have u1 : M 1 1 = M 0 0 := mul_left_cancel₀ I0 (by linear_combination b01)
  have u2 : M 1 2 = M 0 3 := mul_left_cancel₀ I0 (by linear_combination b02)
  have u3 : M 1 3 = M 0 2 := mul_left_cancel₀ I0 (by linear_combination b03)
  have u4 : M 3 0 = M 2 1 := mul_left_cancel₀ I0 (by linear_combination b20)
  have u5 : M 3 1 = M 2 0 := mul_left_cancel₀ I0 (by linear_combination b21)
  have u6 : M 3 2 = M 2 3 := mul_left_cancel₀ I0 (by linear_combination b22)
  have u7 : M 3 3 = M 2 2 := mul_left_cancel₀ I0 (by linear_combination b23)
  have v1 : M 2 0 = M 0 2 := by grind
  have v2 : M 2 1 = -M 0 3 := by grind
  have v3 : M 2 2 = M 0 0 := by grind
  have v4 : M 2 3 = -M 0 1 := by grind
  refine ⟨M 0 0, M 0 1, M 0 2, M 0 3, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [part, dir, alpha, beta, side, gamma, u0, u1, u2, u3, u4, u5, u6, u7, v1, v2, v3, v4]

/-- **Two signs are all that is left.** `y` is the sense of space, `z` the sense of `β` and `side`. -/
theorem unique (A C : Fin 3 → Spin) (h : ∀ k, (six A C k)ᴴ * six A C k = 1) (h0 : six A C 0 = 1) (m0 : mirror₀₁ * A 0 = A 1 * mirror₀₁) (m1 : mirror₁₂ * A 1 = A 2 * mirror₁₂)
    (s0 : mirror₁₂ * A 0 = A 0 * mirror₁₂) (s1 : flip₁₂ * A 0 = A 0 * flip₁₂) (f0 : flip₀₁ * A 0 = C 0 * flip₀₁) (f1 : flip₀₁ * A 1 = C 1 * flip₀₁) (f2 : flip₁₂ * A 2 = C 2 * flip₁₂) :
    ∃ y z : ℂ, 12 * y ^ 2 = 1 ∧ 18 * z ^ 2 = -1 ∧ ∀ j, A j = part (6 : ℂ)⁻¹ y z 0 j ∧ C j = part (6 : ℂ)⁻¹ (-y) z 0 j := by
  obtain ⟨x, y, z, w, e0⟩ := axis_form _ s0 s1
  have e1 : A 1 = part x y z w 1 := cancel cancel_mirror₀₁ (by norm_num) (by rw [← m0, e0, part_mirror₀₁])
  have e2 : A 2 = part x y z w 2 := cancel cancel_mirror₁₂ (by norm_num) (by rw [← m1, e1, part_mirror₁₂])
  have c0 : C 0 = part x (-y) z (-w) 0 := cancel cancel_flip₀₁ (by norm_num) (by rw [← f0, e0, part_flip₀])
  have c1 : C 1 = part x (-y) z (-w) 1 := cancel cancel_flip₀₁ (by norm_num) (by rw [← f1, e1, part_flip₁])
  have c2 : C 2 = part x (-y) z (-w) 2 := cancel cancel_flip₁₂ (by norm_num) (by rw [← f2, e2, part_flip₂])
  obtain ⟨kh, ka, ks⟩ := clifford_forced A C h h0
  have right : (A 0)ᴴ * C 0 = 0 := ends_right (B := A 1 + A 2 + C 1 + C 2) fun t => by
    have := h (Pi.single 0 t)
    rwa [show six A C (Pi.single 0 t) = line (A 0) (A 1 + A 2 + C 1 + C 2) (C 0) t by simp [six, line, Fin.sum_univ_three]; abel] at this
  have rest := congrFun (congrFun h0 0) 0
  have h1 := congrFun (congrFun (kh 0) 0) 1
  have a1 := congrFun (congrFun (ka 0 1 (by decide)) 0) 0
  have s := congrFun (congrFun ks 0) 0
  have t1 := congrFun (congrFun right 0) 0
  have t3 := congrFun (congrFun right 0) 2
  simp only [six, Fin.sum_univ_three, e0, e1, e2, c0, c1, c2] at rest h1 a1 s t1 t3
  simp [part, dir, alpha, beta, side, gamma, Matrix.mul_apply, Fin.sum_univ_four] at rest h1 a1 s t1 t3
  have w0 : w = 0 := by
    have : 4 * ((√3 : ℝ) : ℂ) * w ^ 2 = 0 := by linear_combination a1 + 4 * ((√3 : ℝ) : ℂ) * w ^ 2 * Complex.I_sq
    simpa [show √3 ≠ 0 by positivity] using this
  have x0 : x = 6⁻¹ := by linear_combination rest / 6
  have cy : (starRingEnd ℂ) y = y := by linear_combination h1 / 2
  rw [w0] at s t1 t3
  rw [x0] at t1 t3
  simp only [map_inv₀, map_ofNat, map_zero, cy, zero_mul, mul_zero, neg_zero, add_zero] at t1 t3
  have cz : (starRingEnd ℂ) z = -z := by linear_combination 6 * t3
  rw [cz] at t1
  have y2 : 12 * y ^ 2 = 1 := by linear_combination s + 4 * y ^ 2 * Complex.I_sq
  refine ⟨y, z, y2, by linear_combination (-18) * t1 - (3 / 2) * y2, fun j => ?_⟩
  fin_cases j
  · exact ⟨by rw [← x0, ← w0]; exact e0, by rw [← x0, ← neg_zero, ← w0]; exact c0⟩
  · exact ⟨by rw [← x0, ← w0]; exact e1, by rw [← x0, ← neg_zero, ← w0]; exact c1⟩
  · exact ⟨by rw [← x0, ← w0]; exact e2, by rw [← x0, ← neg_zero, ← w0]; exact c2⟩

/-! ## Two sectors -/

/-- The step on one sector, its mirror on the other. -/
def both (k : Fin 3 → ℝ) : Matrix Sites Sites ℂ := fromBlocks (walk k) 0 0 (walk k)ᴴ

/-- The exchange of the sectors with an angle `μ`. -/
def bridge (μ : ℝ) : Matrix Sites Sites ℂ := fromBlocks ((Real.cos μ : ℂ) • 1) ((-Complex.I * Real.sin μ) • 1) ((-Complex.I * Real.sin μ) • 1) ((Real.cos μ : ℂ) • 1)

/-- **The step with a mass.** -/
def pair (μ : ℝ) (k : Fin 3 → ℝ) : Matrix Sites Sites ℂ := both k * bridge μ

theorem walk_unitary' (k : Fin 3 → ℝ) : walk k * (walk k)ᴴ = 1 := mul_eq_one_comm.1 (walk_unitary k)

theorem both_unitary (k : Fin 3 → ℝ) : (both k)ᴴ * both k = 1 := by
  simp [both, fromBlocks_conjTranspose, fromBlocks_multiply, walk_unitary, walk_unitary']

theorem bridge_unitary (μ : ℝ) : (bridge μ)ᴴ * bridge μ = 1 := by
  have p : (Real.cos μ : ℂ) * Real.cos μ + Real.sin μ * Real.sin μ = 1 := by exact_mod_cast (by nlinarith [Real.sin_sq_add_cos_sq μ] : Real.cos μ * Real.cos μ + Real.sin μ * Real.sin μ = 1)
  rw [bridge, fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one]
  simp only [conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, mul_one, ← add_smul, RCLike.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  congr 1
  · rw [show (Real.cos μ : ℂ) * Real.cos μ + Complex.I * Real.sin μ * (-Complex.I * Real.sin μ) = 1 by linear_combination p - (Real.sin μ : ℂ) * Real.sin μ * Complex.I_mul_I, one_smul]
  · rw [show (Real.cos μ : ℂ) * (-Complex.I * Real.sin μ) + Complex.I * Real.sin μ * Real.cos μ = 0 by ring, zero_smul]
  · rw [show Complex.I * (Real.sin μ : ℂ) * Real.cos μ + Real.cos μ * (-Complex.I * Real.sin μ) = 0 by ring, zero_smul]
  · rw [show Complex.I * (Real.sin μ : ℂ) * (-Complex.I * Real.sin μ) + Real.cos μ * Real.cos μ = 1 by linear_combination p - (Real.sin μ : ℂ) * Real.sin μ * Complex.I_mul_I, one_smul]

/-- **Exactly unitary.** -/
theorem pair_unitary (μ : ℝ) (k : Fin 3 → ℝ) : (pair μ k)ᴴ * pair μ k = 1 := by
  rw [pair, conjTranspose_mul, mul_assoc, ← mul_assoc _ (both k), both_unitary, one_mul, bridge_unitary]

theorem pair_double (μ : ℝ) (k : Fin 3 → ℝ) : pair μ k + (pair μ k)ᴴ = ((2 * (Real.cos μ * mean k) : ℝ) : ℂ) • 1 := by
  have d := walk_double k
  rw [pair, conjTranspose_mul, both, bridge, fromBlocks_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add, ← fromBlocks_one, fromBlocks_smul]
  simp only [conjTranspose_smul, conjTranspose_one, conjTranspose_zero, conjTranspose_conjTranspose, mul_zero, add_zero, zero_add, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    RCLike.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg, smul_zero]
  congr 1
  · rw [← smul_add, d, smul_smul]; congr 1; push_cast; ring
  · module
  · module
  · rw [← smul_add, add_comm, d, smul_smul]; congr 1; push_cast; ring

/-- **The wave with a mass.** -/
theorem pair_wave (μ : ℝ) (k : Fin 3 → ℝ) {v : Sites → ℂ} (hv : v ≠ 0) {ω : ℝ} (e : pair μ k *ᵥ v = Complex.exp (-(Complex.I * ω)) • v) : Real.cos ω = Real.cos μ * mean k :=
  phase_of (pair_unitary μ k) (pair_double μ k) hv e

/-- The phase of the positive wave. -/
def phase (μ : ℝ) (k : Fin 3 → ℝ) : ℝ := Real.arccos (Real.cos μ * mean k)

theorem pair_rest {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ Real.pi) : phase μ 0 = μ := by
  simp only [phase, mean, Pi.zero_apply, Real.cos_zero]
  rw [show ((1 : ℝ) + 1 + 1) / 3 = 1 by norm_num, mul_one, Real.arccos_cos h0 h1]

/-- **In motion the phase is larger.** So the curvature at rest is not negative. -/
theorem pair_rises {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ < Real.pi / 2) {k : Fin 3 → ℝ} (hk : mean k < 1) : phase μ 0 < phase μ k := by
  have c : 0 < Real.cos μ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have a : -1 ≤ mean k := by unfold mean; linarith [Real.neg_one_le_cos (k 0), Real.neg_one_le_cos (k 1), Real.neg_one_le_cos (k 2)]
  have z : mean 0 = 1 := by simp [mean]; norm_num
  unfold phase
  refine Real.strictAntiOn_arccos ⟨by nlinarith [Real.cos_le_one μ], by nlinarith [Real.cos_le_one μ]⟩ ⟨by rw [z]; linarith, by rw [z]; linarith [Real.cos_le_one μ]⟩ ?_
  rw [z]; exact mul_lt_mul_of_pos_left hk c

/-- The inversion of space: it exchanges the sectors. -/
def swap : Matrix Sites Sites ℂ := fromBlocks 0 gamma gamma 0

theorem gamma_walk (k : Fin 3 → ℝ) : gamma * (walk k)ᴴ = walk (-k) * gamma := by
  have t : gamma * turn k = -(turn (-k) * gamma) := by
    unfold turn
    rw [show tilt (-k) = tilt k by simp [tilt], show tilt' (-k) = tilt' k by simp [tilt']]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gamma, five, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  rw [walk_adjoint, walk, show mean (-k) = mean k by simp [mean], mul_sub, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, t, mul_one, one_mul, smul_neg, sub_neg_eq_add]

/-- **Inversion of space keeps the step with a mass.** -/
theorem parity (μ : ℝ) (k : Fin 3 → ℝ) : swap * pair μ k = pair μ (-k) * swap := by
  have a := gamma_walk k
  have b : gamma * walk k = (walk (-k))ᴴ * gamma := by
    have := congrArg conjTranspose a
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, gamma_hermitian.eq] at this
    calc gamma * walk k = gamma * (walk k * gamma) * gamma := by rw [mul_assoc, mul_assoc, gamma_square, mul_one]
      _ = _ := by rw [this, ← mul_assoc, gamma_square, one_mul]
  have p : swap * both k = both (-k) * swap := by simp [swap, both, fromBlocks_multiply, a, b]
  have q : swap * bridge μ = bridge μ * swap := by simp [swap, bridge, fromBlocks_multiply]
  rw [pair, pair, ← mul_assoc, p, mul_assoc, q, mul_assoc]

end E8Action.ForwardStep
