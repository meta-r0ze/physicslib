import E8Action.WilsonPointForced
import E8Action.CommonResponse
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# What a unitary step of one hop cannot do

Along a line of momenta a step of one hop is `U(t) = e^{it} A + B + e^{−it} C` (`Reach`).

* `ends_right`: if it is unitary at each `t`, then `Aᴴ C = 0`.
* `generator_ends`: take a differentiable family of such steps that starts at the identity. Its generator `H` has one hop too, with the parts `P` and `Pᴴ`. Then `P² = 0`.
* `equal_strengths`: for `H = H₀ − v α sin t + b β cos t` this says `b² = v²`. So **the Wilson term must be exactly as strong as the speed.** It cannot be stronger, and it cannot be absent.
* `no_six_neighbours`: with the steps `±eⱼ` and the stay only, it also holds on the line `e₀ + e₁`. There it says `2b² = v²`. Both together give `b = v = 0`. So **no such family has a Dirac or a Dirac and Wilson generator.**
* `speed_le`: `A − C` is the change of the step with the momentum at rest. It never makes a state longer. So no group speed is more than one step on the line for each update.
* `diagonal_speed`: on the line `e₀ + e₁ + e₂` with the steps `±eⱼ`, a speed `c` in all directions obeys `3 c² ≤ 1`.

**Not covered by the generator law.** A step of a fixed duration that is not in a family from the identity. A family that starts at a moving step. A step of more than one hop. A larger register in which `P` is not the matrix here.
-/

noncomputable section
open Matrix Filter Topology
namespace E8Action.OneHop

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A step on a line of momenta, from its three parts. -/
def line (A B C : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ := Complex.exp (Complex.I * t) • A + B + Complex.exp (-(Complex.I * t)) • C

/-- Reach one along a line of momenta. -/
def Reach (U : ℝ → Matrix n n ℂ) : Prop := ∃ A B C : Matrix n n ℂ, ∀ t : ℝ, U t = line A B C t

omit [DecidableEq n] in
theorem square_parts (A B C : Matrix n n ℂ) (t : ℝ) : (line A B C t)ᴴ * line A B C t =
    (Complex.exp (-(Complex.I * t)) * Complex.exp (-(Complex.I * t))) • (Aᴴ * C) + Complex.exp (-(Complex.I * t)) • (Aᴴ * B + Bᴴ * C) + (Aᴴ * A + Bᴴ * B + Cᴴ * C) +
      Complex.exp (Complex.I * t) • (Bᴴ * A + Cᴴ * B) + (Complex.exp (Complex.I * t) * Complex.exp (Complex.I * t)) • (Cᴴ * A) := by
  have s : star (Complex.exp (Complex.I * t)) = Complex.exp (-(Complex.I * t)) := by rw [RCLike.star_def, ← Complex.exp_conj]; congr 1; simp
  have s' : star (Complex.exp (-(Complex.I * t))) = Complex.exp (Complex.I * t) := by rw [← s, star_star]
  have u : Complex.exp (Complex.I * t) * Complex.exp (-(Complex.I * t)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have u' : Complex.exp (-(Complex.I * t)) * Complex.exp (Complex.I * t) = 1 := by rw [mul_comm, u]
  simp only [line, conjTranspose_add, conjTranspose_smul, s, s', add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, u, u', one_smul, smul_add]
  abel

/-- **The two ends of a unitary step are at right angles.** -/
theorem ends_right {A B C : Matrix n n ℂ} (h : ∀ t, (line A B C t)ᴴ * line A B C t = 1) : Aᴴ * C = 0 := by
  have four (t : ℝ) : (Complex.exp (-(Complex.I * t)) * Complex.exp (-(Complex.I * t))) • (Aᴴ * C) + (Complex.exp (Complex.I * t) * Complex.exp (Complex.I * t)) • (Cᴴ * A) = 0 := by
    have q : Complex.exp (Complex.I * ((t + Real.pi / 2 : ℝ) : ℂ)) = Complex.I * Complex.exp (Complex.I * t) := by
      rw [show Complex.I * ((t + Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 * Complex.I + Complex.I * t by push_cast; ring, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
    have q' : Complex.exp (-(Complex.I * ((t + Real.pi / 2 : ℝ) : ℂ))) = -Complex.I * Complex.exp (-(Complex.I * t)) := by
      rw [Complex.exp_neg, q, mul_inv, Complex.inv_I, Complex.exp_neg]
    have p : Complex.exp (Complex.I * ((t + Real.pi : ℝ) : ℂ)) = -Complex.exp (Complex.I * t) := by
      rw [show Complex.I * ((t + Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I + Complex.I * t by push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    have p' : Complex.exp (-(Complex.I * ((t + Real.pi : ℝ) : ℂ))) = -Complex.exp (-(Complex.I * t)) := by rw [Complex.exp_neg, p, inv_neg, Complex.exp_neg]
    have r : Complex.exp (Complex.I * ((t - Real.pi / 2 : ℝ) : ℂ)) = -Complex.I * Complex.exp (Complex.I * t) := by
      rw [show Complex.I * ((t - Real.pi / 2 : ℝ) : ℂ) = -((Real.pi : ℂ) / 2 * Complex.I) + Complex.I * t by push_cast; ring, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    have r' : Complex.exp (-(Complex.I * ((t - Real.pi / 2 : ℝ) : ℂ))) = Complex.I * Complex.exp (-(Complex.I * t)) := by
      rw [Complex.exp_neg, r, mul_inv, inv_neg, Complex.inv_I, neg_neg, Complex.exp_neg]
    have a := h t
    have b := h (t + Real.pi)
    have c := h (t + Real.pi / 2)
    have d := h (t - Real.pi / 2)
    rw [square_parts] at a b c d
    rw [p, p'] at b
    rw [q, q'] at c
    rw [r, r'] at d
    have i2 (x : ℂ) : Complex.I * x * (Complex.I * x) = -(x * x) := by linear_combination x * x * Complex.I_mul_I
    have i3 (x : ℂ) : -Complex.I * x * (-Complex.I * x) = -(x * x) := by linear_combination x * x * Complex.I_mul_I
    rw [i2, i3] at c d
    set X := Aᴴ * C
    set Y := Cᴴ * A
    set z := Complex.exp (Complex.I * t)
    set w := Complex.exp (-(Complex.I * t))
    have k := congrArg₂ (· - ·) (congrArg₂ (· + ·) a b) (congrArg₂ (· + ·) c d)
    simp only [sub_self] at k
    have e' : (4 : ℂ) • ((w * w) • X + (z * z) • Y) = 0 := by refine Eq.trans ?_ k; module
    exact (smul_eq_zero.1 e').resolve_left (by norm_num)
  have a := four 0
  have b := four (Real.pi / 4)
  have q : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = Complex.I := by
    rw [← Complex.exp_add, show Complex.I * ((Real.pi / 4 : ℝ) : ℂ) + Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have q' : Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) * Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) = -Complex.I := by
    rw [Complex.exp_neg, ← mul_inv, q, Complex.inv_I]
  rw [q, q'] at b
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one, one_smul] at a
  have c : (2 : ℂ) • (Aᴴ * C) = 0 := by
    have : (2 : ℂ) • (Aᴴ * C) = (Aᴴ * C + Cᴴ * A) + Complex.I • ((-Complex.I) • (Aᴴ * C) + Complex.I • (Cᴴ * A)) := by
      rw [smul_add, smul_smul, smul_smul, mul_neg, Complex.I_mul_I]; module
    rw [this, a, b, smul_zero, add_zero]
  exact (smul_eq_zero.1 c).resolve_left two_ne_zero

/-- **The ends of the generator.** -/
theorem generator_ends (A B C : ℝ → Matrix n n ℂ) (A' C' : Matrix n n ℂ) (h : ∀ τ t, (line (A τ) (B τ) (C τ) t)ᴴ * line (A τ) (B τ) (C τ) t = 1) (hA : A 0 = 0) (hC : C 0 = 0)
    (dA : ∀ i j, HasDerivAt (fun τ => A τ i j) (A' i j) 0) (dC : ∀ i j, HasDerivAt (fun τ => C τ i j) (C' i j) 0) : A'ᴴ * C' = 0 := by
  ext i j
  have lim : Tendsto (fun τ : ℝ => ∑ k, star ((τ : ℂ)⁻¹ * A τ k i) * ((τ : ℂ)⁻¹ * C τ k j)) (𝓝[≠] 0) (𝓝 (∑ k, star (A' k i) * C' k j)) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    have a := (hasDerivAt_iff_tendsto_slope.1 (dA k i))
    have c := (hasDerivAt_iff_tendsto_slope.1 (dC k j))
    refine ((continuous_star.tendsto _).comp (a.congr fun τ => ?_)).mul (c.congr fun τ => ?_) <;> simp [slope_def_module, hA, hC]
  have zero : (fun τ : ℝ => ∑ k, star ((τ : ℂ)⁻¹ * A τ k i) * ((τ : ℂ)⁻¹ * C τ k j)) = fun _ => 0 := by
    funext τ
    have e := congrFun (congrFun (ends_right (h τ)) i) j
    simp only [mul_apply, conjTranspose_apply, Matrix.zero_apply] at e
    have : ∑ k, star ((τ : ℂ)⁻¹ * A τ k i) * ((τ : ℂ)⁻¹ * C τ k j) = star (τ : ℂ)⁻¹ * (τ : ℂ)⁻¹ * ∑ k, star (A τ k i) * C τ k j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [star_mul']; ring
    rw [this, e, mul_zero]
  rw [zero] at lim
  simpa [mul_apply] using (tendsto_nhds_unique lim tendsto_const_nhds)

/-- For the generator `H = H₀ + e^{it} P + e^{−it} Pᴴ`: **`P² = 0`.** -/
theorem generator_square (A B C : ℝ → Matrix n n ℂ) (P : Matrix n n ℂ) (h : ∀ τ t, (line (A τ) (B τ) (C τ) t)ᴴ * line (A τ) (B τ) (C τ) t = 1) (hA : A 0 = 0) (hC : C 0 = 0)
    (dA : ∀ i j, HasDerivAt (fun τ => A τ i j) ((-Complex.I • P) i j) 0) (dC : ∀ i j, HasDerivAt (fun τ => C τ i j) ((-Complex.I • Pᴴ) i j) 0) : P * P = 0 := by
  have e := generator_ends A B C _ _ h hA hC dA dC
  rw [conjTranspose_smul, smul_mul_smul_comm] at e
  have : star (-Complex.I) * -Complex.I = 1 := by simp
  rw [this, one_smul, ← conjTranspose_mul] at e
  exact conjTranspose_eq_zero.1 e

/-- **The Wilson term is as strong as the speed.** `P` is the end part of `−v α sin t + b β cos t`. -/
theorem equal_strengths [Nonempty n] {β α : Matrix n n ℂ} (hβ : β * β = 1) (hα : α * α = 1) (hac : β * α = -(α * β)) {b v : ℝ}
    (h : ((b / 2 : ℂ) • β + (Complex.I * v / 2) • α) * ((b / 2 : ℂ) • β + (Complex.I * v / 2) • α) = 0) : b ^ 2 = v ^ 2 := by
  rw [WilsonPointForced.sum_sq β α hβ hα hac] at h
  obtain ⟨i⟩ := ‹Nonempty n›
  have e := congrFun (congrFun h i) i
  rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply] at e
  have : (b : ℂ) ^ 2 = (v : ℂ) ^ 2 := by linear_combination 4 * e - v ^ 2 * Complex.I_sq
  exact_mod_cast this

/-- **Six neighbours and the stay leave nothing.** `P₀` and `P₁` are the ends on two axes, and their sum is the end on the diagonal line. -/
theorem no_six_neighbours [Nonempty n] {β α α' : Matrix n n ℂ} (hβ : β * β = 1) (hα : α * α = 1) (hα' : α' * α' = 1) (hac : β * α = -(α * β)) (hac' : β * α' = -(α' * β)) (haa : α * α' = -(α' * α)) {b v : ℝ}
    (h0 : ((b / 2 : ℂ) • β + (Complex.I * v / 2) • α) * ((b / 2 : ℂ) • β + (Complex.I * v / 2) • α) = 0)
    (h1 : (((b / 2 : ℂ) • β + (Complex.I * v / 2) • α) + ((b / 2 : ℂ) • β + (Complex.I * v / 2) • α')) * (((b / 2 : ℂ) • β + (Complex.I * v / 2) • α) + ((b / 2 : ℂ) • β + (Complex.I * v / 2) • α')) = 0) :
    b = 0 ∧ v = 0 := by
  have e0 := equal_strengths hβ hα hac h0
  have x : (((b / 2 : ℂ) • β + (Complex.I * v / 2) • α) + ((b / 2 : ℂ) • β + (Complex.I * v / 2) • α')) * (((b / 2 : ℂ) • β + (Complex.I * v / 2) • α) + ((b / 2 : ℂ) • β + (Complex.I * v / 2) • α')) =
      ((b : ℂ) ^ 2 + (Complex.I * v) ^ 2 / 2) • (1 : Matrix n n ℂ) := by
    simp only [add_mul, mul_add, smul_mul_smul_comm, hβ, hα, hα', hac, hac', haa, smul_neg]
    module
  rw [x] at h1
  obtain ⟨i⟩ := ‹Nonempty n›
  have e := congrFun (congrFun h1 i) i
  rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply] at e
  have e1 : 2 * (b : ℂ) ^ 2 = (v : ℂ) ^ 2 := by linear_combination 2 * e - v ^ 2 * Complex.I_sq
  have e2 : 2 * b ^ 2 = v ^ 2 := by exact_mod_cast e1
  constructor <;> nlinarith

/-! ## Speed -/

/-- **One hop is the limit of the speed.** -/
theorem speed_le {A B C : Matrix n n ℂ} (h : ∀ t, (line A B C t)ᴴ * line A B C t = 1) (x : n → ℂ) : CommonResponse.nsq ((A - C) *ᵥ x) ≤ CommonResponse.nsq x := by
  have keep (t : ℝ) : CommonResponse.nsq (line A B C t *ᵥ x) = CommonResponse.nsq x := by
    unfold CommonResponse.nsq
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]
  have half : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by rw [mul_comm]; push_cast; exact Complex.exp_pi_div_two_mul_I
  have half' : Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) = -Complex.I := by rw [Complex.exp_neg, half, Complex.inv_I]
  have p := keep (Real.pi / 2)
  have q := keep (-(Real.pi / 2))
  unfold line at p q
  rw [half, half'] at p
  rw [show Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) = -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) by push_cast; ring, neg_neg, half, half'] at q
  have s : CommonResponse.nsq ((Complex.I • A + B + -Complex.I • C) *ᵥ x) + CommonResponse.nsq ((-Complex.I • A + B + Complex.I • C) *ᵥ x) = 2 * CommonResponse.nsq ((A - C) *ᵥ x) + 2 * CommonResponse.nsq (B *ᵥ x) := by
    simp only [CommonResponse.nsq, dotProduct, Complex.re_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [add_mulVec, sub_mulVec, smul_mulVec, neg_mulVec]; ring
  have b0 : 0 ≤ CommonResponse.nsq (B *ᵥ x) := by
    simp only [CommonResponse.nsq, dotProduct, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => by simp; nlinarith [mul_self_nonneg ((B *ᵥ x) i).re, mul_self_nonneg ((B *ᵥ x) i).im]
  linarith

/-- **A speed `c` in all directions, on the diagonal line.** The three changes with the momentum are `c Sⱼ V`, with a unitary `V` and three involutions that anticommute. -/
theorem diagonal_speed [Nonempty n] {A B C V : Matrix n n ℂ} (h : ∀ t, (line A B C t)ᴴ * line A B C t = 1) (S : Fin 3 → Matrix n n ℂ) (hS : ∀ i, S i * S i = 1) (hh : ∀ i, (S i)ᴴ = S i)
    (ha : ∀ i j, i ≠ j → S i * S j = -(S j * S i)) (hV : Vᴴ * V = 1) (c : ℝ) (e : A - C = (c : ℂ) • ((S 0 + S 1 + S 2) * V)) : 3 * c ^ 2 ≤ 1 := by
  obtain ⟨i⟩ := ‹Nonempty n›
  have g := speed_le h (Pi.single i 1)
  have q : (A - C)ᴴ * (A - C) = ((3 * c ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    have t : (S 0 + S 1 + S 2) * (S 0 + S 1 + S 2) = (3 : ℂ) • (1 : Matrix n n ℂ) := by
      simp only [add_mul, mul_add, hS, ha 0 1 (by decide), ha 0 2 (by decide), ha 1 2 (by decide)]
      module
    rw [e, conjTranspose_smul, conjTranspose_mul, conjTranspose_add, conjTranspose_add, hh, hh, hh, smul_mul_smul_comm, mul_assoc, ← mul_assoc _ _ V, t, smul_mul_assoc, one_mul, mul_smul_comm, hV, smul_smul]
    congr 1
    rw [RCLike.star_def, Complex.conj_ofReal]; push_cast; ring
  have l : CommonResponse.nsq ((A - C) *ᵥ Pi.single i 1) = 3 * c ^ 2 := by
    unfold CommonResponse.nsq
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, q, smul_mulVec, one_mulVec, dotProduct_smul]
    simp only [smul_eq_mul, Complex.re_ofReal_mul]
    simp
  have r : CommonResponse.nsq (Pi.single i 1 : n → ℂ) = 1 := by unfold CommonResponse.nsq; simp
  rw [l, r] at g; exact g

end E8Action.OneHop
