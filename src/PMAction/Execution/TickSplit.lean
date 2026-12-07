import PMAction.SplitGenerator
import PMAction.Execution.ModeRecord
import PMAction.VaryingFields
import Mathlib.Analysis.Complex.ExponentialBounds
import PMAction.VacuumIteration
import PMSubstrate.ClockScale

/-!
# The ordered tick and the record's update

A record's update is `exp(-i tau H)` (`ModeRecord.modeUpdate`). KA's tick is an ordered product: the
on-site coin and the three direction rotations (`WilsonSplit.momentumUpdate`). Both start at the
identity, and both have derivative `-i H(k)` at `tau = 0` (`WilsonSplit.momentumUpdate_deriv`,
`modeUpdate_deriv`), with `H(k)` the Wilson-detuned domain-wall Hamiltonian (`tick_first_order`): the
ordered tick is the record's update to first order in the tick.

The second-order remainder is also bounded. The norm bounds are `‖onsiteHamiltonian‖ ≤ 4`,
`‖D_j‖ ≤ 2`, hence `‖H(k)‖ ≤ 10`; `S = 10` is the uniform generator bound. The exponential
remainder is `‖exp X − 1 − X‖ ≤ ‖X‖²(‖X‖ e^{‖X‖} + 1/2)`, and the rotation remainder is
`‖rotation B τ − 1 − τ(iB)‖ ≤ τ²(1/2 + τ/6‖B‖)`. The product expansion of the four factors gives
`tick_second_order`: for `0 ≤ τ`,
`‖momentumUpdate k τ − modeUpdate H τ‖ ≤ C(τ) τ²`, where `C(τ) = prodRem τ + facRem τ` is the
explicit crude constant defined above. `tick_remainder_at_record_tick` evaluates this at
`ClockScale.recordTick = 1/43`. That constant is crude (about `31.8` at `1/43`, no content there).
With per-factor constants and one factor at a time (`mul_step`), `tick_remainder_physical` gives
`<= 1/10` at `1/43` for every momentum; numerically the error is about `13 τ² ≈ 0.007`.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PMAction.Execution.TickSplit
open Matrix ConcreteFermion NormedSpace
open scoped Matrix.Norms.Operator
local instance {n : Type*} [Fintype n] : TopologicalSpace (Matrix n n ℂ) :=
  (Matrix.linftyOpNormedAddCommGroup : NormedAddCommGroup (Matrix n n ℂ)).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
local notation "M" => Matrix Sites Sites ℂ

/-- The record's update has derivative `-i H` at `tau = 0`. -/
theorem modeUpdate_deriv (H : Matrix Sites Sites ℂ) :
    HasDerivAt (ModeRecord.modeUpdate H) ((-Complex.I) • H) (0 : ℝ) := by
  have he : ModeRecord.modeUpdate H = fun τ : ℝ => exp (τ • ((-Complex.I) • H)) := by
    funext τ
    unfold ModeRecord.modeUpdate
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    apply congrArg exp
    have hc : (-Complex.I) * (τ : ℂ) = (τ : ℂ) * (-Complex.I) := mul_comm _ _
    exact congrArg (fun c : ℂ => c • H) hc
  rw [he]
  have h := hasDerivAt_exp_smul_const ((-Complex.I) • H) (0 : ℝ)
  simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using h

/-- **The ordered tick is the record's update to first order**: both have the same derivative
`-i H(k)` at `tau = 0`. -/
theorem tick_first_order (k : Fin 3 → ℝ) :
    HasDerivAt (WilsonSplit.momentumUpdate k)
        ((-Complex.I) • hamiltonian k (DomainWallSpectrum.wilson k)) (0 : ℝ) ∧
      HasDerivAt (ModeRecord.modeUpdate (hamiltonian k (DomainWallSpectrum.wilson k)))
        ((-Complex.I) • hamiltonian k (DomainWallSpectrum.wilson k)) (0 : ℝ) :=
  ⟨WilsonSplit.momentumUpdate_deriv k, modeUpdate_deriv _⟩

/-- Both start at the identity. -/
theorem tick_at_zero (k : Fin 3 → ℝ) :
    WilsonSplit.momentumUpdate k 0 = 1 ∧
      ModeRecord.modeUpdate (hamiltonian k (DomainWallSpectrum.wilson k)) 0 = 1 := by
  refine ⟨WilsonSplit.momentumUpdate_zero k, ?_⟩
  simp [ModeRecord.modeUpdate]

def S : ℝ := 10

lemma onsite_norm_le : ‖WilsonSplit.onsiteHamiltonian‖ ≤ 4 := by
  rw [Matrix.linfty_opNorm_def]
  have h : (Finset.univ.sup fun i => ∑ j, ‖WilsonSplit.onsiteHamiltonian i j‖₊) ≤ (4 : NNReal) := by
    refine Finset.sup_le fun i _ => ?_
    fin_cases i <;>
      norm_num [WilsonSplit.onsiteHamiltonian, hamiltonian, DomainWallSpectrum.H,
        DomainWallSpectrum.momentum, DomainWallSpectrum.hop, DomainWallSpectrum.back,
        DomainWallSpectrum.plus, DomainWallSpectrum.minus, beta, gamma, fromBlocks,
        Fin.sum_univ_four, Fintype.sum_sum_type, vecMul, dotProduct]
  exact_mod_cast h

lemma direction_norm_le (j : Fin 3) (q : ℝ) : ‖WilsonSplit.directionSymbol j q‖ ≤ 2 := by
  have hsin : ‖Complex.sin (q : ℂ)‖₊ ≤ (1 : NNReal) := by
    rw [← NNReal.coe_le_coe, coe_nnnorm, ← Complex.ofReal_sin q,
      Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one q
  have hcos : ‖Complex.cos (q : ℂ)‖₊ ≤ (1 : NNReal) := by
    rw [← NNReal.coe_le_coe, coe_nnnorm, ← Complex.ofReal_cos q,
      Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one q
  rw [Matrix.linfty_opNorm_def]
  have h : (Finset.univ.sup fun i => ∑ j' , ‖WilsonSplit.directionSymbol j q i j'‖₊) ≤ (2 : NNReal) := by
    refine Finset.sup_le fun i _ => ?_
    fin_cases j <;> fin_cases i <;>
      simp [WilsonSplit.directionSymbol, fromBlocks, beta, alpha, Fin.sum_univ_four] <;>
      nlinarith [hsin, hcos]
  exact_mod_cast h

lemma hamiltonian_norm_le (k : Fin 3 → ℝ) :
    ‖hamiltonian k (DomainWallSpectrum.wilson k)‖ ≤ 10 := by
  have h := WilsonSplit.generator_identity k
  have hsum : ‖∑ j, WilsonSplit.directionSymbol j (k j)‖ ≤
      ∑ j, ‖WilsonSplit.directionSymbol j (k j)‖ := by
    simpa using norm_sum_le (s := Finset.univ)
      (f := fun j => WilsonSplit.directionSymbol j (k j))
  have hDsum : ∑ j, ‖WilsonSplit.directionSymbol j (k j)‖ ≤ ∑ j, (2 : ℝ) :=
    Finset.sum_le_sum fun j _ => direction_norm_le j (k j)
  calc ‖hamiltonian k (DomainWallSpectrum.wilson k)‖ =
      ‖WilsonSplit.onsiteHamiltonian - ∑ j, WilsonSplit.directionSymbol j (k j)‖ := by rw [h]
    _ ≤ ‖WilsonSplit.onsiteHamiltonian‖ + ‖∑ j, WilsonSplit.directionSymbol j (k j)‖ :=
        norm_sub_le _ _
    _ ≤ 4 + ∑ j, ‖WilsonSplit.directionSymbol j (k j)‖ := by
        have h0 := onsite_norm_le
        linarith
    _ ≤ 4 + ∑ j, (2 : ℝ) := by linarith
    _ = 10 := by rw [Fin.sum_univ_three]; norm_num




lemma exp_factor_bound {A : M} (hA : ‖A‖ ≤ S) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖exp (τ • A) - 1 - τ • A‖ ≤ S ^ 3 * (1 + τ) ^ 2 * Real.exp (S * τ) * τ ^ 2 := by
  have h := VaryingFields.exp_second (R := M) (τ • A)
  have hz : ‖τ • A‖ ≤ S * τ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]
    nlinarith [mul_le_mul_of_nonneg_left hA hτ]
  have hz0 : 0 ≤ ‖τ • A‖ := norm_nonneg _
  have hexp : Real.exp ‖τ • A‖ ≤ Real.exp (S * τ) := Real.exp_le_exp.mpr hz
  have hnorm : ‖exp (τ • A) - 1 - τ • A‖ ≤
      ‖exp (τ • A) - (1 + τ • A + (1 / 2 : ℝ) • (τ • A) ^ 2)‖ +
        ‖(1 / 2 : ℝ) • (τ • A) ^ 2‖ := by
    rw [show exp (τ • A) - 1 - τ • A =
      (exp (τ • A) - (1 + τ • A + (1 / 2 : ℝ) • (τ • A) ^ 2)) +
        (1 / 2 : ℝ) • (τ • A) ^ 2 by abel]
    exact norm_add_le _ _
  have h2 : ‖(1 / 2 : ℝ) • (τ • A) ^ 2‖ ≤ (S * τ) ^ 2 / 2 := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    calc (1 / 2) * ‖(τ • A) ^ 2‖ ≤ (1 / 2) * (‖τ • A‖ * ‖τ • A‖) := by
          gcongr
          rw [pow_two]
          exact norm_mul_le _ _
      _ ≤ (S * τ) ^ 2 / 2 := by nlinarith [hz0, hz]
  have hSτ : 0 ≤ S * τ := mul_nonneg (by unfold S; norm_num) hτ
  have h1 : ‖exp (τ • A) - (1 + τ • A + (1 / 2 : ℝ) • (τ • A) ^ 2)‖ ≤
      (S * τ) ^ 3 * Real.exp (S * τ) := by
    refine h.trans ?_
    exact mul_le_mul (pow_le_pow_left₀ hz0 hz 3) hexp
      (Real.exp_pos _).le (pow_nonneg hSτ 3)
  have hsum : ‖exp (τ • A) - 1 - τ • A‖ ≤
      (S * τ) ^ 3 * Real.exp (S * τ) + (S * τ) ^ 2 / 2 := by
    linarith [hnorm, h1, h2]
  have hE : (S * τ) ^ 3 * Real.exp (S * τ) + (S * τ) ^ 2 / 2 ≤
      S ^ 3 * (1 + τ) ^ 2 * Real.exp (S * τ) * τ ^ 2 := by
    have hS0 : 0 ≤ S := by unfold S; norm_num
    have he : 1 ≤ Real.exp (S * τ) := Real.one_le_exp (by positivity)
    have hτ1 : 0 ≤ τ ^ 2 := sq_nonneg τ
    have hpoly : (S * τ) ^ 3 + (S * τ) ^ 2 / 2 ≤
        S ^ 3 * (1 + τ) ^ 2 * τ ^ 2 := by
      have e : S ^ 3 * (1 + τ) ^ 2 * τ ^ 2 - ((S * τ) ^ 3 + (S * τ) ^ 2 / 2) =
          S ^ 2 * τ ^ 2 * (S * (1 + τ + τ ^ 2) - 1 / 2) := by ring
      have hpos : 0 ≤ S ^ 2 * τ ^ 2 * (S * (1 + τ + τ ^ 2) - 1 / 2) := by
        have hSge : 1 ≤ S := by unfold S; norm_num
        have h1 : 0 ≤ S * (1 + τ + τ ^ 2) - 1 / 2 := by
          nlinarith [sq_nonneg τ, hτ, hSge]
        positivity
      linarith
    have : (S * τ) ^ 3 * Real.exp (S * τ) + (S * τ) ^ 2 / 2 ≤
        S ^ 3 * (1 + τ) ^ 2 * τ ^ 2 * Real.exp (S * τ) := by
      calc _ ≤ (S * τ) ^ 3 * Real.exp (S * τ) + (S * τ) ^ 2 / 2 * Real.exp (S * τ) := by
            have h2e : (S * τ) ^ 2 / 2 ≤ (S * τ) ^ 2 / 2 * Real.exp (S * τ) := by
              nlinarith
            linarith
        _ = ((S * τ) ^ 3 + (S * τ) ^ 2 / 2) * Real.exp (S * τ) := by ring
        _ ≤ (S ^ 3 * (1 + τ) ^ 2 * τ ^ 2) * Real.exp (S * τ) :=
            mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  linarith



lemma rotation_factor_bound (B : M) (hB : ‖B‖ ≤ 2) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖LocalUnitary.rotation B τ - 1 - τ • (Complex.I • B)‖ ≤
      S ^ 3 * (1 + τ) ^ 2 * Real.exp (S * τ) * τ ^ 2 := by
  have hcos1 : ‖(Real.cos τ - 1 : ℂ) • (1 : M)‖ ≤ τ ^ 2 / 2 := by
    have hcos : 1 - τ ^ 2 / 2 ≤ Real.cos τ := Real.one_sub_sq_div_two_le_cos
    have hle : Real.cos τ ≤ 1 := Real.cos_le_one τ
    have hnon : 0 ≤ 1 - Real.cos τ := by linarith
    have habs : |Real.cos τ - 1| = 1 - Real.cos τ := by
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [norm_smul]
    have hcast : (Real.cos τ : ℂ) - 1 = ((Real.cos τ - 1 : ℝ) : ℂ) := by norm_num
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, habs]
    norm_num
    nlinarith
  have hsin : ‖(Complex.I * (Real.sin τ - τ : ℂ)) • B‖ ≤ τ ^ 3 / 6 * 2 := by
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul]
    have hcast : (Real.sin τ : ℂ) - τ = ((Real.sin τ - τ : ℝ) : ℂ) := by norm_num
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    have hs : |Real.sin τ - τ| ≤ |τ| ^ 3 / 6 := by
      have := Real.abs_sub_sin_le τ
      simpa [abs_sub_comm] using this
    have hta : |τ| = τ := abs_of_nonneg hτ
    rw [hta] at hs
    have hsin1 : ‖B‖ ≤ 2 := hB
    have hmul := mul_le_mul hs hsin1 (norm_nonneg _) (by positivity)
    linarith
  have heq : LocalUnitary.rotation B τ - 1 - τ • (Complex.I • B) =
      (Real.cos τ - 1 : ℂ) • (1 : M) + (Complex.I * (Real.sin τ - τ : ℂ)) • B := by
    simp only [LocalUnitary.rotation]
    module
  rw [heq]
  have hmain : ‖(Real.cos τ - 1 : ℂ) • (1 : M) +
      (Complex.I * (Real.sin τ - τ : ℂ)) • B‖ ≤ τ ^ 2 / 2 + τ ^ 3 / 6 * 2 := by
    linarith [norm_add_le ((Real.cos τ - 1 : ℂ) • (1 : M))
      ((Complex.I * (Real.sin τ - τ : ℂ)) • B), hcos1, hsin]
  have hpoly : τ ^ 2 / 2 + τ ^ 3 / 6 * 2 ≤ S ^ 3 * (1 + τ) ^ 2 * Real.exp (S * τ) * τ ^ 2 := by
    have hSge : (1 : ℝ) ≤ S := by unfold S; norm_num
    have he : 1 ≤ Real.exp (S * τ) := Real.one_le_exp (by positivity)
    have hbase : 0 ≤ S ^ 3 * (1 + τ) ^ 2 * Real.exp (S * τ) := by positivity
    have hcoef : (1 / 2 : ℝ) + τ / 3 ≤ S ^ 3 * (1 + τ) ^ 2 := by
      have hSbig : (1 : ℝ) ≤ S ^ 3 := by unfold S; norm_num
      nlinarith [sq_nonneg τ, hτ, hSbig, pow_nonneg (by positivity : (0:ℝ) ≤ τ) 2]
    have hcoef' : τ ^ 2 / 2 + τ ^ 3 / 6 * 2 ≤
        (S ^ 3 * (1 + τ) ^ 2) * τ ^ 2 := by nlinarith [sq_nonneg τ, hτ]
    calc τ ^ 2 / 2 + τ ^ 3 / 6 * 2 ≤ (S ^ 3 * (1 + τ) ^ 2) * τ ^ 2 := hcoef'
      _ ≤ S ^ 3 * (1 + τ) ^ 2 * Real.exp (S * τ) * τ ^ 2 := by
          have hCnon : 0 ≤ S ^ 3 * (1 + τ) ^ 2 * τ ^ 2 := by positivity
          calc (S ^ 3 * (1 + τ) ^ 2) * τ ^ 2 =
              S ^ 3 * (1 + τ) ^ 2 * τ ^ 2 * 1 := by ring
            _ ≤ S ^ 3 * (1 + τ) ^ 2 * τ ^ 2 * Real.exp (S * τ) :=
                mul_le_mul_of_nonneg_left he hCnon
            _ = S ^ 3 * (1 + τ) ^ 2 * Real.exp (S * τ) * τ ^ 2 := by ring
  linarith

def facRem (τ : ℝ) : ℝ := S ^ 3 * (1 + τ) ^ 2 * Real.exp (S * τ)

def prodRem (τ : ℝ) : ℝ :=
  let m := 1 + 2 * τ * S + facRem τ * τ ^ 2
  4 * facRem τ * m ^ 3 + 4 * S ^ 2 + 2 * S ^ 2 * m ^ 2 + facRem τ

lemma norm_mul4_le (a b c d : M) :
    ‖a * b * c * d‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by
  calc ‖a * b * c * d‖ = ‖((a * b) * c) * d‖ := by rfl
    _ ≤ ‖(a * b) * c‖ * ‖d‖ := norm_mul_le _ _
    _ ≤ (‖a * b‖ * ‖c‖) * ‖d‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ ((‖a‖ * ‖b‖) * ‖c‖) * ‖d‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) (norm_nonneg _)
    _ = ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by ring

lemma prod_bound4 {A B C D : M} {a b c d : ℝ}
    (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) (hC : ‖C‖ ≤ c) (hD : ‖D‖ ≤ d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (_hd : 0 ≤ d) :
    ‖A * B * C * D‖ ≤ a * b * c * d := by
  have h1 : ‖A‖ * ‖B‖ ≤ a * b := mul_le_mul hA hB (norm_nonneg _) ha
  have h2 : ‖A‖ * ‖B‖ * ‖C‖ ≤ a * b * c :=
    mul_le_mul h1 hC (norm_nonneg _) (mul_nonneg ha hb)
  have h3 : ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖ ≤ a * b * c * d :=
    mul_le_mul h2 hD (norm_nonneg _) (mul_nonneg (mul_nonneg ha hb) hc)
  calc ‖A * B * C * D‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖ := norm_mul4_le _ _ _ _
    _ ≤ a * b * c * d := h3

lemma norm_add4 {R : Type*} [NormedAddCommGroup R] (a b c d : R) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  have h1 := norm_add_le (a + b + c) d
  have h2 := norm_add_le (a + b) c
  have h3 := norm_add_le a b
  linarith

set_option maxHeartbeats 1000000 in
lemma product_bound {F0 F1 F2 F3 A0 A1 A2 A3 : M} {τ : ℝ} (hτ : 0 ≤ τ)
    (hA0 : ‖A0‖ ≤ S) (hA1 : ‖A1‖ ≤ S) (hA2 : ‖A2‖ ≤ S) (hA3 : ‖A3‖ ≤ S)
    (hF0 : ‖F0 - (1 + τ • A0)‖ ≤ facRem τ * τ ^ 2)
    (hF1 : ‖F1 - (1 + τ • A1)‖ ≤ facRem τ * τ ^ 2)
    (hF2 : ‖F2 - (1 + τ • A2)‖ ≤ facRem τ * τ ^ 2)
    (hF3 : ‖F3 - (1 + τ • A3)‖ ≤ facRem τ * τ ^ 2) :
    ‖F0 * F1 * F2 * F3 - (1 + τ • (A0 + A1 + A2 + A3))‖ ≤ prodRem τ * τ ^ 2 := by
  let r : ℝ := facRem τ * τ ^ 2
  let m : ℝ := 1 + 2 * τ * S + r
  have hS0 : 0 ≤ S := by unfold S; norm_num
  have hfac0 : 0 ≤ facRem τ := by unfold facRem; positivity
  have hr0 : 0 ≤ r := by unfold r; positivity
  have hm0 : 0 ≤ m := by unfold m; nlinarith [mul_nonneg hτ hS0, hr0]
  have hline : ∀ A : M, ‖A‖ ≤ S → ‖1 + τ • A‖ ≤ 1 + τ * S := by
    intro A hA
    calc ‖1 + τ • A‖ ≤ ‖(1 : M)‖ + ‖τ • A‖ := norm_add_le _ _
      _ ≤ 1 + τ * S := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ, norm_one]
          have hAS : τ * ‖A‖ ≤ τ * S := mul_le_mul_of_nonneg_left hA hτ
          simpa [add_comm] using add_le_add_left hAS 1
  have hline2 : ∀ A : M, ‖A‖ ≤ 2 * S → ‖1 + τ • A‖ ≤ 1 + 2 * τ * S := by
    intro A hA
    calc ‖1 + τ • A‖ ≤ ‖(1 : M)‖ + ‖τ • A‖ := norm_add_le _ _
      _ ≤ 1 + τ * (2 * S) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ, norm_one]
          have hAS : τ * ‖A‖ ≤ τ * (2 * S) := mul_le_mul_of_nonneg_left hA hτ
          simpa [add_comm] using add_le_add_left hAS 1
      _ = 1 + 2 * τ * S := by ring
  let B0 : M := 1 + τ • A0
  let B1 : M := 1 + τ • A1
  let B2 : M := 1 + τ • A2
  let B3 : M := 1 + τ • A3
  have hB0n : ‖B0‖ ≤ m := by
    have := hline A0 hA0
    unfold m; linarith [hr0, mul_nonneg hτ hS0]
  have hB1n : ‖B1‖ ≤ m := by
    have := hline A1 hA1
    unfold m; linarith [hr0, mul_nonneg hτ hS0]
  have hB2n : ‖B2‖ ≤ m := by
    have := hline A2 hA2
    unfold m; linarith [hr0, mul_nonneg hτ hS0]
  have hB3n : ‖B3‖ ≤ m := by
    have := hline A3 hA3
    unfold m; linarith [hr0, mul_nonneg hτ hS0]
  have hF0n : ‖F0‖ ≤ m := by
    calc ‖F0‖ = ‖(1 + τ • A0) + (F0 - (1 + τ • A0))‖ := by
          rw [show (1 + τ • A0) + (F0 - (1 + τ • A0)) = F0 by abel]
      _ ≤ ‖1 + τ • A0‖ + ‖F0 - (1 + τ • A0)‖ := norm_add_le _ _
      _ ≤ (1 + τ * S) + r := by
          have := hline A0 hA0
          linarith
      _ ≤ m := by unfold m; linarith [mul_nonneg hτ hS0, hr0]
  have hF1n : ‖F1‖ ≤ m := by
    calc ‖F1‖ = ‖(1 + τ • A1) + (F1 - (1 + τ • A1))‖ := by
          rw [show (1 + τ • A1) + (F1 - (1 + τ • A1)) = F1 by abel]
      _ ≤ ‖1 + τ • A1‖ + ‖F1 - (1 + τ • A1)‖ := norm_add_le _ _
      _ ≤ (1 + τ * S) + r := by
          have := hline A1 hA1
          linarith
      _ ≤ m := by unfold m; linarith [mul_nonneg hτ hS0, hr0]
  have hF2n : ‖F2‖ ≤ m := by
    calc ‖F2‖ = ‖(1 + τ • A2) + (F2 - (1 + τ • A2))‖ := by
          rw [show (1 + τ • A2) + (F2 - (1 + τ • A2)) = F2 by abel]
      _ ≤ ‖1 + τ • A2‖ + ‖F2 - (1 + τ • A2)‖ := norm_add_le _ _
      _ ≤ (1 + τ * S) + r := by
          have := hline A2 hA2
          linarith
      _ ≤ m := by unfold m; linarith [mul_nonneg hτ hS0, hr0]
  have hF3n : ‖F3‖ ≤ m := by
    calc ‖F3‖ = ‖(1 + τ • A3) + (F3 - (1 + τ • A3))‖ := by
          rw [show (1 + τ • A3) + (F3 - (1 + τ • A3)) = F3 by abel]
      _ ≤ ‖1 + τ • A3‖ + ‖F3 - (1 + τ • A3)‖ := norm_add_le _ _
      _ ≤ (1 + τ * S) + r := by
          have := hline A3 hA3
          linarith
      _ ≤ m := by unfold m; linarith [mul_nonneg hτ hS0, hr0]
  have hF0r : ‖F0 - B0‖ ≤ r := hF0
  have hF1r : ‖F1 - B1‖ ≤ r := hF1
  have hF2r : ‖F2 - B2‖ ≤ r := hF2
  have hF3r : ‖F3 - B3‖ ≤ r := hF3
  have htelescope : F0 * F1 * F2 * F3 - B0 * B1 * B2 * B3 =
      (F0 - B0) * F1 * F2 * F3 + B0 * (F1 - B1) * F2 * F3 +
        B0 * B1 * (F2 - B2) * F3 + B0 * B1 * B2 * (F3 - B3) := by
    noncomm_ring
  have hp1 : ‖(F0 - B0) * F1 * F2 * F3‖ ≤ r * m ^ 3 := by
    calc ‖(F0 - B0) * F1 * F2 * F3‖ ≤ r * m * m * m :=
          prod_bound4 hF0r hF1n hF2n hF3n hr0 hm0 hm0 hm0
      _ = r * m ^ 3 := by ring
  have hp2 : ‖B0 * (F1 - B1) * F2 * F3‖ ≤ r * m ^ 3 := by
    calc ‖B0 * (F1 - B1) * F2 * F3‖ ≤ m * r * m * m :=
          prod_bound4 hB0n hF1r hF2n hF3n hm0 hr0 hm0 hm0
      _ = r * m ^ 3 := by ring
  have hp3 : ‖B0 * B1 * (F2 - B2) * F3‖ ≤ r * m ^ 3 := by
    calc ‖B0 * B1 * (F2 - B2) * F3‖ ≤ m * m * r * m :=
          prod_bound4 hB0n hB1n hF2r hF3n hm0 hm0 hr0 hm0
      _ = r * m ^ 3 := by ring
  have hp4 : ‖B0 * B1 * B2 * (F3 - B3)‖ ≤ r * m ^ 3 := by
    calc ‖B0 * B1 * B2 * (F3 - B3)‖ ≤ m * m * m * r :=
          prod_bound4 hB0n hB1n hB2n hF3r hm0 hm0 hm0 hr0
      _ = r * m ^ 3 := by ring
  have htelescope_bound : ‖F0 * F1 * F2 * F3 - B0 * B1 * B2 * B3‖ ≤
      4 * r * m ^ 3 := by
    rw [htelescope]
    have h := norm_add4 ((F0 - B0) * F1 * F2 * F3)
      (B0 * (F1 - B1) * F2 * F3) (B0 * B1 * (F2 - B2) * F3)
      (B0 * B1 * B2 * (F3 - B3))
    linarith
  have hA01 : ‖A0 + A1‖ ≤ 2 * S := by linarith [norm_add_le A0 A1]
  have hA23 : ‖A2 + A3‖ ≤ 2 * S := by linarith [norm_add_le A2 A3]
  have hB01n : ‖1 + τ • (A0 + A1)‖ ≤ m := by
    have := hline2 (A0 + A1) hA01
    unfold m; linarith [mul_nonneg hτ hS0, hr0]
  have hB23n : ‖1 + τ • (A2 + A3)‖ ≤ m := by
    have := hline2 (A2 + A3) hA23
    unfold m; linarith [mul_nonneg hτ hS0, hr0]
  have hpair01 : B0 * B1 - (1 + τ • (A0 + A1)) = τ ^ 2 • (A0 * A1) := by
    let x : M := τ • A0
    let y : M := τ • A1
    have hx : B0 = 1 + x := rfl
    have hy : B1 = 1 + y := rfl
    rw [hx, hy, smul_add]
    change (1 + x) * (1 + y) - (1 + (x + y)) = τ ^ 2 • (A0 * A1)
    have hxy : (1 + x) * (1 + y) - (1 + (x + y)) = x * y := by noncomm_ring
    rw [hxy]
    change x * y = τ ^ 2 • (A0 * A1)
    rw [show x * y = (τ * τ) • (A0 * A1) by
      rw [show x = τ • A0 from rfl, show y = τ • A1 from rfl, smul_mul_smul]]
    rw [show τ * τ = τ ^ 2 by ring]
  have hpair23 : B2 * B3 - (1 + τ • (A2 + A3)) = τ ^ 2 • (A2 * A3) := by
    let x : M := τ • A2
    let y : M := τ • A3
    have hx : B2 = 1 + x := rfl
    have hy : B3 = 1 + y := rfl
    rw [hx, hy, smul_add]
    change (1 + x) * (1 + y) - (1 + (x + y)) = τ ^ 2 • (A2 * A3)
    have hxy : (1 + x) * (1 + y) - (1 + (x + y)) = x * y := by noncomm_ring
    rw [hxy]
    change x * y = τ ^ 2 • (A2 * A3)
    rw [show x * y = (τ * τ) • (A2 * A3) by
      rw [show x = τ • A2 from rfl, show y = τ • A3 from rfl, smul_mul_smul]]
    rw [show τ * τ = τ ^ 2 by ring]
  have hpairdiff : ‖B0 * B1 * B2 * B3 -
      (1 + τ • (A0 + A1)) * (1 + τ • (A2 + A3))‖ ≤ τ ^ 2 * (2 * S ^ 2 * m ^ 2) := by
    have e : B0 * B1 * B2 * B3 - (1 + τ • (A0 + A1)) * (1 + τ • (A2 + A3)) =
        (B0 * B1 - (1 + τ • (A0 + A1))) * B2 * B3 +
          (1 + τ • (A0 + A1)) * (B2 * B3 - (1 + τ • (A2 + A3))) := by
      noncomm_ring
    rw [e, hpair01, hpair23]
    have hA0A1 : ‖A0 * A1‖ ≤ S ^ 2 := by
      calc ‖A0 * A1‖ ≤ ‖A0‖ * ‖A1‖ := norm_mul_le _ _
        _ ≤ S * S := mul_le_mul hA0 hA1 (norm_nonneg _) hS0
        _ = S ^ 2 := by ring
    have hA2A3 : ‖A2 * A3‖ ≤ S ^ 2 := by
      calc ‖A2 * A3‖ ≤ ‖A2‖ * ‖A3‖ := norm_mul_le _ _
        _ ≤ S * S := mul_le_mul hA2 hA3 (norm_nonneg _) hS0
        _ = S ^ 2 := by ring
    have ht1 : ‖(τ ^ 2 • (A0 * A1)) * B2 * B3‖ ≤ τ ^ 2 * (S ^ 2 * m ^ 2) := by
      calc ‖(τ ^ 2 • (A0 * A1)) * B2 * B3‖ ≤
          ‖τ ^ 2 • (A0 * A1)‖ * ‖B2‖ * ‖B3‖ := by
            calc ‖(τ ^ 2 • (A0 * A1)) * B2 * B3‖ =
                ‖((τ ^ 2 • (A0 * A1)) * B2) * B3‖ := by rfl
              _ ≤ ‖(τ ^ 2 • (A0 * A1)) * B2‖ * ‖B3‖ := norm_mul_le _ _
              _ ≤ (‖τ ^ 2 • (A0 * A1)‖ * ‖B2‖) * ‖B3‖ :=
                  mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ τ ^ 2 * (S ^ 2 * m ^ 2) := by
            have hs : ‖τ ^ 2 • (A0 * A1)‖ ≤ τ ^ 2 * S ^ 2 := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hτ 2)]
              exact mul_le_mul_of_nonneg_left hA0A1 (pow_nonneg hτ 2)
            have h1 : ‖τ ^ 2 • (A0 * A1)‖ * ‖B2‖ ≤ (τ ^ 2 * S ^ 2) * m :=
              mul_le_mul hs hB2n (norm_nonneg _) (by positivity)
            have h2 : ‖τ ^ 2 • (A0 * A1)‖ * ‖B2‖ * ‖B3‖ ≤
                ((τ ^ 2 * S ^ 2) * m) * m :=
              mul_le_mul h1 hB3n (norm_nonneg _) (by positivity)
            nlinarith [h2]
    have hm1 : 1 ≤ m := by unfold m; nlinarith [mul_nonneg hτ hS0, hr0]
    have ht2 : ‖(1 + τ • (A0 + A1)) * (τ ^ 2 • (A2 * A3))‖ ≤ τ ^ 2 * (S ^ 2 * m ^ 2) := by
      calc ‖(1 + τ • (A0 + A1)) * (τ ^ 2 • (A2 * A3))‖ ≤
          ‖1 + τ • (A0 + A1)‖ * ‖τ ^ 2 • (A2 * A3)‖ := norm_mul_le _ _
        _ ≤ m * (τ ^ 2 * S ^ 2) := by
            have hs : ‖τ ^ 2 • (A2 * A3)‖ ≤ τ ^ 2 * S ^ 2 := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hτ 2)]
              exact mul_le_mul_of_nonneg_left hA2A3 (pow_nonneg hτ 2)
            exact mul_le_mul hB01n hs (norm_nonneg _) (by positivity)
        _ ≤ τ ^ 2 * (S ^ 2 * m ^ 2) := by
            have hs2 : 0 ≤ S ^ 2 := by positivity
            have hmle : m ≤ m ^ 2 := by nlinarith [hm1, hm0]
            have hle : m * (τ ^ 2 * S ^ 2) ≤ m ^ 2 * (τ ^ 2 * S ^ 2) :=
              mul_le_mul_of_nonneg_right hmle (by positivity)
            nlinarith [hle]
    have hsum := norm_add_le ((τ ^ 2 • (A0 * A1)) * B2 * B3)
      ((1 + τ • (A0 + A1)) * (τ ^ 2 • (A2 * A3)))
    linarith [ht1, ht2, hsum]
  have hcross : ‖(1 + τ • (A0 + A1)) * (1 + τ • (A2 + A3)) -
      (1 + τ • (A0 + A1 + A2 + A3))‖ ≤ τ ^ 2 * (4 * S ^ 2) := by
    have e : (1 + τ • (A0 + A1)) * (1 + τ • (A2 + A3)) -
        (1 + τ • (A0 + A1 + A2 + A3)) =
        (τ • (A0 + A1)) * (τ • (A2 + A3)) := by
      let x : M := τ • (A0 + A1)
      let y : M := τ • (A2 + A3)
      have hsum : τ • (A0 + A1 + A2 + A3) = x + y := by
        simp [x, y, smul_add, add_assoc]
      rw [hsum]
      change (1 + x) * (1 + y) - (1 + (x + y)) = x * y
      noncomm_ring
    rw [e]
    calc ‖(τ • (A0 + A1)) * (τ • (A2 + A3))‖ ≤
        ‖τ • (A0 + A1)‖ * ‖τ • (A2 + A3)‖ := norm_mul_le _ _
      _ ≤ (τ * (2 * S)) * (τ * (2 * S)) := by
          have h1 : ‖τ • (A0 + A1)‖ ≤ τ * (2 * S) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]
            exact mul_le_mul_of_nonneg_left hA01 hτ
          have h2 : ‖τ • (A2 + A3)‖ ≤ τ * (2 * S) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]
            exact mul_le_mul_of_nonneg_left hA23 hτ
          exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = τ ^ 2 * (4 * S ^ 2) := by ring
  have hbase_bound : ‖B0 * B1 * B2 * B3 -
      (1 + τ • (A0 + A1 + A2 + A3))‖ ≤
      τ ^ 2 * (4 * S ^ 2 + 2 * S ^ 2 * m ^ 2) := by
    calc ‖B0 * B1 * B2 * B3 - (1 + τ • (A0 + A1 + A2 + A3))‖ =
        ‖(B0 * B1 * B2 * B3 - (1 + τ • (A0 + A1)) * (1 + τ • (A2 + A3))) +
          ((1 + τ • (A0 + A1)) * (1 + τ • (A2 + A3)) -
            (1 + τ • (A0 + A1 + A2 + A3)))‖ := by
          rw [show (B0 * B1 * B2 * B3 - (1 + τ • (A0 + A1)) * (1 + τ • (A2 + A3))) +
            ((1 + τ • (A0 + A1)) * (1 + τ • (A2 + A3)) -
              (1 + τ • (A0 + A1 + A2 + A3))) =
            B0 * B1 * B2 * B3 - (1 + τ • (A0 + A1 + A2 + A3)) by abel]
      _ ≤ ‖B0 * B1 * B2 * B3 - (1 + τ • (A0 + A1)) * (1 + τ • (A2 + A3))‖ +
          ‖(1 + τ • (A0 + A1)) * (1 + τ • (A2 + A3)) -
            (1 + τ • (A0 + A1 + A2 + A3))‖ := norm_add_le _ _
      _ ≤ τ ^ 2 * (2 * S ^ 2 * m ^ 2) + τ ^ 2 * (4 * S ^ 2) := by
          linarith [hpairdiff, hcross]
      _ = τ ^ 2 * (4 * S ^ 2 + 2 * S ^ 2 * m ^ 2) := by ring
  have htotal : ‖F0 * F1 * F2 * F3 - (1 + τ • (A0 + A1 + A2 + A3))‖ ≤
      4 * r * m ^ 3 + τ ^ 2 * (4 * S ^ 2 + 2 * S ^ 2 * m ^ 2) := by
    calc ‖F0 * F1 * F2 * F3 - (1 + τ • (A0 + A1 + A2 + A3))‖ =
        ‖(F0 * F1 * F2 * F3 - B0 * B1 * B2 * B3) +
          (B0 * B1 * B2 * B3 - (1 + τ • (A0 + A1 + A2 + A3)))‖ := by
          rw [show (F0 * F1 * F2 * F3 - B0 * B1 * B2 * B3) +
            (B0 * B1 * B2 * B3 - (1 + τ • (A0 + A1 + A2 + A3))) =
            F0 * F1 * F2 * F3 - (1 + τ • (A0 + A1 + A2 + A3)) by abel]
      _ ≤ ‖F0 * F1 * F2 * F3 - B0 * B1 * B2 * B3‖ +
          ‖B0 * B1 * B2 * B3 - (1 + τ • (A0 + A1 + A2 + A3))‖ := norm_add_le _ _
      _ ≤ 4 * r * m ^ 3 + τ ^ 2 * (4 * S ^ 2 + 2 * S ^ 2 * m ^ 2) := by
          linarith [htelescope_bound, hbase_bound]
  rw [prodRem]
  have hgoal : (4 * facRem τ * (1 + 2 * τ * S + facRem τ * τ ^ 2) ^ 3 +
      4 * S ^ 2 + 2 * S ^ 2 * (1 + 2 * τ * S + facRem τ * τ ^ 2) ^ 2 +
        facRem τ) * τ ^ 2 =
      4 * r * m ^ 3 + τ ^ 2 * (4 * S ^ 2 + 2 * S ^ 2 * m ^ 2) +
        facRem τ * τ ^ 2 := by
    unfold r m
    ring
  rw [hgoal]
  have hnon : 0 ≤ facRem τ * τ ^ 2 := by positivity
  nlinarith [htotal]


def onsiteGen : M := (-Complex.I) • WilsonSplit.onsiteHamiltonian

def directionGen (j : Fin 3) (q : ℝ) : M :=
  Complex.I • WilsonSplit.directionSymbol j q

def exactGen (k : Fin 3 → ℝ) : M :=
  (-Complex.I) • hamiltonian k (DomainWallSpectrum.wilson k)

lemma onsiteGen_norm : ‖onsiteGen‖ ≤ S := by
  rw [onsiteGen, norm_smul, norm_neg, Complex.norm_I, one_mul]
  linarith [onsite_norm_le, show (4 : ℝ) ≤ S by unfold S; norm_num]

lemma directionGen_norm (j : Fin 3) (q : ℝ) : ‖directionGen j q‖ ≤ S := by
  rw [directionGen, norm_smul, Complex.norm_I, one_mul]
  linarith [direction_norm_le j q, show (2 : ℝ) ≤ S by unfold S; norm_num]

lemma exactGen_norm (k : Fin 3 → ℝ) : ‖exactGen k‖ ≤ S := by
  rw [exactGen, norm_smul, norm_neg, Complex.norm_I, one_mul]
  linarith [hamiltonian_norm_le k, show (10 : ℝ) ≤ S by unfold S; norm_num]

set_option maxHeartbeats 2000000 in
lemma onsiteCoin_factor {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖WilsonSplit.onsiteCoin τ - (1 + τ • onsiteGen)‖ ≤ facRem τ * τ ^ 2 := by
  rw [WilsonSplit.onsiteCoin_eq]
  rw [show τ • ((-Complex.I) • WilsonSplit.onsiteHamiltonian) = τ • onsiteGen by rfl]
  simpa [facRem, sub_eq_add_neg, neg_add, neg_smul, add_assoc, add_comm, add_left_comm] using
    exp_factor_bound (A := onsiteGen) onsiteGen_norm hτ

lemma direction_factor (j : Fin 3) (q : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖LocalUnitary.rotation (WilsonSplit.directionSymbol j q) τ -
        (1 + τ • directionGen j q)‖ ≤ facRem τ * τ ^ 2 := by
  have h := rotation_factor_bound (WilsonSplit.directionSymbol j q) (direction_norm_le j q) hτ
  simpa only [directionGen, facRem, sub_eq_add_neg, neg_add, neg_smul, add_assoc] using h

set_option maxHeartbeats 2000000 in
lemma mode_factor (k : Fin 3 → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖ModeRecord.modeUpdate (hamiltonian k (DomainWallSpectrum.wilson k)) τ -
        (1 + τ • exactGen k)‖ ≤ facRem τ * τ ^ 2 := by
  have he : ModeRecord.modeUpdate (hamiltonian k (DomainWallSpectrum.wilson k)) τ =
      exp (τ • exactGen k) := by
    unfold ModeRecord.modeUpdate exactGen
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    congr 1
    have hc : (-Complex.I) * (τ : ℂ) = (τ : ℂ) * (-Complex.I) := mul_comm _ _
    exact congrArg (fun c : ℂ => c • hamiltonian k (DomainWallSpectrum.wilson k)) hc
  rw [he]
  simpa [facRem, sub_eq_add_neg, neg_add, neg_smul, add_assoc, add_comm, add_left_comm] using
    exp_factor_bound (A := exactGen k) (exactGen_norm k) hτ

lemma generator_sum (k : Fin 3 → ℝ) :
    onsiteGen + directionGen 0 (k 0) + directionGen 1 (k 1) + directionGen 2 (k 2) =
      exactGen k := by
  unfold onsiteGen directionGen exactGen
  rw [← WilsonSplit.generator_identity k]
  simp only [Fin.sum_univ_three]
  module

set_option maxHeartbeats 2000000 in
/-- **Second-order remainder of the ordered tick.** For every momentum and every `τ ≥ 0`,
the ordered product differs from the record's exponential update by at most `C(τ) τ²`, with the
explicit `C(τ) = prodRem τ + facRem τ` (see `facRem`, `prodRem`). -/
theorem tick_second_order (k : Fin 3 → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖WilsonSplit.momentumUpdate k τ -
        ModeRecord.modeUpdate (hamiltonian k (DomainWallSpectrum.wilson k)) τ‖ ≤
      (prodRem τ + facRem τ) * τ ^ 2 := by
  have hprod := product_bound (F0 := WilsonSplit.onsiteCoin τ)
    (F1 := LocalUnitary.rotation (WilsonSplit.directionSymbol 0 (k 0)) τ)
    (F2 := LocalUnitary.rotation (WilsonSplit.directionSymbol 1 (k 1)) τ)
    (F3 := LocalUnitary.rotation (WilsonSplit.directionSymbol 2 (k 2)) τ)
    (A0 := onsiteGen) (A1 := directionGen 0 (k 0))
    (A2 := directionGen 1 (k 1)) (A3 := directionGen 2 (k 2))
    hτ onsiteGen_norm (directionGen_norm 0 (k 0)) (directionGen_norm 1 (k 1))
    (directionGen_norm 2 (k 2)) (onsiteCoin_factor hτ) (direction_factor 0 (k 0) hτ)
    (direction_factor 1 (k 1) hτ) (direction_factor 2 (k 2) hτ)
  rw [generator_sum k] at hprod
  have hG := mode_factor k hτ
  have hdiff : WilsonSplit.momentumUpdate k τ -
        ModeRecord.modeUpdate (hamiltonian k (DomainWallSpectrum.wilson k)) τ =
      (WilsonSplit.momentumUpdate k τ - (1 + τ • exactGen k)) -
        (ModeRecord.modeUpdate (hamiltonian k (DomainWallSpectrum.wilson k)) τ -
          (1 + τ • exactGen k)) := by abel
  rw [hdiff]
  calc
    ‖(WilsonSplit.momentumUpdate k τ - (1 + τ • exactGen k)) -
        (ModeRecord.modeUpdate (hamiltonian k (DomainWallSpectrum.wilson k)) τ -
          (1 + τ • exactGen k))‖
        ≤ ‖WilsonSplit.momentumUpdate k τ - (1 + τ • exactGen k)‖ +
          ‖ModeRecord.modeUpdate (hamiltonian k (DomainWallSpectrum.wilson k)) τ -
            (1 + τ • exactGen k)‖ := norm_sub_le _ _
    _ ≤ prodRem τ * τ ^ 2 + facRem τ * τ ^ 2 := by
        have hmom : WilsonSplit.momentumUpdate k τ =
            WilsonSplit.onsiteCoin τ *
              LocalUnitary.rotation (WilsonSplit.directionSymbol 0 (k 0)) τ *
              LocalUnitary.rotation (WilsonSplit.directionSymbol 1 (k 1)) τ *
              LocalUnitary.rotation (WilsonSplit.directionSymbol 2 (k 2)) τ := rfl
        rw [hmom]
        exact add_le_add hprod hG
    _ = (prodRem τ + facRem τ) * τ ^ 2 := by ring

/-- The second-order bound at the physical tick `ClockScale.recordTick = 1/43`. -/
theorem tick_remainder_at_record_tick (k : Fin 3 → ℝ) :
    ‖WilsonSplit.momentumUpdate k PMSubstrate.ClockScale.recordTick.electronUnits -
        ModeRecord.modeUpdate (hamiltonian k (DomainWallSpectrum.wilson k))
          PMSubstrate.ClockScale.recordTick.electronUnits‖ ≤
      (prodRem (1 / 43 : ℝ) + facRem (1 / 43 : ℝ)) * (1 / 43 : ℝ) ^ 2 := by
  have h := tick_second_order k PMSubstrate.ClockScale.recordTick.positive.le
  rw [show PMSubstrate.ClockScale.recordTick.electronUnits = (1 / 43 : ℝ) by rfl] at h
  exact h


/-! ### The remainder at the physical tick, with per-factor constants

The bound above uses one generator bound `S = 10` for every factor and is vacuous at `1/43`. Here
each factor keeps its own norm (`‖H_0‖ <= 4`, `‖D_j‖ <= 2`, `‖H(k)‖ <= 10`) and the product is
combined one factor at a time (`mul_step`). At `tau = 1/43` the remainder is below `1/10`
(`tick_remainder_physical`); numerically it is about `0.007`. -/

/-- Exponential remainder with an explicit radius. -/
lemma exp_rem (z : M) {r : ℝ} (hz : ‖z‖ ≤ r) :
    ‖exp z - (1 + z)‖ ≤ r ^ 3 * Real.exp r + r ^ 2 / 2 := by
  have hr : 0 ≤ r := (norm_nonneg z).trans hz
  have h := VaryingFields.exp_second (R := M) z
  have e : exp z - (1 + z) = (exp z - (1 + z + (1 / 2 : ℝ) • z ^ 2)) + (1 / 2 : ℝ) • z ^ 2 := by
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖exp z - (1 + z + (1 / 2 : ℝ) • z ^ 2)‖ ≤ r ^ 3 * Real.exp r :=
    h.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz 3) (Real.exp_le_exp.2 hz)
      (Real.exp_pos _).le (pow_nonneg hr 3))
  have h2 : ‖(1 / 2 : ℝ) • z ^ 2‖ ≤ r ^ 2 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hp : ‖z ^ 2‖ ≤ ‖z‖ ^ 2 := norm_pow_le' z (by norm_num)
    have hq : ‖z‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
    linarith
  linarith

/-- Rotation remainder with its own norm bound. -/
lemma rot_rem (B : M) (hB : ‖B‖ ≤ 2) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖LocalUnitary.rotation B τ - (1 + τ • (Complex.I • B))‖ ≤ τ ^ 2 / 2 + τ ^ 3 / 3 := by
  have hcos1 : ‖(Real.cos τ - 1 : ℂ) • (1 : M)‖ ≤ τ ^ 2 / 2 := by
    have hcos : 1 - τ ^ 2 / 2 ≤ Real.cos τ := Real.one_sub_sq_div_two_le_cos
    have hle : Real.cos τ ≤ 1 := Real.cos_le_one τ
    have habs : |Real.cos τ - 1| = 1 - Real.cos τ := by
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [norm_smul]
    have hcast : (Real.cos τ : ℂ) - 1 = ((Real.cos τ - 1 : ℝ) : ℂ) := by norm_num
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, habs, norm_one]
    linarith
  have hsin : ‖(Complex.I * (Real.sin τ - τ : ℂ)) • B‖ ≤ τ ^ 3 / 6 * 2 := by
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul]
    have hcast : (Real.sin τ : ℂ) - τ = ((Real.sin τ - τ : ℝ) : ℂ) := by norm_num
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    have hs : |Real.sin τ - τ| ≤ |τ| ^ 3 / 6 := by
      have := Real.abs_sub_sin_le τ
      simpa [abs_sub_comm] using this
    rw [abs_of_nonneg hτ] at hs
    exact mul_le_mul hs hB (norm_nonneg _) (div_nonneg (pow_nonneg hτ 3) (by norm_num))
  have heq : LocalUnitary.rotation B τ - (1 + τ • (Complex.I • B)) =
      (Real.cos τ - 1 : ℂ) • (1 : M) + (Complex.I * (Real.sin τ - τ : ℂ)) • B := by
    simp only [LocalUnitary.rotation]
    module
  rw [heq]
  linarith [norm_add_le ((Real.cos τ - 1 : ℂ) • (1 : M)) ((Complex.I * (Real.sin τ - τ : ℂ)) • B)]

/-- **One factor at a time.** If `A = 1 + a + R_A` and `B = 1 + b + R_B`, then
`AB = 1 + (a + b) + R` with `‖R‖ <= ‖a‖‖b‖ + ‖R_A‖ ‖B‖ + ‖1 + a‖ ‖R_B‖`. -/
lemma mul_step {A B a b : M} {ρa ρb α β : ℝ} (hA : ‖A - (1 + a)‖ ≤ ρa) (hB : ‖B - (1 + b)‖ ≤ ρb)
    (ha : ‖a‖ ≤ α) (hb : ‖b‖ ≤ β) :
    ‖A * B - (1 + (a + b))‖ ≤ α * β + ρa * (1 + β + ρb) + (1 + α) * ρb := by
  have e : A * B - (1 + (a + b)) = a * b + (A - (1 + a)) * B + (1 + a) * (B - (1 + b)) := by
    noncomm_ring
  have hα : 0 ≤ α := (norm_nonneg _).trans ha
  have hρa : 0 ≤ ρa := (norm_nonneg _).trans hA
  have hBn : ‖B‖ ≤ 1 + β + ρb := by
    have : B = (1 + b) + (B - (1 + b)) := by abel
    rw [this]
    have h1b : ‖1 + b‖ ≤ 1 + β := (norm_add_le (1 : M) b).trans (by rw [norm_one]; linarith)
    linarith [norm_add_le (1 + b) (B - (1 + b))]
  have h1a : ‖1 + a‖ ≤ 1 + α := (norm_add_le (1 : M) a).trans (by rw [norm_one]; linarith)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_
  · exact (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) hα)
  · exact (norm_mul_le _ _).trans (mul_le_mul hA hBn (norm_nonneg _) hρa)
  · exact (norm_mul_le _ _).trans (mul_le_mul h1a hB (norm_nonneg _) (by linarith))

private lemma exp_43 {x : ℝ} (hx : x ≤ 1) : Real.exp x ≤ 2.7182818286 :=
  (Real.exp_le_exp.2 hx).trans Real.exp_one_lt_d9.le

set_option maxHeartbeats 2000000 in
/-- **The ordered tick is the record's update at the physical tick**, within `1/10` for every
momentum. -/
theorem tick_remainder_physical (k : Fin 3 → ℝ) :
    ‖WilsonSplit.momentumUpdate k (1 / 43) -
        ModeRecord.modeUpdate (hamiltonian k (DomainWallSpectrum.wilson k)) (1 / 43)‖ ≤ 1 / 10 := by
  set τ : ℝ := 1 / 43 with hτdef
  have hτ : 0 ≤ τ := by norm_num [hτdef]
  -- generator norms
  have hg0 : ‖τ • onsiteGen‖ ≤ 4 / 43 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ, onsiteGen, norm_smul, norm_neg,
      Complex.norm_I, one_mul, hτdef]
    linarith [onsite_norm_le]
  have hgj : ∀ j, ‖τ • directionGen j (k j)‖ ≤ 2 / 43 := by
    intro j
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ, directionGen, norm_smul, Complex.norm_I,
      one_mul, hτdef]
    linarith [direction_norm_le j (k j)]
  have hgm : ‖τ • exactGen k‖ ≤ 10 / 43 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ, exactGen, norm_smul, norm_neg,
      Complex.norm_I, one_mul, hτdef]
    linarith [hamiltonian_norm_le k]
  -- factor remainders
  have h0 : ‖WilsonSplit.onsiteCoin τ - (1 + τ • onsiteGen)‖ ≤ 7 / 1000 := by
    rw [WilsonSplit.onsiteCoin_eq,
      show τ • ((-Complex.I) • WilsonSplit.onsiteHamiltonian) = τ • onsiteGen by rfl]
    refine (exp_rem _ hg0).trans ?_
    have he := exp_43 (x := 4 / 43) (by norm_num)
    nlinarith
  have hj : ∀ j, ‖LocalUnitary.rotation (WilsonSplit.directionSymbol j (k j)) τ -
      (1 + τ • directionGen j (k j))‖ ≤ 3 / 10000 := by
    intro j
    refine (rot_rem _ (direction_norm_le j (k j)) hτ).trans ?_
    rw [hτdef]; norm_num
  have hm : ‖ModeRecord.modeUpdate (hamiltonian k (DomainWallSpectrum.wilson k)) τ -
      (1 + τ • exactGen k)‖ ≤ 62 / 1000 := by
    have he : ModeRecord.modeUpdate (hamiltonian k (DomainWallSpectrum.wilson k)) τ =
        exp (τ • exactGen k) := by
      unfold ModeRecord.modeUpdate exactGen
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
      congr 1
      have hc : (-Complex.I) * (τ : ℂ) = (τ : ℂ) * (-Complex.I) := mul_comm _ _
      exact congrArg (fun c : ℂ => c • hamiltonian k (DomainWallSpectrum.wilson k)) hc
    rw [he]
    refine (exp_rem _ hgm).trans ?_
    have he := exp_43 (x := 10 / 43) (by norm_num)
    nlinarith
  -- combine the four factors
  have s1 := mul_step h0 (hj 0) hg0 (hgj 0)
  have hn1 : ‖τ • onsiteGen + τ • directionGen 0 (k 0)‖ ≤ 6 / 43 :=
    (norm_add_le _ _).trans (by linarith [hgj 0])
  have s2 := mul_step s1 (hj 1) hn1 (hgj 1)
  have hn2 : ‖τ • onsiteGen + τ • directionGen 0 (k 0) + τ • directionGen 1 (k 1)‖ ≤ 8 / 43 :=
    (norm_add_le _ _).trans (by linarith [hgj 1])
  have s3 := mul_step s2 (hj 2) hn2 (hgj 2)
  have hsum : τ • onsiteGen + τ • directionGen 0 (k 0) + τ • directionGen 1 (k 1) +
      τ • directionGen 2 (k 2) = τ • exactGen k := by
    rw [← generator_sum k]; simp only [smul_add]
  rw [hsum] at s3
  have hmom : WilsonSplit.momentumUpdate k τ =
      WilsonSplit.onsiteCoin τ * LocalUnitary.rotation (WilsonSplit.directionSymbol 0 (k 0)) τ *
        LocalUnitary.rotation (WilsonSplit.directionSymbol 1 (k 1)) τ *
        LocalUnitary.rotation (WilsonSplit.directionSymbol 2 (k 2)) τ := rfl
  have hdiff : WilsonSplit.momentumUpdate k τ -
        ModeRecord.modeUpdate (hamiltonian k (DomainWallSpectrum.wilson k)) τ =
      (WilsonSplit.momentumUpdate k τ - (1 + τ • exactGen k)) -
        (ModeRecord.modeUpdate (hamiltonian k (DomainWallSpectrum.wilson k)) τ -
          (1 + τ • exactGen k)) := by abel
  rw [hdiff]
  refine (norm_sub_le _ _).trans ?_
  rw [hmom]
  linarith [s3, hm]


end PMAction.Execution.TickSplit
