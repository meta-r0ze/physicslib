import ParticleTransfer.CKM

/-!
# The two CP phases, certified

`CKM` bounds `cos δ` and `sin δ` for the removal-corner phase `δ = arccos r`,
`r = s₁₃/(s₁₂|V_cb|)` (`CKM.cornerRatio`, `EventTransfer.removal_corner`), but not the angle
itself. This module certifies the angle. The fixed benchmark comparisons live in
`ParticleTransfer.ExperimentalPulls`.

* `arctan_lower`, `arctan_upper`: for `x ≥ 0`, the alternating series brackets `arctan x`
  (`x − x³/3 + x⁵/5 − x⁷/7 ≤ arctan x ≤ … + x⁹/9`), proved from the derivatives
  `x⁸/(1+x²) ≥ 0` and `x¹⁰/(1+x²) ≥ 0`.
* `δ_eq`: `δ = π/2 − arctan(r/√(1 − r²))` (arccos as `π/2 − arcsin`).
* `slope_bounds`: `r/√(1 − r²) ∈ (0.4224626, 0.4224649)`.
* `δ_bounds`: `δ ∈ (1.17106, 1.17112)` rad.
* `δ_degrees`: `67.097° < δ < 67.101°`.
-/

noncomputable section
namespace ParticleTransfer.CPPhases
open Real

theorem arctan_lower (x : ℝ) (hx : 0 ≤ x) : x - x^3/3 + x^5/5 - x^7/7 ≤ arctan x := by
  let φ : ℝ → ℝ := fun y => arctan y - (y - y^3/3 + y^5/5 - y^7/7)
  have hd : ∀ y, HasDerivAt φ (y^8 / (1 + y^2)) y := by
    intro y
    have h1 := hasDerivAt_arctan y
    have h2 : HasDerivAt (fun y : ℝ => y - y^3/3 + y^5/5 - y^7/7) (1 - y^2 + y^4 - y^6) y := by
      have := ((((hasDerivAt_id' y).sub ((hasDerivAt_pow 3 y).div_const 3)).add
        ((hasDerivAt_pow 5 y).div_const 5)).sub ((hasDerivAt_pow 7 y).div_const 7))
      convert this using 1; norm_num
    convert h1.sub h2 using 1
    have : (1 + y^2) ≠ 0 := by positivity
    field_simp; ring
  have hmono : Monotone φ := monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt)
    (fun y => by rw [(hd y).deriv]; positivity)
  have := hmono hx
  simp only [φ, arctan_zero] at this
  linarith

theorem arctan_upper (x : ℝ) (hx : 0 ≤ x) :
    arctan x ≤ x - x^3/3 + x^5/5 - x^7/7 + x^9/9 := by
  let φ : ℝ → ℝ := fun y => (y - y^3/3 + y^5/5 - y^7/7 + y^9/9) - arctan y
  have hd : ∀ y, HasDerivAt φ (y^10 / (1 + y^2)) y := by
    intro y
    have h1 := hasDerivAt_arctan y
    have h2 : HasDerivAt (fun y : ℝ => y - y^3/3 + y^5/5 - y^7/7 + y^9/9)
        (1 - y^2 + y^4 - y^6 + y^8) y := by
      have := (((((hasDerivAt_id' y).sub ((hasDerivAt_pow 3 y).div_const 3)).add
        ((hasDerivAt_pow 5 y).div_const 5)).sub ((hasDerivAt_pow 7 y).div_const 7)).add
        ((hasDerivAt_pow 9 y).div_const 9))
      convert this using 1; norm_num
    convert h2.sub h1 using 1
    have : (1 + y^2) ≠ 0 := by positivity
    field_simp; ring
  have hmono : Monotone φ := monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt)
    (fun y => by rw [(hd y).deriv]; positivity)
  have := hmono hx
  simp only [φ, arctan_zero] at this
  linarith

theorem δ_eq : CKM.δ = π / 2 - arctan (CKM.cornerRatio / √(1 - CKM.cornerRatio ^ 2)) := by
  have h := CKM.cornerRatio_bounds
  have hm : CKM.cornerRatio ∈ Set.Ioo (-(1 : ℝ)) 1 :=
    Set.mem_Ioo.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  unfold CKM.δ
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arcsin_eq_arctan hm]

/-- The tangent slope `r/√(1 − r²) = cos δ / sin δ`, bracketed. -/
theorem slope_bounds : (0.4224626 : ℝ) < CKM.cornerRatio / √(1 - CKM.cornerRatio ^ 2) ∧
    CKM.cornerRatio / √(1 - CKM.cornerRatio ^ 2) < 0.4224649 := by
  have h := CKM.cornerRatio_bounds
  have hs := CKM.sinδ_bounds
  rw [CKM.sinδ_eq] at hs
  have hp : 0 < √(1 - CKM.cornerRatio ^ 2) := by linarith [hs.1]
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith [hs.2, h.1]
  · rw [div_lt_iff₀ hp]; nlinarith [hs.1, h.2]

/-- `arctan` of the slope, bracketed by the alternating series. -/
theorem arctan_slope_bounds :
    (0.399677 : ℝ) < arctan (CKM.cornerRatio / √(1 - CKM.cornerRatio ^ 2)) ∧
      arctan (CKM.cornerRatio / √(1 - CKM.cornerRatio ^ 2)) < 0.399728 := by
  have hu := slope_bounds
  have l := arctan_lower 0.4224626 (by norm_num)
  have u := arctan_upper 0.4224649 (by norm_num)
  have m1 := arctan_strictMono hu.1
  have m2 := arctan_strictMono hu.2
  have c1 : (0.399677 : ℝ) <
      0.4224626 - 0.4224626^3/3 + 0.4224626^5/5 - 0.4224626^7/7 := by norm_num
  have c2 : (0.4224649 : ℝ) - 0.4224649^3/3 + 0.4224649^5/5 - 0.4224649^7/7 +
      0.4224649^9/9 < 0.399728 := by norm_num
  constructor <;> linarith

theorem δ_bounds : (1.17106 : ℝ) < CKM.δ ∧ CKM.δ < 1.17112 := by
  rw [δ_eq]
  have h := arctan_slope_bounds
  have p1 := pi_gt_d6; have p2 := pi_lt_d6
  constructor <;> linarith [h.1, h.2]

/-- The phase in degrees. -/
def δdeg : ℝ := CKM.δ * 180 / π

theorem δ_degrees : (67.097 : ℝ) < δdeg ∧ δdeg < 67.101 := by
  unfold δdeg
  rw [δ_eq]
  have h := arctan_slope_bounds
  have p1 := pi_gt_d6; have p2 := pi_lt_d6
  have hp : 0 < π := pi_pos
  have e : ∀ a : ℝ, (π / 2 - a) * 180 / π = 90 - a * 180 / π := by
    intro a; field_simp; ring
  rw [e]
  constructor
  · have : arctan (CKM.cornerRatio / √(1 - CKM.cornerRatio ^ 2)) * 180 / π < 22.903 := by
      rw [div_lt_iff₀ hp]; nlinarith [h.2]
    linarith
  · have : 22.899 < arctan (CKM.cornerRatio / √(1 - CKM.cornerRatio ^ 2)) * 180 / π := by
      rw [lt_div_iff₀ hp]; nlinarith [h.1]
    linarith

end ParticleTransfer.CPPhases
