import PMAction.LoopMeasure

/-!
# A lepton runs only above its mass (bridge task B8, decoupling)

The massless loop's shell gives the log (`LoopMeasure.log_shell`: `∫ 2π²/r = 2π² ln(M/μ)`). A
lepton of mass `m` has the radial kernel `2π² r³/(r² + m²)²` instead.

* `massive_shell`: its shell integral in closed form,
  `π² [ln(r² + m²) + m²/(r² + m²)]` between the two scales.
* `light_runs`: above its mass (`m ≤ μ₁ ≤ μ₂`) the lepton runs: the shell is
  `π² ln(μ₂²/μ₁²)` up to `2π² m²/μ₁²`. The electron between the muon and tau scales runs with a
  relative error of order `(m_e/m_μ)²`.
* `heavy_frozen`: below its mass (`μ₂ ≤ m`) it does not: the shell is at most `π² μ₂⁴/(2 m⁴)`.

So the running between two scales is additive over the leptons lighter than the lower scale, each
with the log, and the leptons heavier than the upper scale drop out. A lepton whose mass lies
between the two scales contributes a definite threshold piece, `massive_shell` from its mass up.
-/

noncomputable section
namespace PMAction.Decoupling
open Real MeasureTheory

/-- **The massive shell in closed form.** -/
theorem massive_shell {m : ℝ} (hm : 0 < m) (μ₁ μ₂ : ℝ) :
    ∫ r in μ₁..μ₂, 2 * π ^ 2 * r ^ 3 / (r ^ 2 + m ^ 2) ^ 2 =
      π ^ 2 * (Real.log (μ₂ ^ 2 + m ^ 2) + m ^ 2 * (μ₂ ^ 2 + m ^ 2)⁻¹) -
        π ^ 2 * (Real.log (μ₁ ^ 2 + m ^ 2) + m ^ 2 * (μ₁ ^ 2 + m ^ 2)⁻¹) := by
  have hpos : ∀ y : ℝ, 0 < y ^ 2 + m ^ 2 := fun y => by positivity
  have hd : ∀ x ∈ Set.uIcc μ₁ μ₂,
      HasDerivAt (fun y : ℝ => π ^ 2 * (Real.log (y ^ 2 + m ^ 2) + m ^ 2 * (y ^ 2 + m ^ 2)⁻¹))
        (2 * π ^ 2 * x ^ 3 / (x ^ 2 + m ^ 2) ^ 2) x := by
    intro x _
    have hu := (hasDerivAt_pow 2 x).add_const (m ^ 2)
    have hl := hu.log (hpos x).ne'
    have hi := hu.inv (hpos x).ne'
    have h := (hl.add (hi.const_mul (m ^ 2))).const_mul (π ^ 2)
    convert h using 1
    have := (hpos x).ne'
    field_simp
    ring
  have hc : Continuous fun r : ℝ => 2 * π ^ 2 * r ^ 3 / (r ^ 2 + m ^ 2) ^ 2 :=
    (continuous_const.mul (continuous_pow 3)).div (by fun_prop)
      (fun y => (pow_pos (hpos y) 2).ne')
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)

/-- `0 ≤ ln(B + M) − ln B ≤ M/B`. -/
lemma log_step {B M : ℝ} (hB : 0 < B) (hM : 0 ≤ M) :
    0 ≤ Real.log (B + M) - Real.log B ∧ Real.log (B + M) - Real.log B ≤ M / B := by
  have hBM : 0 < B + M := by linarith
  rw [← Real.log_div hBM.ne' hB.ne']
  have h1 : 1 ≤ (B + M) / B := by rw [le_div_iff₀ hB]; linarith
  refine ⟨Real.log_nonneg h1, (Real.log_le_sub_one_of_pos (by positivity)).trans ?_⟩
  rw [add_div, div_self hB.ne']
  linarith

/-- **Above its mass a lepton runs**: the massive shell is the log up to `2π² m²/μ₁²`. -/
theorem light_runs {m μ₁ μ₂ : ℝ} (hm : 0 < m) (h1 : m ≤ μ₁) (h12 : μ₁ ≤ μ₂) :
    |(∫ r in μ₁..μ₂, 2 * π ^ 2 * r ^ 3 / (r ^ 2 + m ^ 2) ^ 2) -
        π ^ 2 * Real.log (μ₂ ^ 2 / μ₁ ^ 2)| ≤ 2 * π ^ 2 * m ^ 2 / μ₁ ^ 2 := by
  rw [massive_shell hm]
  have hμ₁ : 0 < μ₁ := hm.trans_le h1
  set A := μ₁ ^ 2 with hA
  set B := μ₂ ^ 2 with hB
  set M := m ^ 2 with hMdef
  have hA0 : 0 < A := by positivity
  have hAB : A ≤ B := by rw [hA, hB]; nlinarith
  have hB0 : 0 < B := hA0.trans_le hAB
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨hP0, hP1⟩ := log_step hB0 hM0
  obtain ⟨hQ0, hQ1⟩ := log_step hA0 hM0
  have hlog : Real.log (B / A) = Real.log B - Real.log A := Real.log_div hB0.ne' hA0.ne'
  have e1 : M * (B + M)⁻¹ = M / (B + M) := by rw [div_eq_mul_inv]
  have e2 : M * (A + M)⁻¹ = M / (A + M) := by rw [div_eq_mul_inv]
  have d1 : M / (B + M) ≤ M / (A + M) := div_le_div_of_nonneg_left hM0 (by linarith) (by linarith)
  have d2 : M / (A + M) ≤ M / A := div_le_div_of_nonneg_left hM0 hA0 (by linarith)
  have d3 : M / B ≤ M / A := div_le_div_of_nonneg_left hM0 hA0 hAB
  have d0 : 0 ≤ M / (B + M) := by positivity
  have d4 : 0 ≤ M / A := by positivity
  have key : π ^ 2 * (Real.log (B + M) + M * (B + M)⁻¹) - π ^ 2 * (Real.log (A + M) + M * (A + M)⁻¹)
      - π ^ 2 * Real.log (B / A) = π ^ 2 * ((Real.log (B + M) - Real.log B) -
        (Real.log (A + M) - Real.log A) + (M / (B + M) - M / (A + M))) := by
    rw [hlog, e1, e2]; ring
  rw [key, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π ^ 2),
    show 2 * π ^ 2 * M / A = π ^ 2 * (2 * (M / A)) by ring]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)

/-- **Below its mass a lepton does not run**: the massive shell is at most `π² μ₂⁴/(2 m⁴)`. -/
theorem heavy_frozen {m μ₁ μ₂ : ℝ} (hm : 0 < m) (h0 : 0 ≤ μ₁) (h12 : μ₁ ≤ μ₂) :
    |∫ r in μ₁..μ₂, 2 * π ^ 2 * r ^ 3 / (r ^ 2 + m ^ 2) ^ 2| ≤
      π ^ 2 * μ₂ ^ 4 / (2 * (m ^ 2) ^ 2) := by
  have hpos : ∀ y : ℝ, 0 < y ^ 2 + m ^ 2 := fun y => by positivity
  have hc : Continuous fun r : ℝ => 2 * π ^ 2 * r ^ 3 / (r ^ 2 + m ^ 2) ^ 2 :=
    (continuous_const.mul (continuous_pow 3)).div (by fun_prop)
      (fun y => (pow_pos (hpos y) 2).ne')
  have hg : Continuous fun r : ℝ => 2 * π ^ 2 / (m ^ 2) ^ 2 * r ^ 3 :=
    continuous_const.mul (continuous_pow 3)
  have hnn : 0 ≤ ∫ r in μ₁..μ₂, 2 * π ^ 2 * r ^ 3 / (r ^ 2 + m ^ 2) ^ 2 :=
    intervalIntegral.integral_nonneg h12 fun r hr => by
      have : 0 ≤ r := h0.trans hr.1
      positivity
  have hmono := intervalIntegral.integral_mono_on h12 (hc.intervalIntegrable (μ := volume) μ₁ μ₂)
    (hg.intervalIntegrable (μ := volume) μ₁ μ₂) fun r hr => by
      have hr0 : 0 ≤ r := h0.trans hr.1
      have hm2 : (0 : ℝ) < (m ^ 2) ^ 2 := by positivity
      calc 2 * π ^ 2 * r ^ 3 / (r ^ 2 + m ^ 2) ^ 2 ≤ 2 * π ^ 2 * r ^ 3 / (m ^ 2) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) hm2
              (pow_le_pow_left₀ (by positivity) (by nlinarith) 2)
        _ = 2 * π ^ 2 / (m ^ 2) ^ 2 * r ^ 3 := by ring
  rw [abs_of_nonneg hnn]
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  have hμ4 : 0 ≤ μ₁ ^ 4 := by positivity
  calc 2 * π ^ 2 / (m ^ 2) ^ 2 * ((μ₂ ^ (3 + 1) - μ₁ ^ (3 + 1)) / ((3 : ℕ) + 1 : ℝ))
      = π ^ 2 / (2 * (m ^ 2) ^ 2) * (μ₂ ^ 4 - μ₁ ^ 4) := by ring
    _ ≤ π ^ 2 / (2 * (m ^ 2) ^ 2) * μ₂ ^ 4 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = π ^ 2 * μ₂ ^ 4 / (2 * (m ^ 2) ^ 2) := by ring

end PMAction.Decoupling
