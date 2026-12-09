import PMAction.LeadingLog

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
* `threshold_piece`: from its own mass up, the shell is the log plus a constant that tends to
  `−π² (ln 2 + 1/2)`: a scheme conversion, not running.

So the running between two scales is additive over the leptons lighter than the lower scale, each
with the log, and the leptons heavier than the upper scale drop out. A lepton whose mass lies
between the two scales contributes a definite threshold piece, `massive_shell` from its mass up.

On the substrate. The lepton's line has the D₄ symbol (`LeadingLog.symbol`), so its loop kernel is
`massLoop = 1/(symbol + m²)²`. `massive_gap`: pointwise it is the continuum's up to
`(2/3) a²/|k|²`, the same bound as the massless kernel (`LeadingLog.kernel_gap`).
`lattice_shell`: its shell is the continuum's radial integral up to `(2/3) a² π² (M² − μ²)`
(`LeadingLog.shell_error`). `lattice_light_runs`, `lattice_heavy_frozen`: decoupling on the
substrate, each with that extra `O(a²)`.
-/

noncomputable section
namespace PMAction.Decoupling
open Real MeasureTheory PMAction.LeadingLog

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

/-- **The threshold piece.** A lepton running from its own mass `m` up to `M` gives the log
`π² ln(M²/m²)` plus the constant `π² (ln((M² + m²)/(2M²)) + m²/(M² + m²) − 1/2)`, which tends to
`−π² (ln 2 + 1/2)` as `M/m` grows. The running itself is the log; the threshold leaves only a
constant, which is the conversion between the substrate's momentum-shell reading and the scheme in
which the radiative coefficients are quoted (`MSbar`, where one-loop decoupling at `μ = m` is
continuous). -/
theorem threshold_piece {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    (∫ r in m..M, 2 * π ^ 2 * r ^ 3 / (r ^ 2 + m ^ 2) ^ 2) - π ^ 2 * Real.log (M ^ 2 / m ^ 2) =
      π ^ 2 * (Real.log ((M ^ 2 + m ^ 2) / (2 * M ^ 2)) + m ^ 2 / (M ^ 2 + m ^ 2) - 1 / 2) := by
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm.ne'
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM.ne'
  have hS : M ^ 2 + m ^ 2 ≠ 0 := (add_pos (pow_pos hM 2) (pow_pos hm 2)).ne'
  rw [massive_shell hm, Real.log_div hM2 hm2, Real.log_div hS (mul_ne_zero two_ne_zero hM2),
    Real.log_mul two_ne_zero hM2, show m ^ 2 + m ^ 2 = 2 * m ^ 2 by ring,
    Real.log_mul two_ne_zero hm2, show m ^ 2 * (2 * m ^ 2)⁻¹ = 1 / 2 by field_simp,
    div_eq_mul_inv (m ^ 2)]
  ring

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

/-- The substrate's massive loop kernel `1/(symbol + m²)²`. -/
def massLoop (a m : ℝ) (k : Mom) : ℝ := 1 / (symbol a (fun i => k i) + m ^ 2) ^ 2

/-- **The massive kernel's gap.** For `a²|k|² ≤ 6`, `|1/(symbol + m²)² − 1/(|k|² + m²)²| ≤
(2/3) a²/|k|²`. -/
theorem massive_gap {a m : ℝ} (ha : 0 < a) {w : Fin 4 → ℝ} (hw0 : 0 < sq4 w)
    (hw : a ^ 2 * sq4 w ≤ 6) :
    |1 / (symbol a w + m ^ 2) ^ 2 - 1 / (sq4 w + m ^ 2) ^ 2| ≤ 2 / 3 * a ^ 2 / sq4 w := by
  have hs := half_le_symbol ha hw
  have hsq := symbol_le ha w
  have hg := (symbol_gap ha w).2
  set s := symbol a w
  set q := sq4 w
  have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
  have spos : 0 < s := by linarith
  have hu : 0 < s + m ^ 2 := by linarith
  have hv : 0 < q + m ^ 2 := by linarith
  have hnn : 0 ≤ 1 / (s + m ^ 2) ^ 2 - 1 / (q + m ^ 2) ^ 2 :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ hu.le (by linarith) 2))
  rw [abs_of_nonneg hnn, div_sub_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) hw0]
  have F1 : (q - s) * ((q + m ^ 2) + (s + m ^ 2)) * q ≤
      a ^ 2 / 12 * q ^ 2 * (2 * (q + m ^ 2)) * q :=
    mul_le_mul_of_nonneg_right (mul_le_mul hg (by linarith) (by linarith) (by positivity))
      hw0.le
  have F2 : a ^ 2 * (q + m ^ 2) * q ^ 3 ≤ a ^ 2 * (q + m ^ 2) * (q + m ^ 2) ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0.le (by linarith) 3) (by positivity)
  have F3 : 2 / 3 * a ^ 2 * (q + m ^ 2) ^ 2 * ((q + m ^ 2) / 2) ^ 2 ≤
      2 / 3 * a ^ 2 * (q + m ^ 2) ^ 2 * (s + m ^ 2) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity)
  nlinarith [F1, F2, F3]

/-- The continuum's massive shell as a radial integral. -/
theorem cont_massive_shell {m μ M : ℝ} (hμ : 0 ≤ μ) (hμM : μ ≤ M) :
    ∫ k in shell μ M, 1 / (‖k‖ ^ 2 + m ^ 2) ^ 2 =
      ∫ r in μ..M, 2 * π ^ 2 * r ^ 3 / (r ^ 2 + m ^ 2) ^ 2 := by
  rw [shell_radial (fun y => 1 / (y ^ 2 + m ^ 2) ^ 2) hμ, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hμM, ← intervalIntegral.integral_const_mul]
  congr 1
  funext y
  ring

/-- **The substrate's massive shell.** For `a²M² ≤ 6`, it is the continuum's radial integral up
to `(2/3) a² π² (M² − μ²)`. -/
theorem lattice_shell {a m μ M : ℝ} (ha : 0 < a) (hm : 0 < m) (hμ : 0 < μ) (hμM : μ ≤ M)
    (hMa : a ^ 2 * M ^ 2 ≤ 6) :
    |(∫ k in shell μ M, massLoop a m k) - ∫ r in μ..M, 2 * π ^ 2 * r ^ 3 / (r ^ 2 + m ^ 2) ^ 2| ≤
      2 / 3 * a ^ 2 * (π ^ 2 * (M ^ 2 - μ ^ 2)) := by
  have hS : MeasurableSet (shell μ M) := measurable_norm measurableSet_Ioo
  have hmem : ∀ k ∈ shell μ M, μ < ‖k‖ ∧ ‖k‖ < M := fun k hk => by simpa [shell] using hk
  have hsub : shell μ M ⊆ Metric.ball (0 : Mom) M := fun k hk =>
    mem_ball_zero_iff.2 (hmem k hk).2
  have hfin : volume (shell μ M) < ⊤ := (measure_mono hsub).trans_lt measure_ball_lt_top
  have hq : ∀ k : Mom, sq4 (fun i => k i) = ‖k‖ ^ 2 :=
    fun k => (EuclideanSpace.real_norm_sq_eq k).symm
  have hm4 : 0 < m ^ 2 := by positivity
  have hpt : ∀ k ∈ shell μ M, ‖massLoop a m k - 1 / (‖k‖ ^ 2 + m ^ 2) ^ 2‖ ≤
      2 / 3 * a ^ 2 * ‖k‖⁻¹ ^ 2 := by
    intro k hk
    obtain ⟨h1, h2⟩ := hmem k hk
    have hk0 : 0 < ‖k‖ := hμ.trans h1
    have hq0 : 0 < sq4 (fun i => k i) := by rw [hq]; positivity
    have hqa : a ^ 2 * sq4 (fun i => k i) ≤ 6 := by
      rw [hq]
      have : ‖k‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hk0.le h2.le 2
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg a)]
    have h := massive_gap (m := m) ha hq0 hqa
    rw [Real.norm_eq_abs, show 2 / 3 * a ^ 2 * ‖k‖⁻¹ ^ 2 = 2 / 3 * a ^ 2 / sq4 (fun i => k i) by
      rw [hq]; ring]
    unfold massLoop
    rw [← hq]
    exact h
  have hinv : ∀ k ∈ shell μ M, ‖k‖⁻¹ ≤ μ⁻¹ := fun k hk => inv_anti₀ hμ (hmem k hk).1.le
  have hcm : Measurable fun k : Mom => 1 / (‖k‖ ^ 2 + m ^ 2) ^ 2 := by fun_prop
  have hlm : Measurable fun k : Mom => massLoop a m k := by
    unfold massLoop symbol rk
    fun_prop
  have hbm : Measurable fun k : Mom => 2 / 3 * a ^ 2 * ‖k‖⁻¹ ^ 2 :=
    measurable_const.mul ((measurable_norm.inv).pow_const 2)
  have hBk : ∀ k ∈ shell μ M, 2 / 3 * a ^ 2 * ‖k‖⁻¹ ^ 2 ≤ 2 / 3 * a ^ 2 * μ⁻¹ ^ 2 := fun k hk =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg k)) (hinv k hk) 2)
      (by positivity)
  have hcont : IntegrableOn (fun k : Mom => 1 / (‖k‖ ^ 2 + m ^ 2) ^ 2) (shell μ M) :=
    IntegrableOn.of_bound hfin hcm.aestronglyMeasurable (1 / (m ^ 2) ^ 2)
      ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall fun k _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ hm4.le (by nlinarith [sq_nonneg ‖k‖]) 2)))
  have hbnd : IntegrableOn (fun k : Mom => 2 / 3 * a ^ 2 * ‖k‖⁻¹ ^ 2) (shell μ M) :=
    IntegrableOn.of_bound hfin hbm.aestronglyMeasurable (2 / 3 * a ^ 2 * μ⁻¹ ^ 2)
      ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall fun k hk => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hBk k hk))
  have hdiff : IntegrableOn (fun k : Mom => massLoop a m k - 1 / (‖k‖ ^ 2 + m ^ 2) ^ 2)
      (shell μ M) :=
    IntegrableOn.of_bound hfin (hlm.sub hcm).aestronglyMeasurable (2 / 3 * a ^ 2 * μ⁻¹ ^ 2)
      ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall fun k hk =>
        (hpt k hk).trans (hBk k hk)))
  have hlat : IntegrableOn (fun k : Mom => massLoop a m k) (shell μ M) :=
    (hdiff.add hcont).congr_fun (fun k _ => by simp) hS
  rw [← cont_massive_shell hμ.le hμM, ← integral_sub hlat hcont, ← shell_error hμ.le hμM,
    ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hbnd ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall hpt))

/-- **On the substrate, above its mass a lepton runs.** -/
theorem lattice_light_runs {a m μ M : ℝ} (ha : 0 < a) (hm : 0 < m) (h1 : m ≤ μ) (hμM : μ ≤ M)
    (hMa : a ^ 2 * M ^ 2 ≤ 6) :
    |(∫ k in shell μ M, massLoop a m k) - π ^ 2 * Real.log (M ^ 2 / μ ^ 2)| ≤
      2 * π ^ 2 * m ^ 2 / μ ^ 2 + 2 / 3 * a ^ 2 * (π ^ 2 * (M ^ 2 - μ ^ 2)) := by
  have hL := lattice_shell ha hm (hm.trans_le h1) hμM hMa
  have hC := light_runs hm h1 hμM
  rw [abs_le] at hL hC ⊢
  constructor <;> linarith [hL.1, hL.2, hC.1, hC.2]

/-- **On the substrate, below its mass a lepton does not run.** -/
theorem lattice_heavy_frozen {a m μ M : ℝ} (ha : 0 < a) (hm : 0 < m) (hμ : 0 < μ) (hμM : μ ≤ M)
    (hMa : a ^ 2 * M ^ 2 ≤ 6) :
    |∫ k in shell μ M, massLoop a m k| ≤
      π ^ 2 * M ^ 4 / (2 * (m ^ 2) ^ 2) + 2 / 3 * a ^ 2 * (π ^ 2 * (M ^ 2 - μ ^ 2)) := by
  have hL := lattice_shell ha hm hμ hμM hMa
  have hC := heavy_frozen hm hμ.le hμM
  rw [abs_le] at hL hC ⊢
  constructor <;> linarith [hL.1, hL.2, hC.1, hC.2]

end PMAction.Decoupling
