import PMAction.LeadingLog

/-!
# The finite one-loop kernel on the D₄ substrate

`LeadingLog` handles the log-divergent kernel `1/k⁴`: the substrate's shell is the continuum's
`2π² ln(M/μ)` up to `O(a²M²)`. After the Ward identity (`SpinorVertex.propagator_ward`) cancels the
log between vertex and self-energy, the parts that remain are finite. By power counting they have
one more propagator than the log, so their scalar kernel is `1/k⁶`. This module shows that kernel
is the continuum's on the substrate, with an explicit bound.

* `finite_kernel_gap`: for `a²|k|² ≤ 6`, `|1/symbol³ − 1/|k|⁶| ≤ 2a²/|k|⁴`.
* `shell_cube`: the continuum shell `∫_{μ<|k|<M} |k|⁻⁶ = π² (μ⁻² − M⁻²)`.
* `shell_finite`: for `a²M² ≤ 6`, the substrate's shell is `π² (μ⁻² − M⁻²)` up to
  `4π² a² ln(M/μ)`.

Read at the physical scale `μ ~ m`: relative to the continuum value `π²/μ²`, the gap is at most
`4 (aμ)² ln(M/μ)`. So the finite part of the one-loop dressing is the continuum's, and the cutoff
enters only at `(am)² ln(1/(am))`.

The substrate's outer zone `a²|k|² > 6` is now controlled inside the D₄ Brillouin zone (the
24-cell, not the cube) by `ZoneBound.symbol_zone_lower`: `symbol a w ≥ (κ/6)|w|²` with the explicit
constant `κ = 6/π²` (any positive constant serves; the sharp one is `16/π²`). The continuum tail `|k| > M`, which is
`π²/M² = π² a²/6` at the edge `a²M² = 6`, still stays open (decay TODO, radiative step 3); it is
`O(a²)` by power counting. The bound is for the scalar kernel; numerators and external momenta
multiply it by bounded factors on the shell.
-/

noncomputable section
namespace PMAction.FiniteKernel
open Real MeasureTheory Metric Set PMAction.LeadingLog

/-- **The finite kernel's gap.** For `a²|k|² ≤ 6`, `|1/symbol³ − 1/|k|⁶| ≤ 2a²/|k|⁴`. -/
theorem finite_kernel_gap {a : ℝ} (ha : 0 < a) {w : Fin 4 → ℝ} (hw0 : 0 < sq4 w)
    (hw : a ^ 2 * sq4 w ≤ 6) :
    |1 / symbol a w ^ 3 - 1 / sq4 w ^ 3| ≤ 2 * a ^ 2 / sq4 w ^ 2 := by
  have hs := half_le_symbol ha hw
  have hsq := symbol_le ha w
  have hg := (symbol_gap ha w).2
  set s := symbol a w
  set q := sq4 w
  have spos : 0 < s := by linarith
  have hnn : 0 ≤ 1 / s ^ 3 - 1 / q ^ 3 := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ spos.le hsq 3)
  rw [abs_of_nonneg hnn, div_sub_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (pow_pos hw0 2)]
  have hb : q ^ 2 + q * s + s ^ 2 ≤ 3 * q ^ 2 := by nlinarith
  have h1 : (q - s) * (q ^ 2 + q * s + s ^ 2) ≤ a ^ 2 / 12 * q ^ 2 * (3 * q ^ 2) :=
    mul_le_mul hg hb (by positivity) (by positivity)
  have h2 : (q / 2) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by positivity) hs 3
  calc (1 * q ^ 3 - s ^ 3 * 1) * q ^ 2 = ((q - s) * (q ^ 2 + q * s + s ^ 2)) * q ^ 2 := by ring
    _ ≤ (a ^ 2 / 12 * q ^ 2 * (3 * q ^ 2)) * q ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg q)
    _ = 2 * a ^ 2 * ((q / 2) ^ 3 * q ^ 3) := by ring
    _ ≤ 2 * a ^ 2 * (s ^ 3 * q ^ 3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)

/-- The substrate's finite kernel `1/symbol³`. -/
def finKernel (a : ℝ) (k : Mom) : ℝ := 1 / symbol a (fun i => k i) ^ 3

/-- **The continuum finite shell.** `∫_{μ<|k|<M} |k|⁻⁶ = π² (μ⁻² − M⁻²)`. -/
theorem shell_cube {μ M : ℝ} (hμ : 0 < μ) (hμM : μ ≤ M) :
    ∫ k in shell μ M, ‖k‖⁻¹ ^ 6 = π ^ 2 * (μ⁻¹ ^ 2 - M⁻¹ ^ 2) := by
  have h : ∫ k in shell μ M, ‖k‖⁻¹ ^ 6 = 2 * π ^ 2 * ∫ y in Ioo μ M, y ^ 3 * y⁻¹ ^ 6 :=
    shell_radial (fun y => y⁻¹ ^ 6) hμ.le
  have e : ∀ y : ℝ, y ^ 3 * y⁻¹ ^ 6 = y⁻¹ ^ 3 := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    rw [show y ^ 3 * y⁻¹ ^ 6 = (y * y⁻¹) ^ 3 * y⁻¹ ^ 3 by ring, mul_inv_cancel₀ hy, one_pow,
      one_mul]
  have hne : ∀ x ∈ uIcc μ M, x ≠ 0 := fun x hx => by
    rw [uIcc_of_le hμM] at hx; exact (hμ.trans_le hx.1).ne'
  have hd : ∀ x ∈ uIcc μ M,
      HasDerivAt (fun y : ℝ => -(y⁻¹ * y⁻¹) / 2) (x⁻¹ ^ 3) x := by
    intro x hx
    have h := (((hasDerivAt_inv (hne x hx)).mul (hasDerivAt_inv (hne x hx))).neg).div_const 2
    convert h using 1
    ring
  have hc : ContinuousOn (fun y : ℝ => y⁻¹ ^ 3) (uIcc μ M) :=
    (continuousOn_inv₀.mono fun x hx => Set.mem_compl_singleton_iff.2 (hne x hx)).pow 3
  rw [h]
  simp only [e]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hμM,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring

/-- The error kernel's shell integral: `∫_{μ<|k|<M} 2a²|k|⁻⁴ = 2a² · 2π² ln(M/μ)`. -/
theorem shell_error4 {a μ M : ℝ} (hμ : 0 < μ) (hμM : μ ≤ M) :
    ∫ k in shell μ M, 2 * a ^ 2 * ‖k‖⁻¹ ^ 4 = 2 * a ^ 2 * (2 * π ^ 2 * Real.log (M / μ)) := by
  rw [integral_const_mul, shell_log hμ hμM]

/-- **The substrate's finite shell.** For `a²M² ≤ 6`, the shell integral of the substrate's
finite kernel is the continuum's `π² (μ⁻² − M⁻²)` up to `4π² a² ln(M/μ)`. -/
theorem shell_finite {a μ M : ℝ} (ha : 0 < a) (hμ : 0 < μ) (hμM : μ ≤ M)
    (hMa : a ^ 2 * M ^ 2 ≤ 6) :
    |(∫ k in shell μ M, finKernel a k) - π ^ 2 * (μ⁻¹ ^ 2 - M⁻¹ ^ 2)| ≤
      2 * a ^ 2 * (2 * π ^ 2 * Real.log (M / μ)) := by
  have hS : MeasurableSet (shell μ M) := measurable_norm measurableSet_Ioo
  have hmem : ∀ k ∈ shell μ M, μ < ‖k‖ ∧ ‖k‖ < M := fun k hk => by simpa [shell] using hk
  have hsub : shell μ M ⊆ ball (0 : Mom) M := fun k hk => mem_ball_zero_iff.2 (hmem k hk).2
  have hfin : volume (shell μ M) < ⊤ := (measure_mono hsub).trans_lt measure_ball_lt_top
  have hq : ∀ k : Mom, sq4 (fun i => k i) = ‖k‖ ^ 2 :=
    fun k => (EuclideanSpace.real_norm_sq_eq k).symm
  have hpt : ∀ k ∈ shell μ M, ‖finKernel a k - ‖k‖⁻¹ ^ 6‖ ≤ 2 * a ^ 2 * ‖k‖⁻¹ ^ 4 := by
    intro k hk
    obtain ⟨h1, h2⟩ := hmem k hk
    have hk0 : 0 < ‖k‖ := hμ.trans h1
    have hq0 : 0 < sq4 (fun i => k i) := by rw [hq]; positivity
    have hqa : a ^ 2 * sq4 (fun i => k i) ≤ 6 := by
      rw [hq]
      have : ‖k‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hk0.le h2.le 2
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg a)]
    have h := finite_kernel_gap ha hq0 hqa
    rw [Real.norm_eq_abs, show ‖k‖⁻¹ ^ 6 = 1 / sq4 (fun i => k i) ^ 3 by rw [hq]; ring,
      show 2 * a ^ 2 * ‖k‖⁻¹ ^ 4 = 2 * a ^ 2 / sq4 (fun i => k i) ^ 2 by rw [hq]; ring]
    exact h
  have hinv : ∀ k ∈ shell μ M, ‖k‖⁻¹ ≤ μ⁻¹ := fun k hk => inv_anti₀ hμ (hmem k hk).1.le
  have hsc : Continuous fun k : Mom => symbol a (fun i => k i) := by
    unfold symbol rk; fun_prop
  have hcm : Measurable fun k : Mom => ‖k‖⁻¹ ^ 6 := (measurable_norm.inv).pow_const 6
  have hlm : Measurable fun k : Mom => finKernel a k := by
    unfold finKernel; exact measurable_const.div (hsc.measurable.pow_const 3)
  have hbm : Measurable fun k : Mom => 2 * a ^ 2 * ‖k‖⁻¹ ^ 4 :=
    measurable_const.mul ((measurable_norm.inv).pow_const 4)
  have hBk : ∀ k ∈ shell μ M, 2 * a ^ 2 * ‖k‖⁻¹ ^ 4 ≤ 2 * a ^ 2 * μ⁻¹ ^ 4 := fun k hk =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg k)) (hinv k hk) 4)
      (by positivity)
  have hcont : IntegrableOn (fun k : Mom => ‖k‖⁻¹ ^ 6) (shell μ M) :=
    IntegrableOn.of_bound hfin hcm.aestronglyMeasurable (μ⁻¹ ^ 6)
      ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall fun k hk => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg k)) (hinv k hk) 6))
  have hbnd : IntegrableOn (fun k : Mom => 2 * a ^ 2 * ‖k‖⁻¹ ^ 4) (shell μ M) :=
    IntegrableOn.of_bound hfin hbm.aestronglyMeasurable (2 * a ^ 2 * μ⁻¹ ^ 4)
      ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall fun k hk => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hBk k hk))
  have hdiff : IntegrableOn (fun k : Mom => finKernel a k - ‖k‖⁻¹ ^ 6) (shell μ M) :=
    IntegrableOn.of_bound hfin (hlm.sub hcm).aestronglyMeasurable (2 * a ^ 2 * μ⁻¹ ^ 4)
      ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall fun k hk =>
        (hpt k hk).trans (hBk k hk)))
  have hlat : IntegrableOn (fun k : Mom => finKernel a k) (shell μ M) :=
    (hdiff.add hcont).congr_fun (fun k _ => by simp) hS
  rw [← shell_cube hμ hμM, ← integral_sub hlat hcont, ← shell_error4 hμ hμM,
    ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hbnd ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall hpt))

end PMAction.FiniteKernel
