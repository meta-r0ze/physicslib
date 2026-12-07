import PMAction.LeadingLog
import PMAction.ZoneBound
import Mathlib.Analysis.Real.Pi.Bounds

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
* `ball_sub_zone`, `zone_sub_ball`: the ball `a²|k|² ≤ 6` lies in the D₄ zone, and the zone lies
  in `‖k‖ ≤ 2π/a`.
* `outer_zone_bound`: on the zone outside `‖k‖ > √6/a`, `∫ finKernel ≤ π⁸ a²/6`.
* `continuum_tail`: `∫_{‖k‖ > M} |k|⁻⁶ = π²/M²`.
* `zone_finite`: over the whole D₄ zone outside `‖k‖ > μ`, the substrate kernel is `π²/μ²` up to
  `4π²a² ln(√6/(aμ)) + π⁸a²/6 + π²a²/6`.

Read at the physical scale `μ ~ m`: relative to the continuum value `π²/μ²`, the gap is at most
`4 (aμ)² ln(√6/(aμ)) + O(a²)`. So the finite part of the one-loop dressing is the continuum's, and
the cutoff enters only at `(am)² ln(1/(am))`. The outer-zone part is controlled by
`ZoneBound.symbol_zone_lower`, with the explicit constant `κ = 6/π²` (any positive constant serves;
the sharp one is `16/π²`), and `continuum_tail` supplies the continuum tail. The bound is for the
scalar kernel; numerators and external momenta multiply it by bounded factors on the shell.
-/

noncomputable section
namespace PMAction.FiniteKernel
open Real MeasureTheory Metric Set PMAction.LeadingLog PMAction.ZoneBound Filter Topology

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

def zoneSet (a : ℝ) : Set Mom := {k : Mom | Zone (fun i => a * k i)}
lemma sq4_norm (k : Mom) : sq4 (fun i => k i) = ‖k‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq k).symm
lemma abs_sum_le_two_norm (k : Mom) : ∑ i, |k i| ≤ 2 * ‖k‖ := by
  have hc : (∑ i, |k i|) ^ 2 ≤ (4 : ℝ) * ∑ i, |k i| ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |k i|))
  have hq : ∑ i, |k i| ^ 2 = ‖k‖ ^ 2 := by
    rw [← sq4_norm k]; unfold sq4
    exact Finset.sum_congr rfl fun i _ => by rw [sq_abs]
  have hs : 0 ≤ ∑ i, |k i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hn : 0 ≤ ‖k‖ := norm_nonneg k
  have hsquare : (∑ i, |k i|) ^ 2 ≤ (2 * ‖k‖) ^ 2 := by nlinarith
  have := (sq_le_sq.mp hsquare)
  rw [abs_of_nonneg hs, abs_of_nonneg (by positivity : 0 ≤ 2 * ‖k‖)] at this
  exact this
lemma abs_coord_le_norm (k : Mom) (i : Fin 4) : |k i| ≤ ‖k‖ := by
  have hsq : (k i) ^ 2 ≤ ‖k‖ ^ 2 := by
    rw [← sq4_norm k]; unfold sq4
    exact Finset.single_le_sum (fun j _ => sq_nonneg (k j)) (Finset.mem_univ i)
  have h := sq_le_sq.mp hsq
  simpa using h
lemma ball_sub_zone {a : ℝ} (ha : 0 < a) :
    {k : Mom | a ^ 2 * ‖k‖ ^ 2 ≤ 6} ⊆ zoneSet a := by
  intro k hk
  have hk' : a ^ 2 * ‖k‖ ^ 2 ≤ 6 := hk
  have ha0 : 0 ≤ a := ha.le
  have hsqrt6 : Real.sqrt 6 < π := by
    have h6 : Real.sqrt 6 < 3 := by
      rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 3)]; norm_num
    linarith [Real.pi_gt_three]
  have hn : ‖k‖ ≤ Real.sqrt 6 / a := by
    have hsq : ‖k‖ ^ 2 ≤ 6 / a ^ 2 := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < a ^ 2)]
      nlinarith [hk']
    have hs6 : (Real.sqrt 6 / a) ^ 2 = 6 / a ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
    have hsq' : ‖k‖ ^ 2 ≤ (Real.sqrt 6 / a) ^ 2 := by rwa [hs6]
    have := sq_le_sq.mp hsq'
    rw [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (div_nonneg (Real.sqrt_nonneg 6) ha0)] at this
    exact this
  constructor
  · intro i
    have hki := abs_coord_le_norm k i
    have hlt : |a * k i| ≤ Real.sqrt 6 := by
      rw [abs_mul, abs_of_nonneg ha0]
      calc a * |k i| ≤ a * ‖k‖ := mul_le_mul_of_nonneg_left hki ha0
        _ ≤ a * (Real.sqrt 6 / a) := mul_le_mul_of_nonneg_left hn ha0
        _ = Real.sqrt 6 := by field_simp
    exact hlt.trans hsqrt6.le
  · have hsum : ∑ i, |a * k i| = a * ∑ i, |k i| := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg ha0]
    rw [hsum]
    calc a * ∑ i, |k i| ≤ a * (2 * ‖k‖) := mul_le_mul_of_nonneg_left (abs_sum_le_two_norm k) ha0
      _ ≤ a * (2 * (Real.sqrt 6 / a)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (by norm_num)) ha0
      _ = 2 * Real.sqrt 6 := by field_simp
      _ ≤ 2 * π := by nlinarith [hsqrt6]
lemma zone_sub_ball {a : ℝ} (ha : 0 < a) :
    zoneSet a ⊆ {k : Mom | ‖k‖ ≤ 2 * π / a} := by
  intro k hk
  have ha0 : 0 ≤ a := ha.le
  have hx : ∀ i, (a * k i) ^ 2 ≤ π * |a * k i| := by
    intro i
    have h := hk.1 i
    have h0 : 0 ≤ |a * k i| := abs_nonneg _
    calc (a * k i) ^ 2 = |a * k i| ^ 2 := (sq_abs _).symm
      _ = |a * k i| * |a * k i| := by ring
      _ ≤ π * |a * k i| := mul_le_mul_of_nonneg_right h h0
  have hsum : ∑ i, (a * k i) ^ 2 ≤ π * ∑ i, |a * k i| := by
    calc ∑ i, (a * k i) ^ 2 ≤ ∑ i, π * |a * k i| := Finset.sum_le_sum fun i _ => hx i
      _ = π * ∑ i, |a * k i| := by rw [Finset.mul_sum]
  have hscale : ∑ i, (a * k i) ^ 2 = a ^ 2 * ‖k‖ ^ 2 := by
    change sq4 (fun i => a * k i) = a ^ 2 * ‖k‖ ^ 2
    rw [sq4_smul, sq4_norm]
  have hnorm2 : (a * ‖k‖) ^ 2 ≤ (2 * π) ^ 2 := by
    have h := hsum.trans (mul_le_mul_of_nonneg_left hk.2 (le_of_lt pi_pos))
    rw [hscale] at h
    nlinarith
  have hnorm : a * ‖k‖ ≤ 2 * π := by
    have := sq_le_sq.mp hnorm2
    rwa [abs_of_nonneg (mul_nonneg ha0 (norm_nonneg _)),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * π)] at this
  change ‖k‖ ≤ 2 * π / a
  rw [le_div_iff₀ ha]
  nlinarith

lemma measurableSet_zoneSet (a : ℝ) : MeasurableSet (zoneSet a) := by
  have hcoord : ∀ i : Fin 4, Measurable fun k : Mom => |a * k i| := fun i => by fun_prop
  have hsum : Measurable fun k : Mom => ∑ i, |a * k i| := by fun_prop
  have hset : zoneSet a =
      (⋂ i : Fin 4, {k : Mom | |a * k i| ≤ π}) ∩ {k : Mom | ∑ i, |a * k i| ≤ 2 * π} := by
    ext k
    simp only [zoneSet, Zone, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
  rw [hset]
  exact (MeasurableSet.iInter fun i => measurableSet_le (hcoord i) measurable_const).inter
    (measurableSet_le hsum measurable_const)

lemma outer_zone_bound {a : ℝ} (ha : 0 < a) :
    0 ≤ ∫ k in zoneSet a ∩ {k : Mom | Real.sqrt 6 / a < ‖k‖}, finKernel a k ∧
      ∫ k in zoneSet a ∩ {k : Mom | Real.sqrt 6 / a < ‖k‖}, finKernel a k ≤ π ^ 8 * a ^ 2 / 6 := by
  set M : ℝ := Real.sqrt 6 / a with hMdef
  have hM : 0 < M := by rw [hMdef]; positivity
  have hOmeas : MeasurableSet (zoneSet a ∩ {k : Mom | M < ‖k‖}) :=
    (measurableSet_zoneSet a).inter (measurable_norm measurableSet_Ioi)
  have hOsub : zoneSet a ∩ {k : Mom | M < ‖k‖} ⊆ shell M (4 * π / a) := by
    intro k hk
    have hnorm : ‖k‖ ≤ 2 * π / a := zone_sub_ball ha hk.1
    have hlt : ‖k‖ < 4 * π / a := by
      have h12 : 2 * π / a < 4 * π / a := by
        rw [div_lt_div_iff_of_pos_right ha]
        nlinarith [pi_pos]
      exact hnorm.trans_lt h12
    exact ⟨hk.2, hlt⟩
  have hfin_vol : volume (zoneSet a ∩ {k : Mom | M < ‖k‖}) < ⊤ :=
    (measure_mono (fun k hk => by
      rw [mem_ball_zero_iff]
      exact (hOsub hk).2)).trans_lt measure_ball_lt_top
  have hlm : Measurable fun k : Mom => finKernel a k := by
    have hsc : Continuous fun k : Mom => symbol a (fun i => k i) := by
      unfold symbol rk; fun_prop
    unfold finKernel
    exact measurable_const.div (hsc.measurable.pow_const 3)
  have hsymbol : ∀ k ∈ zoneSet a ∩ {k : Mom | M < ‖k‖},
      ‖k‖ ^ 2 / π ^ 2 ≤ symbol a (fun i => k i) := by
    intro k hk
    have h := symbol_zone_lower ha hk.1
    have hk6 : kappa / 6 = 1 / π ^ 2 := by unfold kappa; ring
    rw [hk6, sq4_norm] at h
    simpa [div_eq_mul_inv, mul_comm] using h
  have hpos : ∀ k ∈ zoneSet a ∩ {k : Mom | M < ‖k‖}, 0 < symbol a (fun i => k i) := by
    intro k hk
    have hkn : 0 < ‖k‖ := hM.trans hk.2
    have h := hsymbol k hk
    have hp : 0 < ‖k‖ ^ 2 / π ^ 2 := by positivity
    exact hp.trans_le h
  have hpoint : ∀ k ∈ zoneSet a ∩ {k : Mom | M < ‖k‖},
      finKernel a k ≤ π ^ 6 * ‖k‖⁻¹ ^ 6 := by
    intro k hk
    have hs := hsymbol k hk
    have hkn : 0 < ‖k‖ := hM.trans hk.2
    have hbase : 0 < ‖k‖ ^ 2 / π ^ 2 := by positivity
    have hcube : (‖k‖ ^ 2 / π ^ 2) ^ 3 ≤ symbol a (fun i => k i) ^ 3 :=
      pow_le_pow_left₀ hbase.le hs 3
    calc finKernel a k = 1 / symbol a (fun i => k i) ^ 3 := rfl
      _ ≤ 1 / (‖k‖ ^ 2 / π ^ 2) ^ 3 :=
          one_div_le_one_div_of_le (by positivity) hcube
      _ = π ^ 6 * ‖k‖⁻¹ ^ 6 := by field_simp [hkn.ne']
  have hfinO : IntegrableOn (fun k : Mom => finKernel a k)
      (zoneSet a ∩ {k : Mom | M < ‖k‖}) := by
    refine IntegrableOn.of_bound hfin_vol hlm.aestronglyMeasurable (π ^ 6 * M⁻¹ ^ 6) ?_
    refine (ae_restrict_iff' hOmeas).2 (Filter.Eventually.of_forall fun k hk => ?_)
    have hkn : 0 < ‖k‖ := hM.trans hk.2
    have hinv : ‖k‖⁻¹ ^ 6 ≤ M⁻¹ ^ 6 := by
      have h1 : ‖k‖⁻¹ ≤ M⁻¹ := inv_anti₀ hM hk.2.le
      exact pow_le_pow_left₀ (by positivity) h1 6
    have hle := hpoint k hk
    have hf0 : 0 ≤ finKernel a k := by
      have := hpos k hk
      unfold finKernel
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hf0]
    exact hle.trans (mul_le_mul_of_nonneg_left hinv (by positivity))
  have hdom_shell : IntegrableOn (fun k : Mom => π ^ 6 * ‖k‖⁻¹ ^ 6) (shell M (4 * π / a)) := by
    have hmeas_shell : MeasurableSet (shell M (4 * π / a)) :=
      measurable_norm measurableSet_Ioo
    have hfin_shell : volume (shell M (4 * π / a)) < ⊤ := by
      have hsub_ball : shell M (4 * π / a) ⊆ ball 0 (4 * π / a) := by
        intro k hk
        rw [mem_ball_zero_iff]
        have hk' : M < ‖k‖ ∧ ‖k‖ < 4 * π / a := by simpa [shell] using hk
        exact hk'.2
      exact (measure_mono hsub_ball).trans_lt measure_ball_lt_top
    have hgm : Measurable fun k : Mom => π ^ 6 * ‖k‖⁻¹ ^ 6 :=
      measurable_const.mul ((measurable_norm.inv).pow_const 6)
    refine IntegrableOn.of_bound hfin_shell hgm.aestronglyMeasurable
      (π ^ 6 * M⁻¹ ^ 6) ?_
    refine (ae_restrict_iff' hmeas_shell).2 (Filter.Eventually.of_forall fun k hk => ?_)
    have hmem : M < ‖k‖ := by simpa [shell] using hk.1
    have hkn : 0 < ‖k‖ := hM.trans hmem
    have hinv : ‖k‖⁻¹ ^ 6 ≤ M⁻¹ ^ 6 := by
      have h1 : ‖k‖⁻¹ ≤ M⁻¹ := inv_anti₀ hM hmem.le
      exact pow_le_pow_left₀ (by positivity) h1 6
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  have hdomO : IntegrableOn (fun k : Mom => π ^ 6 * ‖k‖⁻¹ ^ 6)
      (zoneSet a ∩ {k : Mom | M < ‖k‖}) := hdom_shell.mono_set hOsub
  have hle1 : ∫ k in zoneSet a ∩ {k : Mom | M < ‖k‖}, finKernel a k ≤
      ∫ k in zoneSet a ∩ {k : Mom | M < ‖k‖}, π ^ 6 * ‖k‖⁻¹ ^ 6 :=
    setIntegral_mono_on hfinO hdomO hOmeas hpoint
  have hle2 : ∫ k in zoneSet a ∩ {k : Mom | M < ‖k‖}, π ^ 6 * ‖k‖⁻¹ ^ 6 ≤
      ∫ k in shell M (4 * π / a), π ^ 6 * ‖k‖⁻¹ ^ 6 := by
    have hOsub_ae : zoneSet a ∩ {k : Mom | M < ‖k‖} ≤ᵐ[volume] shell M (4 * π / a) :=
      Filter.Eventually.of_forall fun k hk => hOsub hk
    refine setIntegral_mono_set hdom_shell ?_ hOsub_ae
    exact (ae_restrict_iff' (measurable_norm measurableSet_Ioo)).2
      (Filter.Eventually.of_forall fun k hk => by positivity)
  have hMle : M ≤ 4 * π / a := by
    rw [hMdef]
    have hsqrt6 : Real.sqrt 6 < π := by
      have h6 : Real.sqrt 6 < 3 := by
        rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 3)]; norm_num
      linarith [Real.pi_gt_three]
    apply div_le_div_of_nonneg_right _ ha.le
    linarith [hsqrt6, pi_pos]
  have hshellval : ∫ k in shell M (4 * π / a), π ^ 6 * ‖k‖⁻¹ ^ 6 =
      π ^ 6 * (π ^ 2 * (M⁻¹ ^ 2 - (4 * π / a)⁻¹ ^ 2)) := by
    rw [integral_const_mul]
    rw [shell_cube hM hMle]
  have hMinv : M⁻¹ ^ 2 = a ^ 2 / 6 := by
    have hMsq : M ^ 2 = 6 / a ^ 2 := by
      rw [hMdef, div_pow, Real.sq_sqrt (by norm_num)]
    have hMne : M ≠ 0 := hM.ne'
    rw [show M⁻¹ ^ 2 = (M ^ 2)⁻¹ by rw [inv_pow]]
    rw [hMsq]
    field_simp
  have htail : (4 * π / a)⁻¹ ^ 2 = a ^ 2 / (16 * π ^ 2) := by
    rw [show (4 * π / a)⁻¹ ^ 2 = ((4 * π / a) ^ 2)⁻¹ by rw [inv_pow]]
    have h4 : (4 * π / a) ^ 2 = 16 * π ^ 2 / a ^ 2 := by
      rw [div_pow]; ring
    rw [h4]
    field_simp
  constructor
  · apply setIntegral_nonneg hOmeas
    intro k hk
    have := hpos k hk
    unfold finKernel
    positivity
  · calc ∫ k in zoneSet a ∩ {k : Mom | M < ‖k‖}, finKernel a k
        ≤ ∫ k in zoneSet a ∩ {k : Mom | M < ‖k‖}, π ^ 6 * ‖k‖⁻¹ ^ 6 := hle1
      _ ≤ ∫ k in shell M (4 * π / a), π ^ 6 * ‖k‖⁻¹ ^ 6 := hle2
      _ = π ^ 6 * (π ^ 2 * (M⁻¹ ^ 2 - (4 * π / a)⁻¹ ^ 2)) := hshellval
      _ ≤ π ^ 6 * (π ^ 2 * M⁻¹ ^ 2) := by
          have hnon : 0 ≤ (4 * π / a)⁻¹ ^ 2 := by positivity
          have hsub : M⁻¹ ^ 2 - (4 * π / a)⁻¹ ^ 2 ≤ M⁻¹ ^ 2 := by linarith
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsub (by positivity)) (by positivity)
      _ = π ^ 8 * a ^ 2 / 6 := by rw [hMinv]; ring

lemma radial_Ioi {M : ℝ} (hM : 0 < M) (g : ℝ → ℝ) :
    ∫ k in {k : Mom | M < ‖k‖}, g ‖k‖ = 2 * π ^ 2 * ∫ y in Set.Ioi M, y ^ 3 * g y := by
  have hS : MeasurableSet {k : Mom | M < ‖k‖} := measurable_norm measurableSet_Ioi
  rw [← integral_indicator hS]
  have e : {k : Mom | M < ‖k‖}.indicator (fun k => g ‖k‖) =
      fun k => (Set.Ioi M).indicator g ‖k‖ := by
    funext k
    by_cases hk : M < ‖k‖ <;> simp [Set.indicator, hk]
  rw [e, integral_fun_norm_addHaar volume ((Set.Ioi M).indicator g)]
  have e2 : ∀ y : ℝ, y ^ (Module.finrank ℝ Mom - 1) • (Set.Ioi M).indicator g y =
      (Set.Ioi M).indicator (fun y => y ^ 3 * g y) y := by
    intro y; rw [finrank_euclideanSpace_fin]; by_cases hy : y ∈ Set.Ioi M <;> simp [hy]
  simp only [e2]
  rw [setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.2 (show Set.Ioi M ⊆ Set.Ioi (0 : ℝ) from fun y hy => lt_trans hM hy),
    finrank_euclideanSpace_fin]
  have hv : volume.real (ball (0 : Mom) 1) = π ^ 2 / 2 := by
    rw [Measure.real, LoopMeasure.volume_ball_eq 0 zero_le_one,
      ENNReal.toReal_ofReal (by unfold LoopMeasure.ballVolume; positivity)]
    unfold LoopMeasure.ballVolume; ring
  rw [hv]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  ring

lemma integral_Ioi_inv_cube {M : ℝ} (hM : 0 < M) :
    ∫ y in Set.Ioi M, y⁻¹ ^ 3 = M⁻¹ ^ 2 / 2 := by
  have hne : ∀ x ∈ Set.Ioi M, x ≠ 0 := fun x hx => (hM.trans hx).ne'
  have hderiv : ∀ x ∈ Set.Ioi M,
      HasDerivAt (fun y : ℝ => -(y⁻¹ * y⁻¹) / 2) (x⁻¹ ^ 3) x := by
    intro x hx
    have h := (((hasDerivAt_inv (hne x hx)).mul (hasDerivAt_inv (hne x hx))).neg).div_const 2
    convert h using 1
    ring
  have hpos : ∀ x ∈ Set.Ioi M, (0:ℝ) ≤ x⁻¹ ^ 3 := fun x hx => by
    have hx0 : 0 < x := hM.trans hx
    positivity
  have hcont : ContinuousWithinAt (fun y : ℝ => -(y⁻¹ * y⁻¹) / 2) (Set.Ici M) M := by
    apply ContinuousAt.continuousWithinAt
    have h1 : ContinuousAt (fun y : ℝ => y⁻¹) M := continuousAt_inv₀ hM.ne'
    simpa using ((h1.mul h1).neg.div_const 2)
  have hlim : Tendsto (fun y : ℝ => -(y⁻¹ * y⁻¹) / 2) atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))).neg.div_const 2
    simpa using h
  have h := integral_Ioi_of_hasDerivAt_of_nonneg (a := M)
    (g := fun y : ℝ => -(y⁻¹ * y⁻¹) / 2) (g' := fun y : ℝ => y⁻¹ ^ 3)
    hcont hderiv hpos hlim
  rw [h]
  field_simp
  ring

theorem continuum_tail {M : ℝ} (hM : 0 < M) :
    ∫ k in {k : Mom | M < ‖k‖}, ‖k‖⁻¹ ^ 6 = π ^ 2 / M ^ 2 := by
  have h := radial_Ioi hM (fun y => y⁻¹ ^ 6)
  rw [h]
  have e : ∀ y : ℝ, y ^ 3 * y⁻¹ ^ 6 = y⁻¹ ^ 3 := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    rw [show y ^ 3 * y⁻¹ ^ 6 = (y * y⁻¹) ^ 3 * y⁻¹ ^ 3 by ring, mul_inv_cancel₀ hy,
      one_pow, one_mul]
  simp_rw [e]
  rw [integral_Ioi_inv_cube hM]
  ring

lemma symbol_zone_lower' {a : ℝ} (ha : 0 < a) {k : Mom}
    (hk : Zone (fun i => a * k i)) :
    ‖k‖ ^ 2 / π ^ 2 ≤ symbol a (fun i => k i) := by
  have h := symbol_zone_lower ha hk
  have hk6 : kappa / 6 = 1 / π ^ 2 := by unfold kappa; ring
  rw [hk6, sq4_norm] at h
  simpa [div_eq_mul_inv, mul_comm] using h

theorem zone_finite {a μ : ℝ} (ha : 0 < a) (hμ : 0 < μ) (hμM : μ ≤ Real.sqrt 6 / a) :
    |(∫ k in zoneSet a ∩ {k : Mom | μ < ‖k‖}, finKernel a k) - π ^ 2 * μ⁻¹ ^ 2| ≤
      4 * π ^ 2 * a ^ 2 * Real.log (Real.sqrt 6 / (a * μ)) + π ^ 8 * a ^ 2 / 6 +
        π ^ 2 * a ^ 2 / 6 := by
  set M : ℝ := Real.sqrt 6 / a with hMdef
  have hM : 0 < M := by rw [hMdef]; positivity
  have hμM' : μ ≤ M := by rwa [hMdef] at hμM
  have hMsq : M ^ 2 = 6 / a ^ 2 := by
    rw [hMdef, div_pow, Real.sq_sqrt (by norm_num)]
  have hMa : a ^ 2 * M ^ 2 ≤ 6 := by
    rw [hMsq]
    have : a ^ 2 * (6 / a ^ 2) = 6 := by field_simp
    linarith
  let S : Set Mom := shell μ M
  let O : Set Mom := zoneSet a ∩ {k : Mom | M < ‖k‖}
  let Oge : Set Mom := (zoneSet a ∩ {k : Mom | μ < ‖k‖}) ∩ {k : Mom | M ≤ ‖k‖}
  let R : Set Mom := zoneSet a ∩ {k : Mom | μ < ‖k‖}
  have hSmeas : MeasurableSet S := measurable_norm measurableSet_Ioo
  have hOge_meas : MeasurableSet Oge :=
    ((measurableSet_zoneSet a).inter (measurable_norm measurableSet_Ioi)).inter
      (measurableSet_le (measurable_const : Measurable fun _ : Mom => M) measurable_norm)
  have hSsubR : S ⊆ R := by
    intro k hk
    have hk' : μ < ‖k‖ ∧ ‖k‖ < M := by simpa [S, shell] using hk
    have hball : a ^ 2 * ‖k‖ ^ 2 ≤ 6 := by
      have hkM : ‖k‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg k) hk'.2.le 2
      have : a ^ 2 * ‖k‖ ^ 2 ≤ a ^ 2 * M ^ 2 :=
        mul_le_mul_of_nonneg_left hkM (sq_nonneg a)
      linarith
    exact ⟨ball_sub_zone ha hball, hk'.1⟩
  have hOgesubR : Oge ⊆ R := by
    intro k hk
    exact ⟨hk.1.1, hk.1.2⟩
  have hR : R = S ∪ Oge := by
    ext k
    constructor
    · intro hk
      have hk' : k ∈ zoneSet a ∧ μ < ‖k‖ := hk
      by_cases hlt : ‖k‖ < M
      · exact Or.inl (by simp [S, shell, hk'.2, hlt])
      · exact Or.inr (by simp [Oge, hk'.1, hk'.2, le_of_not_gt hlt])
    · intro hk
      rcases hk with hk | hk
      · exact hSsubR hk
      · exact hOgesubR hk
  have hdisj : Disjoint S Oge := by
    rw [Set.disjoint_left]
    intro k hkS hkO
    have hkS' : μ < ‖k‖ ∧ ‖k‖ < M := by simpa [S, shell] using hkS
    have h1 : ‖k‖ < M := hkS'.2
    have h2 : M ≤ ‖k‖ := hkO.2
    linarith
  have hlm : Measurable fun k : Mom => finKernel a k := by
    have hsc : Continuous fun k : Mom => symbol a (fun i => k i) := by
      unfold symbol rk; fun_prop
    unfold finKernel
    exact measurable_const.div (hsc.measurable.pow_const 3)
  have hSfin : volume S < ⊤ := by
    have hsub : S ⊆ ball 0 M := by
      intro k hk
      rw [mem_ball_zero_iff]
      have hk' : μ < ‖k‖ ∧ ‖k‖ < M := by simpa [S, shell] using hk
      exact hk'.2
    exact (measure_mono hsub).trans_lt measure_ball_lt_top
  have hfinS : IntegrableOn (fun k : Mom => finKernel a k) S := by
    refine IntegrableOn.of_bound hSfin hlm.aestronglyMeasurable (8 / μ ^ 6) ?_
    refine (ae_restrict_iff' hSmeas).2 (Filter.Eventually.of_forall fun k hk => ?_)
    have hk' : μ < ‖k‖ ∧ ‖k‖ < M := by simpa [S, shell] using hk
    have hkM : ‖k‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg k) hk'.2.le 2
    have hball : a ^ 2 * sq4 (fun i => k i) ≤ 6 := by
      rw [sq4_norm]
      have : a ^ 2 * ‖k‖ ^ 2 ≤ a ^ 2 * M ^ 2 :=
        mul_le_mul_of_nonneg_left hkM (sq_nonneg a)
      linarith
    have hs := half_le_symbol ha hball
    rw [sq4_norm] at hs
    have hbase : μ ^ 2 / 2 ≤ symbol a (fun i => k i) := by
      have hμ2 : μ ^ 2 ≤ ‖k‖ ^ 2 := by nlinarith [hk'.1, norm_nonneg k]
      linarith
    have hbase0 : 0 < μ ^ 2 / 2 := by positivity
    have hs0 : 0 < symbol a (fun i => k i) := hbase0.trans_le hbase
    have hcube : (μ ^ 2 / 2) ^ 3 ≤ symbol a (fun i => k i) ^ 3 :=
      pow_le_pow_left₀ hbase0.le hbase 3
    have hle : finKernel a k ≤ 1 / (μ ^ 2 / 2) ^ 3 := by
      calc finKernel a k = 1 / symbol a (fun i => k i) ^ 3 := rfl
        _ ≤ 1 / (μ ^ 2 / 2) ^ 3 := one_div_le_one_div_of_le (by positivity) hcube
    have he : 1 / (μ ^ 2 / 2) ^ 3 = 8 / μ ^ 6 := by field_simp [hμ.ne']; ring
    have hf0 : 0 ≤ finKernel a k := by
      unfold finKernel
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hf0]
    rw [he] at hle
    exact hle
  have hOgefin : volume Oge < ⊤ := by
    have hsub : Oge ⊆ ball 0 (4 * π / a) := by
      intro k hk
      rw [mem_ball_zero_iff]
      have hnorm : ‖k‖ ≤ 2 * π / a := zone_sub_ball ha hk.1.1
      have h12 : 2 * π / a < 4 * π / a := by
        rw [div_lt_div_iff_of_pos_right ha]
        nlinarith [pi_pos]
      exact hnorm.trans_lt h12
    exact (measure_mono hsub).trans_lt measure_ball_lt_top
  have hfinOge : IntegrableOn (fun k : Mom => finKernel a k) Oge := by
    refine IntegrableOn.of_bound hOgefin hlm.aestronglyMeasurable (π ^ 6 * M⁻¹ ^ 6) ?_
    refine (ae_restrict_iff' hOge_meas).2 (Filter.Eventually.of_forall fun k hk => ?_)
    have hs := symbol_zone_lower' ha hk.1.1
    have hkn : 0 < ‖k‖ := lt_of_lt_of_le hM hk.2
    have hbase : ‖k‖ ^ 2 / π ^ 2 ≤ symbol a (fun i => k i) := hs
    have hbase0 : 0 < ‖k‖ ^ 2 / π ^ 2 := by positivity
    have hcube : (‖k‖ ^ 2 / π ^ 2) ^ 3 ≤ symbol a (fun i => k i) ^ 3 :=
      pow_le_pow_left₀ hbase0.le hbase 3
    have hle : finKernel a k ≤ π ^ 6 * ‖k‖⁻¹ ^ 6 := by
      calc finKernel a k = 1 / symbol a (fun i => k i) ^ 3 := rfl
        _ ≤ 1 / (‖k‖ ^ 2 / π ^ 2) ^ 3 := one_div_le_one_div_of_le (by positivity) hcube
        _ = π ^ 6 * ‖k‖⁻¹ ^ 6 := by field_simp [hkn.ne']
    have hinv : ‖k‖⁻¹ ^ 6 ≤ M⁻¹ ^ 6 := by
      have h1 : ‖k‖⁻¹ ≤ M⁻¹ := inv_anti₀ hM hk.2
      exact pow_le_pow_left₀ (by positivity) h1 6
    have hf0 : 0 ≤ finKernel a k := by
      unfold finKernel
      have := hbase0.trans_le hbase
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hf0]
    exact hle.trans (mul_le_mul_of_nonneg_left hinv (by positivity))
  have hsplit : (∫ k in R, finKernel a k) =
      (∫ k in S, finKernel a k) + (∫ k in Oge, finKernel a k) := by
    rw [hR, Measure.restrict_union hdisj hOge_meas]
    exact integral_add_measure (by simpa [IntegrableOn] using hfinS)
      (by simpa [IntegrableOn] using hfinOge)
  have hsphere : volume (sphere (0 : Mom) M) = 0 := Measure.addHaar_sphere volume 0 M
  have hOge_eqO : Oge =ᵐ[volume] O := by
    rw [ae_eq_set]
    constructor
    · apply measure_mono_null _ hsphere
      intro k hk
      have hk1 : k ∈ Oge := hk.1
      have hk2 : k ∉ O := hk.2
      have hzone : k ∈ zoneSet a := hk1.1.1
      have hMk : M ≤ ‖k‖ := hk1.2
      have hnot : ¬ M < ‖k‖ := by
        intro hlt
        exact hk2 ⟨hzone, hlt⟩
      have heq : ‖k‖ = M := le_antisymm (le_of_not_gt hnot) hMk
      simpa [mem_sphere_iff_norm] using heq
    · have hempty : O \ Oge = ∅ := by
        apply Set.not_nonempty_iff_eq_empty.1
        rintro ⟨k, hk⟩
        have hzone : k ∈ zoneSet a := hk.1.1
        have hMk : M < ‖k‖ := hk.1.2
        have hμk : μ < ‖k‖ := lt_of_le_of_lt hμM' hMk
        exact hk.2 ⟨⟨hzone, hμk⟩, le_of_lt hMk⟩
      rw [hempty]
      simp
  have hOint : ∫ k in Oge, finKernel a k = ∫ k in O, finKernel a k := by
    rw [Measure.restrict_congr_set hOge_eqO]
  have hSbound := shell_finite ha hμ hμM' hMa
  have hObound := (outer_zone_bound ha).2
  have hMsq_inv : M⁻¹ ^ 2 = a ^ 2 / 6 := by
    have hMne : M ≠ 0 := hM.ne'
    rw [show M⁻¹ ^ 2 = (M ^ 2)⁻¹ by rw [inv_pow]]
    rw [hMsq]
    field_simp
  have hlog : Real.log (M / μ) = Real.log (Real.sqrt 6 / (a * μ)) := by
    rw [hMdef]
    congr 1
    field_simp
  have hπM : π ^ 2 * M⁻¹ ^ 2 = π ^ 2 * a ^ 2 / 6 := by
    rw [hMsq_inv]
    ring
  have hshell : |(∫ k in S, finKernel a k) - π ^ 2 * (μ⁻¹ ^ 2 - M⁻¹ ^ 2)| ≤
      4 * π ^ 2 * a ^ 2 * Real.log (M / μ) := by
    have h := hSbound
    rw [show 2 * a ^ 2 * (2 * π ^ 2 * Real.log (M / μ)) =
        4 * π ^ 2 * a ^ 2 * Real.log (M / μ) by ring] at h
    simpa [S] using h
  have htarget : π ^ 2 * μ⁻¹ ^ 2 = π ^ 2 * (μ⁻¹ ^ 2 - M⁻¹ ^ 2) + π ^ 2 * M⁻¹ ^ 2 := by ring
  have hOabs : |(∫ k in O, finKernel a k) - π ^ 2 * M⁻¹ ^ 2| ≤
      π ^ 8 * a ^ 2 / 6 + π ^ 2 * a ^ 2 / 6 := by
    have hnon : 0 ≤ ∫ k in O, finKernel a k := (outer_zone_bound ha).1
    have hub : ∫ k in O, finKernel a k ≤ π ^ 8 * a ^ 2 / 6 := hObound
    have hπ : π ^ 2 * M⁻¹ ^ 2 = π ^ 2 * a ^ 2 / 6 := hπM
    have hpi_non : 0 ≤ π ^ 2 * a ^ 2 / 6 := by positivity
    rw [hπ]
    rw [abs_le]
    constructor <;> nlinarith
  have hdiff : (∫ k in R, finKernel a k) - π ^ 2 * μ⁻¹ ^ 2 =
      ((∫ k in S, finKernel a k) - π ^ 2 * (μ⁻¹ ^ 2 - M⁻¹ ^ 2)) +
        ((∫ k in O, finKernel a k) - π ^ 2 * M⁻¹ ^ 2) := by
    rw [hsplit, hOint]
    ring
  rw [hdiff]
  calc |((∫ k in S, finKernel a k) - π ^ 2 * (μ⁻¹ ^ 2 - M⁻¹ ^ 2)) +
        ((∫ k in O, finKernel a k) - π ^ 2 * M⁻¹ ^ 2)| ≤
      |(∫ k in S, finKernel a k) - π ^ 2 * (μ⁻¹ ^ 2 - M⁻¹ ^ 2)| +
        |(∫ k in O, finKernel a k) - π ^ 2 * M⁻¹ ^ 2| := abs_add_le _ _
    _ ≤ 4 * π ^ 2 * a ^ 2 * Real.log (M / μ) +
        (π ^ 8 * a ^ 2 / 6 + π ^ 2 * a ^ 2 / 6) := add_le_add hshell hOabs
    _ = 4 * π ^ 2 * a ^ 2 * Real.log (Real.sqrt 6 / (a * μ)) +
        π ^ 8 * a ^ 2 / 6 + π ^ 2 * a ^ 2 / 6 := by rw [hlog]; ring


end PMAction.FiniteKernel
