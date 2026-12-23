import E8Action.FiniteKernel

/-!
# The massive one-loop master kernel on the D₄ substrate

The substrate's one-loop vertex is a zone sum of a product of substrate propagators
`1/(symbol + mass²)`. A product of positive reciprocals is an average of one combined reciprocal
(`feynman_two`, a theorem about positive numbers, so it applies to the substrate's own values; the
weights coincide with what the continuum calls Feynman parameters). After that rewriting and the
shift (`ShiftedKernel`), the finite term is one master integral, `∫ d⁴ℓ / (ℓ² + Δ)³ = π²/(2Δ)`,
with `Δ > 0` set by the masses and the weights (the `1/(2D)` term of
`ParticleTransitions.RadiativeDiagrams.vertexKernel`, the continuum reference). This module
shows that the substrate's kernel gives the same master integral, with an explicit bound on the
spacing's contribution.

* `feynman_two`: `∫₀¹ dx / (xA + (1 − x)B)² = 1/(AB)` for any `A, B > 0`. The combination is
  algebraic: it needs no quadratic form, so it holds for the substrate's own propagator values.
* `mass_gap`: for `a²|k|² ≤ 6` and `Δ ≥ 0`,
  `|1/(symbol + Δ)³ − 1/(|k|² + Δ)³| ≤ 2a²/(|k|² + Δ)²`. At `Δ = 0` this is
  `FiniteKernel.finite_kernel_gap`.
* `shell_master`: the continuum ball `∫_{|k|<M} (|k|² + Δ)⁻³` in closed form (`master`); it tends to
  `π²/(2Δ)`.
* `shell_massive`: for `a²M² ≤ 6`, the substrate's ball is `master Δ M` up to
  `2a²π² (ln((M² + Δ)/Δ) + Δ/(M² + Δ) − 1)`.
* `zone_massive`: over the whole D₄ zone, the substrate's master integral is `π²/(2Δ)` up to
  `2a²π² ln((6/a² + Δ)/Δ) + π⁸a²/6 + π²a²/6`.

Read at `Δ ~ m²`: the gap relative to `π²/(2Δ)` is `O((am)² ln(1/(am)))`. Unlike
`FiniteKernel.zone_finite`, no infrared cut `μ` is needed: the mass closes the kernel at `k = 0`.
The momentum shift that completes the square (`ℓ = k + x p`) is a continuum step; on the substrate
the shifted symbol differs from the continuum's by the same `symbol_gap`, and that step is open
(SCOPE, Field limits and polarization).
-/

noncomputable section
namespace E8Action.MassiveKernel
open Real MeasureTheory Metric Set E8Action.LeadingLog E8Action.FiniteKernel E8Action.ZoneBound

/-! ## Feynman combination -/

/-- **Feynman combination is algebraic.** For any positive `A` and `B`,
`∫₀¹ dx / (xA + (1 − x)B)² = 1/(AB)`. -/
theorem feynman_two {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∫ x in (0 : ℝ)..1, 1 / (x * A + (1 - x) * B) ^ 2 = 1 / (A * B) := by
  have hD : ∀ x ∈ uIcc (0 : ℝ) 1, 0 < x * A + (1 - x) * B := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have hm : 0 < min A B := lt_min hA hB
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left A B) hx.1,
      mul_le_mul_of_nonneg_left (min_le_right A B) (sub_nonneg.2 hx.2)]
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => y / (B * (y * A + (1 - y) * B)))
        (1 / (x * A + (1 - x) * B) ^ 2) x := by
    intro x hx
    have hDx := hD x hx
    have hlin : HasDerivAt (fun y : ℝ => y * A + (1 - y) * B) (1 * A + (0 - 1) * B) x :=
      ((hasDerivAt_id' x).mul_const A).add
        (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).mul_const B)
    have hne : B * (x * A + (1 - x) * B) ≠ 0 := (mul_pos hB hDx).ne'
    have h := (hasDerivAt_id' x).div (hlin.const_mul B) hne
    have := hDx.ne'
    have := hB.ne'
    convert h using 1
    field_simp
    ring
  have hc : ContinuousOn (fun x : ℝ => 1 / (x * A + (1 - x) * B) ^ 2) (uIcc 0 1) :=
    continuousOn_const.div
      (by fun_prop : Continuous fun x : ℝ => (x * A + (1 - x) * B) ^ 2).continuousOn
      (fun x hx => (pow_pos (hD x hx) 2).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  have := hA.ne'
  have := hB.ne'
  field_simp
  ring

/-! ## The pointwise gap -/

lemma symbol_nonneg (a : ℝ) (w : Fin 4 → ℝ) : 0 ≤ symbol a w := by
  unfold symbol
  exact div_nonneg (Finset.sum_nonneg fun r _ => by linarith [Real.cos_le_one (a * rk r w)])
    (by positivity)

/-- **The massive kernel's gap.** For `a²|k|² ≤ 6` and `Δ ≥ 0`,
`|1/(symbol + Δ)³ − 1/(|k|² + Δ)³| ≤ 2a²/(|k|² + Δ)²`. -/
theorem mass_gap {a Δ : ℝ} (ha : 0 < a) (hΔ : 0 ≤ Δ) {w : Fin 4 → ℝ} (hw0 : 0 < sq4 w)
    (hw : a ^ 2 * sq4 w ≤ 6) :
    |1 / (symbol a w + Δ) ^ 3 - 1 / (sq4 w + Δ) ^ 3| ≤ 2 * a ^ 2 / (sq4 w + Δ) ^ 2 := by
  have hs := half_le_symbol ha hw
  have hsq := symbol_le ha w
  have hg := (symbol_gap ha w).2
  set s := symbol a w
  set q := sq4 w
  have hApos : 0 < s + Δ := by linarith
  have hBpos : 0 < q + Δ := by linarith
  have hAB : s + Δ ≤ q + Δ := by linarith
  have hA2 : (q + Δ) / 2 ≤ s + Δ := by linarith
  have hqB : q ≤ q + Δ := by linarith
  have hnn : 0 ≤ 1 / (s + Δ) ^ 3 - 1 / (q + Δ) ^ 3 := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (pow_pos hApos 3) (pow_le_pow_left₀ hApos.le hAB 3)
  rw [abs_of_nonneg hnn, div_sub_div _ _ (pow_pos hApos 3).ne' (pow_pos hBpos 3).ne',
    div_le_div_iff₀ (mul_pos (pow_pos hApos 3) (pow_pos hBpos 3)) (pow_pos hBpos 2)]
  have hb : (q + Δ) ^ 2 + (q + Δ) * (s + Δ) + (s + Δ) ^ 2 ≤ 3 * (q + Δ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hAB hBpos.le, mul_le_mul_of_nonneg_left hAB hApos.le]
  have hq2 : q ^ 2 ≤ (q + Δ) ^ 2 := pow_le_pow_left₀ hw0.le hqB 2
  have hdiff : (q + Δ) - (s + Δ) ≤ a ^ 2 / 12 * (q + Δ) ^ 2 := by
    have : a ^ 2 / 12 * q ^ 2 ≤ a ^ 2 / 12 * (q + Δ) ^ 2 :=
      mul_le_mul_of_nonneg_left hq2 (by positivity)
    linarith
  have h1 : ((q + Δ) - (s + Δ)) * ((q + Δ) ^ 2 + (q + Δ) * (s + Δ) + (s + Δ) ^ 2) ≤
      a ^ 2 / 12 * (q + Δ) ^ 2 * (3 * (q + Δ) ^ 2) :=
    mul_le_mul hdiff hb (by nlinarith [mul_pos hApos hBpos]) (by positivity)
  have h2 : ((q + Δ) / 2) ^ 3 ≤ (s + Δ) ^ 3 := pow_le_pow_left₀ (by linarith) hA2 3
  calc (1 * (q + Δ) ^ 3 - (s + Δ) ^ 3 * 1) * (q + Δ) ^ 2
      = (((q + Δ) - (s + Δ)) * ((q + Δ) ^ 2 + (q + Δ) * (s + Δ) + (s + Δ) ^ 2)) *
          (q + Δ) ^ 2 := by ring
    _ ≤ (a ^ 2 / 12 * (q + Δ) ^ 2 * (3 * (q + Δ) ^ 2)) * (q + Δ) ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = 2 * a ^ 2 * (((q + Δ) / 2) ^ 3 * (q + Δ) ^ 3) := by ring
    _ ≤ 2 * a ^ 2 * ((s + Δ) ^ 3 * (q + Δ) ^ 3) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h2 (pow_pos hBpos 3).le) (by positivity)

/-! ## The continuum ball -/

/-- The substrate's massive master kernel `1/(symbol + Δ)³`. -/
def massKernel (a Δ : ℝ) (k : Mom) : ℝ := 1 / (symbol a (fun i => k i) + Δ) ^ 3

/-- The continuum ball `∫_{|k|<M} (|k|² + Δ)⁻³` in closed form. -/
def master (Δ M : ℝ) : ℝ :=
  π ^ 2 * (1 / (2 * Δ) - 1 / (M ^ 2 + Δ) + Δ / (2 * (M ^ 2 + Δ) ^ 2))

lemma massKernel_nonneg {a Δ : ℝ} (hΔ : 0 < Δ) (k : Mom) : 0 ≤ massKernel a Δ k := by
  have := symbol_nonneg a (fun i => k i)
  unfold massKernel
  exact div_nonneg zero_le_one (pow_pos (by linarith) 3).le

lemma massKernel_le {a Δ : ℝ} (hΔ : 0 < Δ) (k : Mom) : massKernel a Δ k ≤ 1 / Δ ^ 3 := by
  have := symbol_nonneg a (fun i => k i)
  unfold massKernel
  exact one_div_le_one_div_of_le (pow_pos hΔ 3) (pow_le_pow_left₀ hΔ.le (by linarith) 3)

lemma massKernel_measurable (a Δ : ℝ) : Measurable fun k : Mom => massKernel a Δ k := by
  have hsc : Continuous fun k : Mom => symbol a (fun i => k i) := by
    unfold symbol rk; fun_prop
  unfold massKernel
  exact measurable_const.div
    ((hsc.add continuous_const : Continuous fun k : Mom => symbol a (fun i => k i) + Δ).measurable.pow_const 3)

/-- **The continuum master ball.** `∫_{|k|<M} (|k|² + Δ)⁻³ = master Δ M`. -/
theorem shell_master {Δ M : ℝ} (hΔ : 0 < Δ) (hM : 0 ≤ M) :
    ∫ k in shell 0 M, 1 / (‖k‖ ^ 2 + Δ) ^ 3 = master Δ M := by
  have h : ∫ k in shell 0 M, 1 / (‖k‖ ^ 2 + Δ) ^ 3 =
      2 * π ^ 2 * ∫ y in Ioo 0 M, y ^ 3 * (1 / (y ^ 2 + Δ) ^ 3) :=
    shell_radial (fun y => 1 / (y ^ 2 + Δ) ^ 3) le_rfl
  have hpos : ∀ y : ℝ, 0 < y ^ 2 + Δ := fun y => by positivity
  have hd : ∀ x ∈ uIcc (0 : ℝ) M,
      HasDerivAt (fun y : ℝ => (-(y ^ 2 + Δ)⁻¹ + Δ / 2 * ((y ^ 2 + Δ)⁻¹ * (y ^ 2 + Δ)⁻¹)) / 2)
        (x ^ 3 * (1 / (x ^ 2 + Δ) ^ 3)) x := by
    intro x _
    have hu := (hasDerivAt_pow 2 x).add_const Δ
    have hi := hu.inv (hpos x).ne'
    have h := ((hi.neg).add ((hi.mul hi).const_mul (Δ / 2))).div_const 2
    convert h using 1
    have := (hpos x).ne'
    simp only [Pi.inv_apply]
    field_simp
    ring
  have hc : Continuous fun y : ℝ => y ^ 3 * (1 / (y ^ 2 + Δ) ^ 3) :=
    (continuous_pow 3).mul (continuous_const.div (by fun_prop)
      (fun y => (pow_pos (hpos y) 3).ne'))
  rw [h, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hM,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 M)]
  have := (hpos M).ne'
  have := hΔ.ne'
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  unfold master
  field_simp
  ring

/-- The error kernel's ball: `∫_{|k|<M} 2a²/(|k|² + Δ)² = 2a²π² (ln((M² + Δ)/Δ) + Δ/(M² + Δ) − 1)`. -/
theorem shell_mass_error {a Δ M : ℝ} (hΔ : 0 < Δ) (hM : 0 ≤ M) :
    ∫ k in shell 0 M, 2 * a ^ 2 / (‖k‖ ^ 2 + Δ) ^ 2 =
      2 * a ^ 2 * π ^ 2 * (Real.log (M ^ 2 + Δ) - Real.log Δ + Δ / (M ^ 2 + Δ) - 1) := by
  have h : ∫ k in shell 0 M, 2 * a ^ 2 / (‖k‖ ^ 2 + Δ) ^ 2 =
      2 * π ^ 2 * ∫ y in Ioo 0 M, y ^ 3 * (2 * a ^ 2 / (y ^ 2 + Δ) ^ 2) :=
    shell_radial (fun y => 2 * a ^ 2 / (y ^ 2 + Δ) ^ 2) le_rfl
  have hpos : ∀ y : ℝ, 0 < y ^ 2 + Δ := fun y => by positivity
  have hd : ∀ x ∈ uIcc (0 : ℝ) M,
      HasDerivAt (fun y : ℝ => a ^ 2 * (Real.log (y ^ 2 + Δ) + Δ * (y ^ 2 + Δ)⁻¹))
        (x ^ 3 * (2 * a ^ 2 / (x ^ 2 + Δ) ^ 2)) x := by
    intro x _
    have hu := (hasDerivAt_pow 2 x).add_const Δ
    have h := ((hu.log (hpos x).ne').add ((hu.inv (hpos x).ne').const_mul Δ)).const_mul (a ^ 2)
    convert h using 1
    have := (hpos x).ne'
    field_simp
    ring
  have hc : Continuous fun y : ℝ => y ^ 3 * (2 * a ^ 2 / (y ^ 2 + Δ) ^ 2) :=
    (continuous_pow 3).mul (continuous_const.div (by fun_prop)
      (fun y => (pow_pos (hpos y) 2).ne'))
  rw [h, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hM,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 M)]
  have := (hpos M).ne'
  have := hΔ.ne'
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  field_simp
  ring

/-- **The substrate's master ball.** For `a²M² ≤ 6`, the ball integral of the substrate's
massive kernel is `master Δ M` up to `2a²π² (ln((M² + Δ)/Δ) + Δ/(M² + Δ) − 1)`. -/
theorem shell_massive {a Δ M : ℝ} (ha : 0 < a) (hΔ : 0 < Δ) (hM : 0 ≤ M)
    (hMa : a ^ 2 * M ^ 2 ≤ 6) :
    |(∫ k in shell 0 M, massKernel a Δ k) - master Δ M| ≤
      2 * a ^ 2 * π ^ 2 * (Real.log (M ^ 2 + Δ) - Real.log Δ + Δ / (M ^ 2 + Δ) - 1) := by
  have hS : MeasurableSet (shell 0 M) := measurable_norm measurableSet_Ioo
  have hmem : ∀ k ∈ shell 0 M, 0 < ‖k‖ ∧ ‖k‖ < M := fun k hk => hk
  have hsub : shell 0 M ⊆ ball (0 : Mom) M := fun k hk => mem_ball_zero_iff.2 (hmem k hk).2
  have hfin : volume (shell 0 M) < ⊤ := (measure_mono hsub).trans_lt measure_ball_lt_top
  have hq : ∀ k : Mom, sq4 (fun i => k i) = ‖k‖ ^ 2 :=
    fun k => (EuclideanSpace.real_norm_sq_eq k).symm
  have hpos : ∀ k : Mom, 0 < ‖k‖ ^ 2 + Δ := fun k => by positivity
  have hpt : ∀ k ∈ shell 0 M,
      ‖massKernel a Δ k - 1 / (‖k‖ ^ 2 + Δ) ^ 3‖ ≤ 2 * a ^ 2 / (‖k‖ ^ 2 + Δ) ^ 2 := by
    intro k hk
    obtain ⟨h1, h2⟩ := hmem k hk
    have hq0 : 0 < sq4 (fun i => k i) := by rw [hq]; positivity
    have hqa : a ^ 2 * sq4 (fun i => k i) ≤ 6 := by
      rw [hq]
      have : ‖k‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h1.le h2.le 2
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg a)]
    have h := mass_gap ha hΔ.le hq0 hqa
    rw [hq] at h
    rw [Real.norm_eq_abs]
    exact h
  have hcm : Measurable fun k : Mom => 1 / (‖k‖ ^ 2 + Δ) ^ 3 :=
    measurable_const.div ((by fun_prop : Continuous fun k : Mom => ‖k‖ ^ 2 + Δ).measurable.pow_const 3)
  have hbm : Measurable fun k : Mom => 2 * a ^ 2 / (‖k‖ ^ 2 + Δ) ^ 2 :=
    measurable_const.div ((by fun_prop : Continuous fun k : Mom => ‖k‖ ^ 2 + Δ).measurable.pow_const 2)
  have hcb : ∀ k : Mom, 1 / (‖k‖ ^ 2 + Δ) ^ 3 ≤ 1 / Δ ^ 3 := fun k =>
    one_div_le_one_div_of_le (pow_pos hΔ 3)
      (pow_le_pow_left₀ hΔ.le (by nlinarith [sq_nonneg ‖k‖]) 3)
  have heb : ∀ k : Mom, 2 * a ^ 2 / (‖k‖ ^ 2 + Δ) ^ 2 ≤ 2 * a ^ 2 / Δ ^ 2 := fun k =>
    div_le_div_of_nonneg_left (by positivity) (pow_pos hΔ 2)
      (pow_le_pow_left₀ hΔ.le (by nlinarith [sq_nonneg ‖k‖]) 2)
  have hcont : IntegrableOn (fun k : Mom => 1 / (‖k‖ ^ 2 + Δ) ^ 3) (shell 0 M) :=
    IntegrableOn.of_bound hfin hcm.aestronglyMeasurable (1 / Δ ^ 3)
      ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall fun k _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_one (pow_pos (hpos k) 3).le)]
        exact hcb k))
  have hbnd : IntegrableOn (fun k : Mom => 2 * a ^ 2 / (‖k‖ ^ 2 + Δ) ^ 2) (shell 0 M) :=
    IntegrableOn.of_bound hfin hbm.aestronglyMeasurable (2 * a ^ 2 / Δ ^ 2)
      ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall fun k _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (pow_pos (hpos k) 2).le)]
        exact heb k))
  have hlat : IntegrableOn (fun k : Mom => massKernel a Δ k) (shell 0 M) :=
    IntegrableOn.of_bound hfin (massKernel_measurable a Δ).aestronglyMeasurable (1 / Δ ^ 3)
      ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall fun k _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (massKernel_nonneg hΔ k)]
        exact massKernel_le hΔ k))
  rw [← shell_master hΔ hM, ← integral_sub hlat hcont, ← shell_mass_error hΔ hM,
    ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hbnd ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall hpt))

/-! ## The whole zone -/

/-- **The substrate's master integral.** Over the whole D₄ zone, the substrate's massive kernel
integrates to the continuum's `π²/(2Δ)` up to `2a²π² ln((6/a² + Δ)/Δ) + π⁸a²/6 + π²a²/6`. -/
theorem zone_massive {a Δ : ℝ} (ha : 0 < a) (hΔ : 0 < Δ) :
    |(∫ k in zoneSet a ∩ {k : Mom | 0 < ‖k‖}, massKernel a Δ k) - π ^ 2 / (2 * Δ)| ≤
      2 * a ^ 2 * π ^ 2 * (Real.log (6 / a ^ 2 + Δ) - Real.log Δ) + π ^ 8 * a ^ 2 / 6 +
        π ^ 2 * a ^ 2 / 6 := by
  have := ha.ne'
  set M : ℝ := Real.sqrt 6 / a with hMdef
  have hM : 0 < M := by rw [hMdef]; positivity
  have hMsq : M ^ 2 = 6 / a ^ 2 := by
    rw [hMdef, div_pow, Real.sq_sqrt (by norm_num)]
  have hMa : a ^ 2 * M ^ 2 ≤ 6 := by
    rw [hMsq]
    have : a ^ 2 * (6 / a ^ 2) = 6 := by field_simp
    linarith
  let S : Set Mom := shell 0 M
  let O : Set Mom := zoneSet a ∩ {k : Mom | M < ‖k‖}
  let Oge : Set Mom := (zoneSet a ∩ {k : Mom | 0 < ‖k‖}) ∩ {k : Mom | M ≤ ‖k‖}
  let R : Set Mom := zoneSet a ∩ {k : Mom | 0 < ‖k‖}
  have hSmeas : MeasurableSet S := measurable_norm measurableSet_Ioo
  have hOmeas : MeasurableSet O :=
    (measurableSet_zoneSet a).inter (measurable_norm measurableSet_Ioi)
  have hOge_meas : MeasurableSet Oge :=
    ((measurableSet_zoneSet a).inter (measurable_norm measurableSet_Ioi)).inter
      (measurableSet_le (measurable_const : Measurable fun _ : Mom => M) measurable_norm)
  have hSsubR : S ⊆ R := by
    intro k hk
    have hk' : 0 < ‖k‖ ∧ ‖k‖ < M := hk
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
      have hk' : k ∈ zoneSet a ∧ 0 < ‖k‖ := hk
      by_cases hlt : ‖k‖ < M
      · exact Or.inl (show ‖k‖ ∈ Ioo 0 M from ⟨hk'.2, hlt⟩)
      · exact Or.inr ⟨⟨hk'.1, hk'.2⟩, le_of_not_gt hlt⟩
    · intro hk
      rcases hk with hk | hk
      · exact hSsubR hk
      · exact hOgesubR hk
  have hdisj : Disjoint S Oge := by
    rw [Set.disjoint_left]
    intro k hkS hkO
    have hkS' : 0 < ‖k‖ ∧ ‖k‖ < M := hkS
    have h1 : ‖k‖ < M := hkS'.2
    have h2 : M ≤ ‖k‖ := hkO.2
    linarith
  have hbig : ∀ T : Set Mom, T ⊆ ball (0 : Mom) (4 * π / a) → MeasurableSet T →
      IntegrableOn (fun k : Mom => massKernel a Δ k) T := by
    intro T hT hTm
    exact IntegrableOn.of_bound ((measure_mono hT).trans_lt measure_ball_lt_top)
      (massKernel_measurable a Δ).aestronglyMeasurable (1 / Δ ^ 3)
      ((ae_restrict_iff' hTm).2 (Filter.Eventually.of_forall fun k _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (massKernel_nonneg hΔ k)]
        exact massKernel_le hΔ k))
  have hzone_ball : ∀ k ∈ zoneSet a, k ∈ ball (0 : Mom) (4 * π / a) := by
    intro k hk
    rw [mem_ball_zero_iff]
    have hnorm : ‖k‖ ≤ 2 * π / a := zone_sub_ball ha hk
    have h12 : 2 * π / a < 4 * π / a := by
      rw [div_lt_div_iff_of_pos_right ha]
      nlinarith [pi_pos]
    exact hnorm.trans_lt h12
  have hMball : M ≤ 4 * π / a := by
    have h6 : Real.sqrt 6 < 3 := by
      rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 3)]; norm_num
    rw [hMdef, div_le_div_iff_of_pos_right ha]
    nlinarith [pi_gt_three]
  have hmassS : IntegrableOn (fun k : Mom => massKernel a Δ k) S :=
    hbig S (fun k hk => by
      have hk' : 0 < ‖k‖ ∧ ‖k‖ < M := hk
      rw [mem_ball_zero_iff]
      exact hk'.2.trans_le hMball) hSmeas
  have hmassOge : IntegrableOn (fun k : Mom => massKernel a Δ k) Oge :=
    hbig Oge (fun k hk => hzone_ball k hk.1.1) hOge_meas
  have hmassO : IntegrableOn (fun k : Mom => massKernel a Δ k) O :=
    hbig O (fun k hk => hzone_ball k hk.1) hOmeas
  have hsplit : (∫ k in R, massKernel a Δ k) =
      (∫ k in S, massKernel a Δ k) + (∫ k in Oge, massKernel a Δ k) := by
    rw [hR, Measure.restrict_union hdisj hOge_meas]
    exact integral_add_measure (by simpa [IntegrableOn] using hmassS)
      (by simpa [IntegrableOn] using hmassOge)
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
        have hμk : 0 < ‖k‖ := lt_trans hM hMk
        exact hk.2 ⟨⟨hzone, hμk⟩, le_of_lt hMk⟩
      rw [hempty]
      simp
  have hOint : ∫ k in Oge, massKernel a Δ k = ∫ k in O, massKernel a Δ k := by
    rw [Measure.restrict_congr_set hOge_eqO]
  -- the outer zone: `0 ≤ massKernel ≤ finKernel` there
  have hlm : Measurable fun k : Mom => finKernel a k := by
    have hsc : Continuous fun k : Mom => symbol a (fun i => k i) := by
      unfold symbol rk; fun_prop
    unfold finKernel
    exact measurable_const.div (hsc.measurable.pow_const 3)
  have hOfin : volume O < ⊤ :=
    (measure_mono fun k hk => hzone_ball k hk.1).trans_lt measure_ball_lt_top
  have hsymO : ∀ k ∈ O, 0 < symbol a (fun i => k i) := by
    intro k hk
    have hkn : 0 < ‖k‖ := lt_trans hM hk.2
    exact lt_of_lt_of_le (by positivity) (symbol_zone_lower' ha hk.1)
  have hfinO : IntegrableOn (fun k : Mom => finKernel a k) O := by
    refine IntegrableOn.of_bound hOfin hlm.aestronglyMeasurable (π ^ 6 * M⁻¹ ^ 6) ?_
    refine (ae_restrict_iff' hOmeas).2 (Filter.Eventually.of_forall fun k hk => ?_)
    have hkn : 0 < ‖k‖ := lt_trans hM hk.2
    have hbase : ‖k‖ ^ 2 / π ^ 2 ≤ symbol a (fun i => k i) := symbol_zone_lower' ha hk.1
    have hbase0 : 0 < ‖k‖ ^ 2 / π ^ 2 := by positivity
    have hcube : (‖k‖ ^ 2 / π ^ 2) ^ 3 ≤ symbol a (fun i => k i) ^ 3 :=
      pow_le_pow_left₀ hbase0.le hbase 3
    have hle : finKernel a k ≤ π ^ 6 * ‖k‖⁻¹ ^ 6 := by
      calc finKernel a k = 1 / symbol a (fun i => k i) ^ 3 := rfl
        _ ≤ 1 / (‖k‖ ^ 2 / π ^ 2) ^ 3 := one_div_le_one_div_of_le (by positivity) hcube
        _ = π ^ 6 * ‖k‖⁻¹ ^ 6 := by field_simp [hkn.ne']
    have hinv : ‖k‖⁻¹ ^ 6 ≤ M⁻¹ ^ 6 := by
      have h1 : ‖k‖⁻¹ ≤ M⁻¹ := inv_anti₀ hM hk.2.le
      exact pow_le_pow_left₀ (by positivity) h1 6
    have hf0 : 0 ≤ finKernel a k := by
      unfold finKernel
      exact div_nonneg zero_le_one (pow_pos (hsymO k hk) 3).le
    rw [Real.norm_eq_abs, abs_of_nonneg hf0]
    exact hle.trans (mul_le_mul_of_nonneg_left hinv (by positivity))
  have hOle : ∫ k in O, massKernel a Δ k ≤ ∫ k in O, finKernel a k :=
    setIntegral_mono_on hmassO hfinO hOmeas fun k hk => by
      have hs0 := hsymO k hk
      unfold massKernel finKernel
      exact one_div_le_one_div_of_le (pow_pos hs0 3) (pow_le_pow_left₀ hs0.le (by linarith) 3)
  have hOnon : 0 ≤ ∫ k in O, massKernel a Δ k :=
    setIntegral_nonneg hOmeas fun k _ => massKernel_nonneg hΔ k
  have hObound : ∫ k in O, finKernel a k ≤ π ^ 8 * a ^ 2 / 6 := (outer_zone_bound ha).2
  -- the ball
  have hSb : |(∫ k in S, massKernel a Δ k) - master Δ M| ≤
      2 * a ^ 2 * π ^ 2 * (Real.log (M ^ 2 + Δ) - Real.log Δ + Δ / (M ^ 2 + Δ) - 1) :=
    shell_massive ha hΔ hM.le hMa
  rw [hMsq] at hSb
  have hfrac : Δ / (6 / a ^ 2 + Δ) ≤ 1 := by
    have h6 : 0 < 6 / a ^ 2 := by positivity
    exact (div_le_one (by linarith)).2 (by linarith)
  have h1 : |(∫ k in S, massKernel a Δ k) - master Δ M| ≤
      2 * a ^ 2 * π ^ 2 * (Real.log (6 / a ^ 2 + Δ) - Real.log Δ) := by
    refine hSb.trans ?_
    have hc : 0 ≤ 2 * a ^ 2 * π ^ 2 := by positivity
    nlinarith [mul_nonneg hc (sub_nonneg.2 hfrac)]
  -- the continuum tail of the master ball
  have h2 : |master Δ M - π ^ 2 / (2 * Δ)| ≤ π ^ 2 * a ^ 2 / 6 := by
    have hB : 0 < M ^ 2 + Δ := by positivity
    have := hM.ne'
    have e : master Δ M - π ^ 2 / (2 * Δ) =
        -(π ^ 2 * (2 * M ^ 2 + Δ) / (2 * (M ^ 2 + Δ) ^ 2)) := by
      unfold master
      field_simp
      ring
    have ha2 : a ^ 2 = 6 / M ^ 2 := by
      rw [hMsq]; field_simp
    rw [e, abs_neg, abs_of_nonneg (by positivity), ha2,
      div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (M ^ 2 + Δ) ^ 2)]
    have h3 : π ^ 2 * (6 / M ^ 2) / 6 * (2 * (M ^ 2 + Δ) ^ 2) =
        π ^ 2 * (2 * (M ^ 2 + Δ) ^ 2) / M ^ 2 := by
      field_simp
    rw [h3, le_div_iff₀ (by positivity)]
    have : 0 ≤ π ^ 2 * (3 * Δ * M ^ 2 + 2 * Δ ^ 2) := by positivity
    nlinarith [this]
  have hdiff : (∫ k in R, massKernel a Δ k) - π ^ 2 / (2 * Δ) =
      ((∫ k in S, massKernel a Δ k) - master Δ M) + (master Δ M - π ^ 2 / (2 * Δ)) +
        ∫ k in O, massKernel a Δ k := by
    rw [hsplit, hOint]
    ring
  rw [hdiff]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hOnon, hOle, hObound]

end E8Action.MassiveKernel
