import E8Action.ShiftedKernel

/-!
# The combined scalar kernel over the whole D₄ zone

`ShiftedKernel.shifted_gap` compares, pointwise and inside the ball, the substrate's combined
vertex denominator with the continuum's `|k + s|² + Δ` (`s = u p + v q`). This module integrates
that comparison over the whole Brillouin zone. The result: the substrate's zone integral of the
combined kernel is the continuum's `π²/(2Δ)` up to `O(a² ln(1/(a²Δ)))`, for external momenta
with positive weighted mass held fixed and shifts small against the cutoff (`20 a (|p| + |q|) ≤ 1`).

* `cos_shift`, `symbol_shift_lower`: the symbol moves by at most `3|d|/a + |d|²` under a shift
  `d` (from the link geometry: `Σ_r |r·d| ≤ 17|d|` over the 24 roots). So a leg at `k + p` with
  `k` far out in the zone keeps half of the zone bound `|k|²/π²`.
* `delta_ge`: `Δ ≥ u m₁² + v m₂² + w λ²` (convexity).
* `setIntegral_translate`, `integral_ball_shell`: translation of a set integral, and ball vs
  shell.
* `zone_shifted`: over the zone, `∫ 1/combined³` is `π²/(2Δ)` up to
  `(16a² + 64a²(|p|² + |q|²)²/Δ²) π² ln((6/a² + Δ)/Δ) + π² a²/4 + 2π⁸ a²`.

Split: the region `|k + s| < √6/a − 2(|p| + |q|)` (all three legs inside the ball: the pointwise
gap, translated, gives `MassiveKernel.shell_mass_error`; the continuum side is
`MassiveKernel.master`), and the rest of the zone (`|k| > 2/a`, where each leg's symbol is at least
`|k|²/(2π²)`, bounded by `FiniteKernel.shell_cube`). The photon's own regulator `l2` enters only
through `Δ`; an IR-finite `Δ` needs `u m₁² + v m₂² + w λ² > 0`.
-/

noncomputable section
namespace E8Action.ShiftedZone
open Real MeasureTheory Metric Set E8Action.LeadingLog E8Action.ZoneBound E8Action.FiniteKernel
  E8Action.MassiveKernel E8Action.ShiftedKernel D4Gauge

/-! ## The symbol under a shift -/

lemma cos_shift (x y : ℝ) : (1 - cos x) - y ^ 2 / 2 - |y| ≤ 1 - cos (x + y) := by
  have hc := (cos_gap y).1
  have hcy : 0 ≤ 1 - cos y := by linarith [cos_le_one y]
  have hs2 : sin y ^ 2 ≤ y ^ 2 := by
    have h := sin_sq_add_cos_sq y
    nlinarith [mul_nonneg hcy hcy]
  have hs : |sin y| ≤ |y| := sq_le_sq.mp hs2
  have h3 : -|y| ≤ sin x * sin y := by
    have : |sin x * sin y| ≤ |y| := by
      rw [abs_mul]
      calc |sin x| * |sin y| ≤ 1 * |y| :=
            mul_le_mul (abs_sin_le_one x) hs (abs_nonneg _) zero_le_one
        _ = |y| := one_mul _
    linarith [neg_abs_le (sin x * sin y)]
  rw [cos_add]
  nlinarith [mul_nonneg (by linarith [neg_one_le_cos x] : (0 : ℝ) ≤ cos x + 1) hcy]

lemma rk_add (r : Fin 4 → Fin 3) (w d : Fin 4 → ℝ) :
    rk r (fun i => w i + d i) = rk r w + rk r d := by
  unfold rk
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Over the 24 roots, `Σ_r |r·d| ≤ 17 |d|` (Cauchy–Schwarz with the second moment `12|d|²`). -/
lemma sum_abs_rk_le (d : Fin 4 → ℝ) : ∑ r ∈ roots, |rk r d| ≤ 17 * Real.sqrt (sq4 d) := by
  have hc := sq_sum_le_card_mul_sum_sq (s := roots) (f := fun r => |rk r d|)
  have hsq : ∑ r ∈ roots, |rk r d| ^ 2 = 12 * sq4 d := by
    rw [← rk_sq_sum]; exact Finset.sum_congr rfl fun r _ => sq_abs _
  simp only [hsq, roots_card, Nat.cast_ofNat] at hc
  have hq := sq4_nonneg d
  have hS : 0 ≤ ∑ r ∈ roots, |rk r d| := Finset.sum_nonneg fun r _ => abs_nonneg _
  have hR2 : Real.sqrt (sq4 d) ^ 2 = sq4 d := Real.sq_sqrt hq
  have hsq' : (∑ r ∈ roots, |rk r d|) ^ 2 ≤ (17 * Real.sqrt (sq4 d)) ^ 2 := by
    rw [mul_pow, hR2]; linarith
  have := sq_le_sq.mp hsq'
  rwa [abs_of_nonneg hS, abs_of_nonneg (by positivity)] at this

/-- **The symbol under a shift.** `symbol(w + d) ≥ symbol(w) − 3|d|/a − |d|²`. -/
theorem symbol_shift_lower {a : ℝ} (ha : 0 < a) (w d : Fin 4 → ℝ) :
    symbol a w - 3 * Real.sqrt (sq4 d) / a - sq4 d ≤ symbol a (fun i => w i + d i) := by
  have h6 : 0 < 6 * a ^ 2 := by positivity
  have hterm : ∀ r ∈ roots, (1 - cos (a * rk r w)) - (a * rk r d) ^ 2 / 2 - |a * rk r d| ≤
      1 - cos (a * rk r (fun i => w i + d i)) := by
    intro r _
    rw [rk_add, mul_add]
    exact cos_shift _ _
  have e1 : ∑ r ∈ roots, (a * rk r d) ^ 2 / 2 = 6 * a ^ 2 * sq4 d := by
    rw [← Finset.sum_div]
    simp only [mul_pow]
    rw [← Finset.mul_sum, rk_sq_sum]
    ring
  have e2 : ∑ r ∈ roots, |a * rk r d| = a * ∑ r ∈ roots, |rk r d| := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [abs_mul, abs_of_pos ha]
  have hsum : (∑ r ∈ roots, (1 - cos (a * rk r w))) - 6 * a ^ 2 * sq4 d -
      a * ∑ r ∈ roots, |rk r d| ≤ ∑ r ∈ roots, (1 - cos (a * rk r (fun i => w i + d i))) := by
    have h := Finset.sum_le_sum hterm
    simp only [Finset.sum_sub_distrib] at h ⊢
    rw [e1, e2] at h
    exact h
  have hmain : symbol a w - sq4 d - (∑ r ∈ roots, |rk r d|) / (6 * a) ≤
      symbol a (fun i => w i + d i) := by
    unfold symbol
    have e : (∑ r ∈ roots, (1 - cos (a * rk r w))) / (6 * a ^ 2) - sq4 d -
        (∑ r ∈ roots, |rk r d|) / (6 * a) =
        ((∑ r ∈ roots, (1 - cos (a * rk r w))) - 6 * a ^ 2 * sq4 d -
          a * ∑ r ∈ roots, |rk r d|) / (6 * a ^ 2) := by
      have := ha.ne'
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right hsum h6.le
  have hb := sum_abs_rk_le d
  have h3 : (∑ r ∈ roots, |rk r d|) / (6 * a) ≤ 3 * Real.sqrt (sq4 d) / a := by
    rw [div_le_div_iff₀ (by positivity) ha]
    nlinarith [mul_le_mul_of_nonneg_right hb ha.le,
      mul_nonneg ha.le (Real.sqrt_nonneg (sq4 d))]
  linarith

/-! ## The continuum's `Δ` -/

/-- **`Δ` is at least its mass part.** `u|p|² + v|q|² − |u p + v q|² ≥ 0` for weights on the
simplex. -/
lemma delta_ge {u v m1 m2 l2 : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1)
    (p q : Fin 4 → ℝ) :
    u * m1 + v * m2 + (1 - u - v) * l2 ≤ delta u v m1 m2 l2 p q := by
  have hw : 0 ≤ 1 - u - v := by linarith
  have hc : ∀ x y : ℝ, (u * x + v * y) ^ 2 ≤ u * x ^ 2 + v * y ^ 2 := fun x y => by
    nlinarith [mul_nonneg (mul_nonneg hu hv) (sq_nonneg (x - y)),
      mul_nonneg hw (add_nonneg (mul_nonneg hu (sq_nonneg x)) (mul_nonneg hv (sq_nonneg y)))]
  unfold delta sq4
  simp only [Fin.sum_univ_four]
  linarith [hc (p 0) (q 0), hc (p 1) (q 1), hc (p 2) (q 2), hc (p 3) (q 3)]

/-! ## Translation and the ball -/

lemma setIntegral_translate (g : Mom → ℝ) {S : Set Mom} (hS : MeasurableSet S) (s : Mom) :
    ∫ k in (fun k : Mom => k + s) ⁻¹' S, g (k + s) = ∫ l in S, g l := by
  have hS' : MeasurableSet ((fun k : Mom => k + s) ⁻¹' S) := (measurable_add_const s) hS
  rw [← integral_indicator hS', ← integral_indicator hS]
  have e : ((fun k : Mom => k + s) ⁻¹' S).indicator (fun k => g (k + s)) =
      fun k => S.indicator g (k + s) := by
    funext k
    by_cases h : k + s ∈ S <;> simp [Set.indicator, h]
  rw [e]
  exact integral_add_right_eq_self (fun l => S.indicator g l) s

lemma integral_ball_shell (g : Mom → ℝ) (M : ℝ) :
    ∫ l in ball (0 : Mom) M, g l = ∫ l in shell 0 M, g l := by
  apply setIntegral_congr_set
  rw [ae_eq_set]
  constructor
  · apply measure_mono_null _ (measure_singleton (0 : Mom))
    intro l hl
    have h1 : ‖l‖ < M := mem_ball_zero_iff.1 hl.1
    have h2 : ¬ (0 < ‖l‖ ∧ ‖l‖ < M) := hl.2
    have h0 : ‖l‖ = 0 := by
      by_contra hne
      exact h2 ⟨lt_of_le_of_ne (norm_nonneg l) (Ne.symm hne), h1⟩
    exact norm_eq_zero.1 h0
  · apply measure_mono_null _ measure_empty
    intro l hl
    have h1 : 0 < ‖l‖ ∧ ‖l‖ < M := hl.1
    exact hl.2 (mem_ball_zero_iff.2 h1.2)

lemma sq4_add_norm (x y : Mom) : sq4 (fun i => x i + y i) = ‖x + y‖ ^ 2 := by
  rw [← sq4_norm (x + y)]
  congr 1

/-! ## Arithmetic for the zone integral -/

lemma err_algebra {a L D R : ℝ} (hL : 0 ≤ L) (hD : 0 < D) :
    (16 * a ^ 2 * L ^ 2 + 64 * a ^ 2 * R ^ 2) / (L + D) ^ 4 ≤
      (8 + 32 * R ^ 2 / D ^ 2) * (2 * a ^ 2 / (L + D) ^ 2) := by
  have hBp : 0 < L + D := by linarith
  have hLB : L ≤ L + D := by linarith
  have hDB : D ≤ L + D := by linarith
  have h1 : L ^ 2 / (L + D) ^ 4 ≤ 1 / (L + D) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hLB 2) (sq_nonneg (L + D))]
  have h2 : 1 / (L + D) ^ 4 ≤ 1 / D ^ 2 * (1 / (L + D) ^ 2) := by
    rw [one_div_mul_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD.le hDB 2) (sq_nonneg (L + D))
    nlinarith [this]
  calc (16 * a ^ 2 * L ^ 2 + 64 * a ^ 2 * R ^ 2) / (L + D) ^ 4
      = 16 * a ^ 2 * (L ^ 2 / (L + D) ^ 4) + 64 * a ^ 2 * R ^ 2 * (1 / (L + D) ^ 4) := by ring
    _ ≤ 16 * a ^ 2 * (1 / (L + D) ^ 2) + 64 * a ^ 2 * R ^ 2 * (1 / D ^ 2 * (1 / (L + D) ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
          (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = (8 + 32 * R ^ 2 / D ^ 2) * (2 * a ^ 2 / (L + D) ^ 2) := by ring

lemma tail_bound {a D M : ℝ} (ha : 0 < a) (hD : 0 < D) (hM2a : 2 / a < M) :
    |master D M - π ^ 2 / (2 * D)| ≤ π ^ 2 * a ^ 2 / 4 := by
  have hM0 : 0 < M := lt_trans (by positivity) hM2a
  have hB : 0 < M ^ 2 + D := by positivity
  have e : master D M - π ^ 2 / (2 * D) =
      -(π ^ 2 * (2 * M ^ 2 + D) / (2 * (M ^ 2 + D) ^ 2)) := by
    have := hD.ne'
    have := hB.ne'
    unfold master
    field_simp
    ring
  rw [e, abs_neg, abs_of_nonneg (by positivity)]
  have h1 : π ^ 2 * (2 * M ^ 2 + D) / (2 * (M ^ 2 + D) ^ 2) ≤ π ^ 2 / M ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ π ^ 2 * (3 * D * M ^ 2 + 2 * D ^ 2) := by positivity
    nlinarith [this]
  have hMa2 : 4 / a ^ 2 ≤ M ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hM2a.le 2
    have e4 : (2 / a) ^ 2 = 4 / a ^ 2 := by rw [div_pow]; norm_num
    rwa [e4] at h
  have h2 : π ^ 2 / M ^ 2 ≤ π ^ 2 * a ^ 2 / 4 := by
    calc π ^ 2 / M ^ 2 ≤ π ^ 2 / (4 / a ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hMa2
      _ = π ^ 2 * a ^ 2 / 4 := by rw [div_div_eq_mul_div]
  linarith

lemma key_bound {a P x : ℝ} (ha : 0 < a) (hP0 : 0 ≤ P) (haP : a * P ≤ 1 / 20) (hx : 2 / a < x) :
    3 * P / a + P ^ 2 ≤ x ^ 2 / (2 * π ^ 2) := by
  have hpi : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  have h3 : 3 * P / a ≤ 3 / 20 / a ^ 2 := by
    rw [div_le_div_iff₀ ha (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left haP (by positivity : (0 : ℝ) ≤ 3 * a)]
  have h4 : P ^ 2 ≤ 1 / 400 / a ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_self_le_mul_self (by positivity) haP
    nlinarith [this]
  have h5 : 4 / a ^ 2 ≤ x ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hx.le 2
    have e4 : (2 / a) ^ 2 = 4 / a ^ 2 := by rw [div_pow]; norm_num
    rwa [e4] at h
  have h6 : (4 / a ^ 2) / (2 * π ^ 2) ≤ x ^ 2 / (2 * π ^ 2) :=
    div_le_div_of_nonneg_right h5 (by positivity)
  have h7 : (3 / 20 + 1 / 400) / a ^ 2 ≤ (4 / a ^ 2) / (2 * π ^ 2) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hpi (sq_nonneg a), sq_nonneg a]
  have e : 3 / 20 / a ^ 2 + 1 / 400 / a ^ 2 = (3 / 20 + 1 / 400) / a ^ 2 := by ring
  linarith

/-- A leg far out in the zone keeps half the zone bound. -/
lemma leg_low {a P : ℝ} (ha : 0 < a) (hP0 : 0 ≤ P) (haP : a * P ≤ 1 / 20) {k d : Mom}
    (hk : k ∈ zoneSet a) (hkn : 2 / a < ‖k‖) (hd : ‖d‖ ≤ P) :
    ‖k‖ ^ 2 / (2 * π ^ 2) ≤ symbol a (fun i => k i + d i) := by
  have hz := symbol_zone_lower' ha hk
  have hsh := symbol_shift_lower ha (fun i => k i) (fun i => d i)
  rw [sq4_norm d, Real.sqrt_sq (norm_nonneg d)] at hsh
  have hkk := key_bound ha hP0 haP hkn
  have h3 : 3 * ‖d‖ / a ≤ 3 * P / a := div_le_div_of_nonneg_right (by linarith) ha.le
  have h4 : ‖d‖ ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (norm_nonneg d) hd 2
  have h5 : ‖k‖ ^ 2 / π ^ 2 = 2 * (‖k‖ ^ 2 / (2 * π ^ 2)) := by ring
  linarith

lemma outer_shell_bound {a : ℝ} (ha : 0 < a) :
    ∫ k in shell (2 / a) (4 * π / a), 8 * π ^ 6 * ‖k‖⁻¹ ^ 6 ≤ 2 * π ^ 8 * a ^ 2 := by
  have h24 : 2 / a ≤ 4 * π / a := by
    rw [div_le_div_iff_of_pos_right ha]; nlinarith [pi_gt_three]
  rw [integral_const_mul, shell_cube (by positivity) h24]
  have e : (2 / a)⁻¹ ^ 2 = a ^ 2 / 4 := by rw [inv_div, div_pow]; norm_num
  rw [e]
  have hX : 0 ≤ (4 * π / a)⁻¹ ^ 2 := by positivity
  nlinarith [mul_nonneg (pow_nonneg pi_pos.le 8) hX]

/-! ## The zone integral -/

/-- The substrate's combined vertex kernel at loop momentum `k`. -/
def combinedKernel (a u v m1 m2 l2 : ℝ) (p q : Mom) (k : Mom) : ℝ :=
  1 / combined a u v m1 m2 l2 (fun i => k i) (fun i => p i) (fun i => q i) ^ 3

set_option maxHeartbeats 1600000 in
/-- **The combined scalar kernel over the zone.** For weights on the simplex, a positive mass
part, and external momenta with `20 a (|p| + |q|) ≤ 1`, the substrate's zone integral is the
continuum's `π²/(2Δ)` up to
`(16a² + 64a²(|p|² + |q|²)²/Δ²) π² ln((6/a² + Δ)/Δ) + π²a²/4 + 2π⁸a²`. -/
theorem zone_shifted {a u v m1 m2 l2 : ℝ} {p q : Mom} (ha : 0 < a) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v ≤ 1) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hl : 0 ≤ l2)
    (hΔ0 : 0 < u * m1 + v * m2 + (1 - u - v) * l2) (hP : 20 * a * (‖p‖ + ‖q‖) ≤ 1) :
    |(∫ k in zoneSet a, combinedKernel a u v m1 m2 l2 p q k) -
        π ^ 2 / (2 * delta u v m1 m2 l2 (fun i => p i) (fun i => q i))| ≤
      (16 * a ^ 2 + 64 * a ^ 2 * (‖p‖ ^ 2 + ‖q‖ ^ 2) ^ 2 /
          delta u v m1 m2 l2 (fun i => p i) (fun i => q i) ^ 2) * π ^ 2 *
        (Real.log (6 / a ^ 2 + delta u v m1 m2 l2 (fun i => p i) (fun i => q i)) -
          Real.log (delta u v m1 m2 l2 (fun i => p i) (fun i => q i))) +
      π ^ 2 * a ^ 2 / 4 + 2 * π ^ 8 * a ^ 2 := by
  set D := delta u v m1 m2 l2 (fun i => p i) (fun i => q i) with hDdef
  set P := ‖p‖ + ‖q‖ with hPdef
  set R := ‖p‖ ^ 2 + ‖q‖ ^ 2 with hRdef
  set Δ0 := u * m1 + v * m2 + (1 - u - v) * l2 with hΔ0def
  have hw : 0 ≤ 1 - u - v := by linarith
  have hu1 : u ≤ 1 := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hD0 : Δ0 ≤ D := delta_ge hu hv huv _ _
  have hD : 0 < D := lt_of_lt_of_le hΔ0 hD0
  have hp0 := norm_nonneg p
  have hq0 := norm_nonneg q
  have hP0 : 0 ≤ P := add_nonneg hp0 hq0
  have haP : a * P ≤ 1 / 20 := by linarith
  have hpP : ‖p‖ ≤ P := by linarith
  have hqP : ‖q‖ ≤ P := by linarith
  -- the shift vector
  let s : Mom := u • p + v • q
  have hs_apply : ∀ (k : Mom) (i : Fin 4), (k + s) i = k i + u * p i + v * q i := by
    intro k i
    simp only [s, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hs_norm : ‖s‖ ≤ P := by
    calc ‖s‖ ≤ ‖u • p‖ + ‖v • q‖ := norm_add_le _ _
      _ = u * ‖p‖ + v * ‖q‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
      _ ≤ P := by
          nlinarith [mul_le_mul_of_nonneg_right hu1 hp0, mul_le_mul_of_nonneg_right hv1 hq0]
  have hshift : ∀ k : Mom, sq4 (fun i => k i + u * p i + v * q i) = ‖k + s‖ ^ 2 := by
    intro k
    rw [← sq4_norm (k + s)]
    congr 1
    funext i
    rw [hs_apply]
  have hpq : sq4 (fun i => p i) + sq4 (fun i => q i) = R := by
    rw [hRdef, sq4_norm, sq4_norm]
  -- the inner radius
  have h6 : (2.4 : ℝ) < Real.sqrt 6 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
    nlinarith [Real.sqrt_nonneg 6]
  set M := Real.sqrt 6 / a - 2 * P with hMdef
  have hMlow : 2.3 / a ≤ M := by
    rw [hMdef]
    have h1 : 2.4 / a ≤ Real.sqrt 6 / a := div_le_div_of_nonneg_right h6.le ha.le
    have h2 : 2 * P ≤ 0.1 / a := by rw [le_div_iff₀ ha]; linarith
    have h3 : 2.3 / a = 2.4 / a - 0.1 / a := by ring
    linarith
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hMlow
  have hMsix : M + 2 * P = Real.sqrt 6 / a := by rw [hMdef]; ring
  have hM2a : 2 / a < M := lt_of_lt_of_le (div_lt_div_of_pos_right (by norm_num) ha) hMlow
  have hMsq : M ^ 2 ≤ 6 / a ^ 2 := by
    have hle : M ≤ Real.sqrt 6 / a := by linarith
    have := pow_le_pow_left₀ hM0.le hle 2
    rwa [div_pow, Real.sq_sqrt (by norm_num)] at this
  have hbc : ∀ x : Mom, ‖x‖ ≤ Real.sqrt 6 / a → a ^ 2 * ‖x‖ ^ 2 ≤ 6 := by
    intro x hx
    have h1 := pow_le_pow_left₀ (norm_nonneg x) hx 2
    rw [div_pow, Real.sq_sqrt (by norm_num)] at h1
    have : a ^ 2 * (6 / a ^ 2) = 6 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg a)]
  -- the zone sits in a ball
  have hzone_ball : zoneSet a ⊆ ball (0 : Mom) (4 * π / a) := fun k hk => by
    rw [mem_ball_zero_iff]
    have hnorm : ‖k‖ ≤ 2 * π / a := zone_sub_ball ha hk
    have h12 : 2 * π / a < 4 * π / a := by
      rw [div_lt_div_iff_of_pos_right ha]
      nlinarith [pi_pos]
    exact hnorm.trans_lt h12
  -- the two regions
  let T : Set Mom := (fun k : Mom => k + s) ⁻¹' ball (0 : Mom) M
  let O : Set Mom := zoneSet a ∩ {k : Mom | M ≤ ‖k + s‖}
  have hTmeas : MeasurableSet T := (measurable_add_const s) measurableSet_ball
  have hOmeas : MeasurableSet O :=
    (measurableSet_zoneSet a).inter (measurableSet_le measurable_const
      (by fun_prop : Continuous fun k : Mom => ‖k + s‖).measurable)
  have hTnorm : ∀ k ∈ T, ‖k + s‖ < M := fun k hk =>
    mem_ball_zero_iff.1 (show k + s ∈ ball (0 : Mom) M from hk)
  have hTsub : T ⊆ zoneSet a := by
    intro k hk
    have hk' := hTnorm k hk
    have hkn : ‖k‖ ≤ Real.sqrt 6 / a := by
      have : ‖k‖ ≤ ‖k + s‖ + ‖s‖ := by
        calc ‖k‖ = ‖(k + s) - s‖ := by rw [add_sub_cancel_right]
          _ ≤ ‖k + s‖ + ‖s‖ := norm_sub_le _ _
      linarith
    exact ball_sub_zone ha (show a ^ 2 * ‖k‖ ^ 2 ≤ 6 from hbc k hkn)
  have hunion : zoneSet a = T ∪ O := by
    ext k
    constructor
    · intro hk
      by_cases h : ‖k + s‖ < M
      · exact Or.inl (show k + s ∈ ball (0 : Mom) M from mem_ball_zero_iff.2 h)
      · exact Or.inr ⟨hk, le_of_not_gt h⟩
    · rintro (hk | hk)
      · exact hTsub hk
      · exact hk.1
  have hdisj : Disjoint T O := by
    rw [Set.disjoint_left]
    intro k hkT hkO
    have h1 := hTnorm k hkT
    have h2 : M ≤ ‖k + s‖ := hkO.2
    linarith
  -- the substrate kernel is bounded by the mass part
  have hcomb_low : ∀ k : Mom,
      Δ0 ≤ combined a u v m1 m2 l2 (fun i => k i) (fun i => p i) (fun i => q i) := by
    intro k
    have h1 := symbol_nonneg a (fun i => k i + p i)
    have h2 := symbol_nonneg a (fun i => k i + q i)
    have h0 := symbol_nonneg a (fun i => k i)
    have e : combined a u v m1 m2 l2 (fun i => k i) (fun i => p i) (fun i => q i) =
        u * symbol a (fun i => k i + p i) + v * symbol a (fun i => k i + q i) +
          (1 - u - v) * symbol a (fun i => k i) + (u * m1 + v * m2 + (1 - u - v) * l2) := by
      simp only [combined]; ring
    rw [e, hΔ0def]
    have := mul_nonneg hu h1
    have := mul_nonneg hv h2
    have := mul_nonneg hw h0
    linarith
  have hfs_nonneg : ∀ k : Mom, 0 ≤ combinedKernel a u v m1 m2 l2 p q k := fun k =>
    div_nonneg zero_le_one (pow_pos (lt_of_lt_of_le hΔ0 (hcomb_low k)) 3).le
  have hfs_le : ∀ k : Mom, combinedKernel a u v m1 m2 l2 p q k ≤ 1 / Δ0 ^ 3 := fun k =>
    one_div_le_one_div_of_le (pow_pos hΔ0 3) (pow_le_pow_left₀ hΔ0.le (hcomb_low k) 3)
  have hfs_meas : Measurable (combinedKernel a u v m1 m2 l2 p q) := by
    have hc : Continuous fun k : Mom =>
        combined a u v m1 m2 l2 (fun i => k i) (fun i => p i) (fun i => q i) := by
      unfold combined symbol rk; fun_prop
    exact measurable_const.div (hc.measurable.pow_const 3)
  have hfs_int : ∀ S : Set Mom, S ⊆ zoneSet a → MeasurableSet S →
      IntegrableOn (combinedKernel a u v m1 m2 l2 p q) S := by
    intro S hS hSm
    exact IntegrableOn.of_bound ((measure_mono (hS.trans hzone_ball)).trans_lt measure_ball_lt_top)
      hfs_meas.aestronglyMeasurable (1 / Δ0 ^ 3)
      ((ae_restrict_iff' hSm).2 (Filter.Eventually.of_forall fun k _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hfs_nonneg k)]
        exact hfs_le k))
  have hTint_f := hfs_int T hTsub hTmeas
  have hOint_f := hfs_int O inter_subset_left hOmeas
  -- inner region: the pointwise gap
  have hpt : ∀ k ∈ T, ‖combinedKernel a u v m1 m2 l2 p q k - 1 / (‖k + s‖ ^ 2 + D) ^ 3‖ ≤
      (8 + 32 * R ^ 2 / D ^ 2) * (2 * a ^ 2 / (‖k + s‖ ^ 2 + D) ^ 2) := by
    intro k hk
    have hk' := hTnorm k hk
    have hkk : ‖k‖ ≤ Real.sqrt 6 / a := by
      have : ‖k‖ ≤ ‖k + s‖ + ‖s‖ := by
        calc ‖k‖ = ‖(k + s) - s‖ := by rw [add_sub_cancel_right]
          _ ≤ ‖k + s‖ + ‖s‖ := norm_sub_le _ _
      linarith
    have hleg : ∀ d : Mom, ‖d‖ ≤ P → ‖k + d‖ ≤ Real.sqrt 6 / a := by
      intro d hd
      have : ‖k + d‖ ≤ ‖k + s‖ + ‖d‖ + ‖s‖ := by
        calc ‖k + d‖ = ‖(k + s) + (d - s)‖ := by congr 1; abel
          _ ≤ ‖k + s‖ + ‖d - s‖ := norm_add_le _ _
          _ ≤ ‖k + s‖ + (‖d‖ + ‖s‖) := by linarith [norm_sub_le d s]
          _ = ‖k + s‖ + ‖d‖ + ‖s‖ := by ring
      linarith
    have hk0 : a ^ 2 * sq4 (fun i => k i) ≤ 6 := by rw [sq4_norm]; exact hbc k hkk
    have hkp : a ^ 2 * sq4 (fun i => k i + p i) ≤ 6 := by
      rw [sq4_add_norm]; exact hbc _ (hleg p hpP)
    have hkq : a ^ 2 * sq4 (fun i => k i + q i) ≤ 6 := by
      rw [sq4_add_norm]; exact hbc _ (hleg q hqP)
    have hB : 0 < sq4 (fun i => k i + u * p i + v * q i) +
        delta u v m1 m2 l2 (fun i => p i) (fun i => q i) := by
      rw [hshift k]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) hD
    have h := shifted_gap (k := fun i => k i) (p := fun i => p i) (q := fun i => q i)
      ha hu hv huv hm1 hm2 hl hk0 hkp hkq hB
    rw [hshift k, hpq, ← hDdef] at h
    rw [Real.norm_eq_abs]
    exact le_trans h (err_algebra (sq_nonneg _) hD)
  have hTfin : volume T < ⊤ :=
    (measure_mono (hTsub.trans hzone_ball)).trans_lt measure_ball_lt_top
  have hTint_c : IntegrableOn (fun k : Mom => 1 / (‖k + s‖ ^ 2 + D) ^ 3) T :=
    IntegrableOn.of_bound hTfin
      (measurable_const.div ((by fun_prop : Continuous fun k : Mom =>
        ‖k + s‖ ^ 2 + D).measurable.pow_const 3)).aestronglyMeasurable (1 / D ^ 3)
      ((ae_restrict_iff' hTmeas).2 (Filter.Eventually.of_forall fun k _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact one_div_le_one_div_of_le (pow_pos hD 3)
          (pow_le_pow_left₀ hD.le (by nlinarith [sq_nonneg ‖k + s‖]) 3)))
  have hTint_e : IntegrableOn
      (fun k : Mom => (8 + 32 * R ^ 2 / D ^ 2) * (2 * a ^ 2 / (‖k + s‖ ^ 2 + D) ^ 2)) T :=
    IntegrableOn.of_bound hTfin
      (measurable_const.mul (measurable_const.div ((by fun_prop : Continuous fun k : Mom =>
        ‖k + s‖ ^ 2 + D).measurable.pow_const 2))).aestronglyMeasurable
      ((8 + 32 * R ^ 2 / D ^ 2) * (2 * a ^ 2 / D ^ 2))
      ((ae_restrict_iff' hTmeas).2 (Filter.Eventually.of_forall fun k _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) (pow_pos hD 2)
            (pow_le_pow_left₀ hD.le (by nlinarith [sq_nonneg ‖k + s‖]) 2)) (by positivity)))
  have hTc : ∫ k in T, 1 / (‖k + s‖ ^ 2 + D) ^ 3 = master D M := by
    have h1 : ∫ k in T, 1 / (‖k + s‖ ^ 2 + D) ^ 3 =
        ∫ l in ball (0 : Mom) M, 1 / (‖l‖ ^ 2 + D) ^ 3 :=
      setIntegral_translate (fun l => 1 / (‖l‖ ^ 2 + D) ^ 3) measurableSet_ball s
    rw [h1, integral_ball_shell, shell_master hD hM0.le]
  have hTe : ∫ k in T, (8 + 32 * R ^ 2 / D ^ 2) * (2 * a ^ 2 / (‖k + s‖ ^ 2 + D) ^ 2) =
      (8 + 32 * R ^ 2 / D ^ 2) *
        (2 * a ^ 2 * π ^ 2 * (Real.log (M ^ 2 + D) - Real.log D + D / (M ^ 2 + D) - 1)) := by
    have h1 : ∫ k in T, (8 + 32 * R ^ 2 / D ^ 2) * (2 * a ^ 2 / (‖k + s‖ ^ 2 + D) ^ 2) =
        ∫ l in ball (0 : Mom) M, (8 + 32 * R ^ 2 / D ^ 2) * (2 * a ^ 2 / (‖l‖ ^ 2 + D) ^ 2) :=
      setIntegral_translate
        (fun l => (8 + 32 * R ^ 2 / D ^ 2) * (2 * a ^ 2 / (‖l‖ ^ 2 + D) ^ 2)) measurableSet_ball s
    rw [h1, integral_ball_shell, integral_const_mul, shell_mass_error hD hM0.le]
  have hTbound : |(∫ k in T, combinedKernel a u v m1 m2 l2 p q k) - master D M| ≤
      (8 + 32 * R ^ 2 / D ^ 2) *
        (2 * a ^ 2 * π ^ 2 * (Real.log (M ^ 2 + D) - Real.log D + D / (M ^ 2 + D) - 1)) := by
    rw [← hTc, ← integral_sub hTint_f hTint_c, ← Real.norm_eq_abs, ← hTe]
    exact norm_integral_le_of_norm_le hTint_e
      ((ae_restrict_iff' hTmeas).2 (Filter.Eventually.of_forall hpt))
  have hlog : Real.log (M ^ 2 + D) ≤ Real.log (6 / a ^ 2 + D) :=
    Real.log_le_log (by positivity) (by linarith)
  have hfrac : D / (M ^ 2 + D) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg M])
  have hmid : |(∫ k in T, combinedKernel a u v m1 m2 l2 p q k) - master D M| ≤
      (16 * a ^ 2 + 64 * a ^ 2 * R ^ 2 / D ^ 2) * π ^ 2 *
        (Real.log (6 / a ^ 2 + D) - Real.log D) := by
    refine hTbound.trans ?_
    have hA : 0 ≤ 2 * a ^ 2 * π ^ 2 := by positivity
    have hc0 : 0 ≤ 8 + 32 * R ^ 2 / D ^ 2 := by positivity
    have hX : Real.log (M ^ 2 + D) - Real.log D + D / (M ^ 2 + D) - 1 ≤
        Real.log (6 / a ^ 2 + D) - Real.log D := by linarith
    calc (8 + 32 * R ^ 2 / D ^ 2) *
          (2 * a ^ 2 * π ^ 2 * (Real.log (M ^ 2 + D) - Real.log D + D / (M ^ 2 + D) - 1))
        ≤ (8 + 32 * R ^ 2 / D ^ 2) *
          (2 * a ^ 2 * π ^ 2 * (Real.log (6 / a ^ 2 + D) - Real.log D)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX hA) hc0
      _ = (16 * a ^ 2 + 64 * a ^ 2 * R ^ 2 / D ^ 2) * π ^ 2 *
          (Real.log (6 / a ^ 2 + D) - Real.log D) := by ring
  -- the continuum tail of the master ball
  have htail : |master D M - π ^ 2 / (2 * D)| ≤ π ^ 2 * a ^ 2 / 4 := tail_bound ha hD hM2a
  have hOnorm : ∀ k ∈ O, 2 / a < ‖k‖ := by
    intro k hk
    have h1 : M ≤ ‖k + s‖ := hk.2
    have h2 : ‖k + s‖ ≤ ‖k‖ + ‖s‖ := norm_add_le _ _
    have h3 : P < 0.3 / a := by rw [lt_div_iff₀ ha]; linarith
    have h4 : 2 / a = 2.3 / a - 0.3 / a := by ring
    linarith only [h1, h2, h3, h4, hs_norm, hMlow]
  have hcomb_O : ∀ k ∈ O, ‖k‖ ^ 2 / (2 * π ^ 2) ≤
      combined a u v m1 m2 l2 (fun i => k i) (fun i => p i) (fun i => q i) := by
    intro k hk
    have h1 := leg_low ha hP0 haP hk.1 (hOnorm k hk) hpP
    have h2 := leg_low ha hP0 haP hk.1 (hOnorm k hk) hqP
    have h0 : ‖k‖ ^ 2 / (2 * π ^ 2) ≤ symbol a (fun i => k i) := by
      have hz := symbol_zone_lower' ha hk.1
      have : ‖k‖ ^ 2 / (2 * π ^ 2) ≤ ‖k‖ ^ 2 / π ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [sq_nonneg π])
      linarith
    have e : combined a u v m1 m2 l2 (fun i => k i) (fun i => p i) (fun i => q i) =
        u * symbol a (fun i => k i + p i) + v * symbol a (fun i => k i + q i) +
          (1 - u - v) * symbol a (fun i => k i) + (u * m1 + v * m2 + (1 - u - v) * l2) := by
      simp only [combined]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left h1 hu
    have := mul_le_mul_of_nonneg_left h2 hv
    have := mul_le_mul_of_nonneg_left h0 hw
    have := mul_nonneg hu hm1
    have := mul_nonneg hv hm2
    have := mul_nonneg hw hl
    have hsum : u * (‖k‖ ^ 2 / (2 * π ^ 2)) + v * (‖k‖ ^ 2 / (2 * π ^ 2)) +
        (1 - u - v) * (‖k‖ ^ 2 / (2 * π ^ 2)) = ‖k‖ ^ 2 / (2 * π ^ 2) := by ring
    linarith only [this, hsum, mul_le_mul_of_nonneg_left h1 hu, mul_le_mul_of_nonneg_left h2 hv,
      mul_le_mul_of_nonneg_left h0 hw, mul_nonneg hu hm1, mul_nonneg hv hm2]
  have hfO : ∀ k ∈ O, combinedKernel a u v m1 m2 l2 p q k ≤ 8 * π ^ 6 * ‖k‖⁻¹ ^ 6 := by
    intro k hk
    have hc := hcomb_O k hk
    have hkn : 0 < ‖k‖ := lt_trans (by positivity) (hOnorm k hk)
    have hX : 0 < ‖k‖ ^ 2 / (2 * π ^ 2) := by positivity
    calc combinedKernel a u v m1 m2 l2 p q k =
          1 / combined a u v m1 m2 l2 (fun i => k i) (fun i => p i) (fun i => q i) ^ 3 := rfl
      _ ≤ 1 / (‖k‖ ^ 2 / (2 * π ^ 2)) ^ 3 :=
          one_div_le_one_div_of_le (pow_pos hX 3) (pow_le_pow_left₀ hX.le hc 3)
      _ = 8 * π ^ 6 * ‖k‖⁻¹ ^ 6 := by rw [div_pow, one_div_div]; ring
  have hOshell : O ⊆ shell (2 / a) (4 * π / a) := by
    intro k hk
    have h1 := hOnorm k hk
    have h2 : ‖k‖ ≤ 2 * π / a := zone_sub_ball ha hk.1
    have h3 : 2 * π / a < 4 * π / a := by
      rw [div_lt_div_iff_of_pos_right ha]; nlinarith [pi_pos]
    show ‖k‖ ∈ Ioo (2 / a) (4 * π / a)
    exact ⟨h1, lt_of_le_of_lt h2 h3⟩
  have hshell_meas : MeasurableSet (shell (2 / a) (4 * π / a)) :=
    measurable_norm measurableSet_Ioo
  have hsh_fin : volume (shell (2 / a) (4 * π / a)) < ⊤ :=
    (measure_mono (fun k hk => mem_ball_zero_iff.2
      (show ‖k‖ ∈ Ioo (2 / a) (4 * π / a) from hk).2)).trans_lt measure_ball_lt_top
  have hint6 : IntegrableOn (fun k : Mom => 8 * π ^ 6 * ‖k‖⁻¹ ^ 6) (shell (2 / a) (4 * π / a)) :=
    IntegrableOn.of_bound hsh_fin
      (measurable_const.mul ((measurable_norm.inv).pow_const 6)).aestronglyMeasurable
      (8 * π ^ 6 * (2 / a)⁻¹ ^ 6)
      ((ae_restrict_iff' hshell_meas).2 (Filter.Eventually.of_forall fun k hk => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg k))
            (inv_anti₀ (by positivity) (show ‖k‖ ∈ Ioo (2 / a) (4 * π / a) from hk).1.le) 6)
          (by positivity)))
  have hO1 : ∫ k in O, combinedKernel a u v m1 m2 l2 p q k ≤ ∫ k in O, 8 * π ^ 6 * ‖k‖⁻¹ ^ 6 :=
    setIntegral_mono_on hOint_f (hint6.mono_set hOshell) hOmeas hfO
  have hO2 : ∫ k in O, 8 * π ^ 6 * ‖k‖⁻¹ ^ 6 ≤
      ∫ k in shell (2 / a) (4 * π / a), 8 * π ^ 6 * ‖k‖⁻¹ ^ 6 :=
    setIntegral_mono_set hint6
      (Filter.Eventually.of_forall fun k => show (0 : ℝ) ≤ 8 * π ^ 6 * ‖k‖⁻¹ ^ 6 by positivity)
      hOshell.eventuallyLE
  have hO3 := outer_shell_bound ha
  have hOnn : 0 ≤ ∫ k in O, combinedKernel a u v m1 m2 l2 p q k :=
    setIntegral_nonneg hOmeas fun k _ => hfs_nonneg k
  have hOle : ∫ k in O, combinedKernel a u v m1 m2 l2 p q k ≤ 2 * π ^ 8 * a ^ 2 :=
    hO1.trans (hO2.trans hO3)
  -- assembly
  have hsplit : ∫ k in zoneSet a, combinedKernel a u v m1 m2 l2 p q k =
      (∫ k in T, combinedKernel a u v m1 m2 l2 p q k) +
        ∫ k in O, combinedKernel a u v m1 m2 l2 p q k := by
    rw [hunion, Measure.restrict_union hdisj hOmeas]
    exact integral_add_measure hTint_f hOint_f
  rw [hsplit]
  rw [abs_le] at hmid htail ⊢
  constructor <;> linarith only [hmid.1, hmid.2, htail.1, htail.2, hOnn, hOle]

end E8Action.ShiftedZone
