import PMAction.ShiftedZone

/-!
# The substrate symbol is a distance: a uniform bound for every loop leg

`ShiftedZone.symbol_shift_lower` moves the symbol by `3|d|/a + |d|²` under a shift `d`: correct,
but the `1/a` grows as the spacing shrinks. The square root of the symbol is better behaved. With
`1 − cos x = 2 sin²(x/2)`, the symbol is a squared Euclidean length,
`symbol a w = Σ_r sin²(a r·w/2)/(3a²)`, and each component moves by at most `a|r·d|/2` under a
shift `d` (`|sin x − sin y| ≤ |x − y|`). Over the 24 roots `Σ_r (r·d)² = 12|d|²`, so:

* `sqrt_symbol_shift`: `√symbol(w + d) ≥ √symbol(w) − |d|`, with constant exactly one and no
  dependence on the spacing. `√symbol` is a 1-Lipschitz distance on momentum space.
* `sqrt_symbol_zone`: on the zone, `√symbol(k) ≥ |k|/π` (`ZoneBound.symbol_zone_lower`).
* `combined_lower_uniform`: hence for `k` in the zone with `|k| ≥ 2π P` (`P ≥ |p|, |q|`), every leg
  of the vertex has `symbol ≥ |k|²/(4π²)`, and so does the combined denominator, for every spacing.

This is the domination a limit theorem needs: the combined kernel is bounded on the zone by
`min(1/Δ₀³, (4π²)³/|k|⁶)`, a function that does not depend on the spacing and is integrable with a
numerator up to `|k|` (bridge task B4 (i)).

* `vertex_tendsto`: with that domination, dominated convergence gives the limit: for any substrate
  numerator `w a` that tends to `w₀` and is bounded by `c(1 + |k|)` (a constant or linear Dirac
  numerator, such as `sin(a k)/a`), `∫_zone w a/combined³ → ∫_{ℝ⁴} w₀/combinedC³` as `a → 0`.
  The quadratic numerator is the UV log; it enters only through the vertex minus the
  self-energies, which `LoopWard.loop_ward` ties together exactly.
-/

noncomputable section
namespace PMAction.SubstrateLimit
open Real MeasureTheory Metric Set PMAction.LeadingLog PMAction.ZoneBound PMAction.FiniteKernel
  PMAction.MassiveKernel PMAction.ShiftedKernel PMAction.ShiftedZone D4Gauge

lemma one_sub_cos_half (x : ℝ) : 1 - cos x = 2 * sin (x / 2) ^ 2 := by
  have h := sin_sq_eq_half_sub (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  linarith

/-- The symbol as a squared length: `symbol a w = Σ_r sin²(a r·w/2)/(3a²)`. -/
lemma symbol_sin {a : ℝ} (ha : a ≠ 0) (w : Fin 4 → ℝ) :
    symbol a w = (∑ r ∈ roots, sin (a * rk r w / 2) ^ 2) / (3 * a ^ 2) := by
  unfold symbol
  simp_rw [one_sub_cos_half]
  rw [← Finset.mul_sum, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- **The square root of the symbol is 1-Lipschitz.** `√symbol(w + d) ≥ √symbol(w) − |d|`. -/
theorem sqrt_symbol_shift {a : ℝ} (ha : 0 < a) (w d : Fin 4 → ℝ) :
    Real.sqrt (symbol a w) - Real.sqrt (sq4 d) ≤ Real.sqrt (symbol a (fun i => w i + d i)) := by
  set X : (Fin 4 → Fin 3) → ℝ := fun r => sin (a * rk r w / 2) with hX
  set Z : (Fin 4 → Fin 3) → ℝ :=
    fun r => sin (a * rk r (fun i => w i + d i) / 2) - sin (a * rk r w / 2) with hZdef
  have hκ : 0 < 3 * a ^ 2 := by positivity
  have hB : symbol a w = (∑ r ∈ roots, X r ^ 2) / (3 * a ^ 2) := symbol_sin ha.ne' w
  have hA : symbol a (fun i => w i + d i) = (∑ r ∈ roots, (X r + Z r) ^ 2) / (3 * a ^ 2) := by
    rw [symbol_sin ha.ne']
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [hX, hZdef]
    ring
  have hZ : ∀ r, |Z r| ≤ a * |rk r d| / 2 := by
    intro r
    have h := abs_sin_sub_sin_le (a * rk r (fun i => w i + d i) / 2) (a * rk r w / 2)
    have e : a * rk r (fun i => w i + d i) / 2 - a * rk r w / 2 = a * rk r d / 2 := by
      rw [rk_add]; ring
    rw [e, abs_div, abs_mul, abs_of_pos ha, abs_two] at h
    exact h
  have hT : ∑ r ∈ roots, Z r ^ 2 ≤ 3 * a ^ 2 * sq4 d := by
    calc ∑ r ∈ roots, Z r ^ 2 ≤ ∑ r ∈ roots, a ^ 2 / 4 * rk r d ^ 2 := by
          apply Finset.sum_le_sum
          intro r _
          calc Z r ^ 2 = |Z r| ^ 2 := (sq_abs _).symm
            _ ≤ (a * |rk r d| / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hZ r) 2
            _ = a ^ 2 / 4 * rk r d ^ 2 := by rw [div_pow, mul_pow, sq_abs]; ring
      _ = a ^ 2 / 4 * (12 * sq4 d) := by rw [← Finset.mul_sum, rk_sq_sum]
      _ = 3 * a ^ 2 * sq4 d := by ring
  have hexp : ∑ r ∈ roots, (X r + Z r) ^ 2 =
      ∑ r ∈ roots, X r ^ 2 + 2 * ∑ r ∈ roots, X r * Z r + ∑ r ∈ roots, Z r ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hcs : (∑ r ∈ roots, X r * Z r) ^ 2 ≤ (∑ r ∈ roots, X r ^ 2) * ∑ r ∈ roots, Z r ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq roots X Z
  set Bs := ∑ r ∈ roots, X r ^ 2 with hBsdef
  set T := ∑ r ∈ roots, Z r ^ 2 with hTdef
  set Mx := ∑ r ∈ roots, X r * Z r with hMxdef
  have hBs : 0 ≤ Bs := Finset.sum_nonneg fun r _ => sq_nonneg _
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun r _ => sq_nonneg _
  have hM : -(Real.sqrt Bs * Real.sqrt T) ≤ Mx := by
    have h1 : |Mx| ≤ Real.sqrt Bs * Real.sqrt T := by
      rw [← Real.sqrt_mul hBs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hcs
    linarith [neg_abs_le Mx]
  have hA' : (Real.sqrt Bs - Real.sqrt T) ^ 2 ≤ ∑ r ∈ roots, (X r + Z r) ^ 2 := by
    rw [hexp]
    have e1 := Real.sq_sqrt hBs
    have e2 := Real.sq_sqrt hT0
    nlinarith [hM]
  have hsκ : 0 < Real.sqrt (3 * a ^ 2) := Real.sqrt_pos.2 hκ
  have h1 : Real.sqrt Bs - Real.sqrt T ≤ Real.sqrt (∑ r ∈ roots, (X r + Z r) ^ 2) := by
    have := Real.sqrt_le_sqrt hA'
    rw [Real.sqrt_sq_eq_abs] at this
    exact (le_abs_self _).trans this
  have h2 : Real.sqrt T ≤ Real.sqrt (3 * a ^ 2) * Real.sqrt (sq4 d) := by
    rw [← Real.sqrt_mul hκ.le]
    exact Real.sqrt_le_sqrt hT
  have h3 : Real.sqrt Bs - Real.sqrt (3 * a ^ 2) * Real.sqrt (sq4 d) ≤
      Real.sqrt (∑ r ∈ roots, (X r + Z r) ^ 2) := by linarith
  rw [hA, hB, Real.sqrt_div' _ hκ.le, Real.sqrt_div' _ hκ.le]
  calc Real.sqrt Bs / Real.sqrt (3 * a ^ 2) - Real.sqrt (sq4 d)
      = (Real.sqrt Bs - Real.sqrt (3 * a ^ 2) * Real.sqrt (sq4 d)) / Real.sqrt (3 * a ^ 2) := by
        rw [sub_div, mul_div_cancel_left₀ _ hsκ.ne']
    _ ≤ Real.sqrt (∑ r ∈ roots, (X r + Z r) ^ 2) / Real.sqrt (3 * a ^ 2) :=
        div_le_div_of_nonneg_right h3 hsκ.le

/-- On the zone, `√symbol(k) ≥ |k|/π`. -/
lemma sqrt_symbol_zone {a : ℝ} (ha : 0 < a) {k : Mom} (hk : k ∈ zoneSet a) :
    ‖k‖ / π ≤ Real.sqrt (symbol a (fun i => k i)) := by
  have h := symbol_zone_lower' ha hk
  rw [show ‖k‖ ^ 2 / π ^ 2 = (‖k‖ / π) ^ 2 by ring] at h
  calc ‖k‖ / π = Real.sqrt ((‖k‖ / π) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ _ := Real.sqrt_le_sqrt h

/-- **Every leg far out keeps a quarter of the zone bound, at every spacing.** -/
lemma leg_lower_uniform {a P : ℝ} (ha : 0 < a) {k d : Mom} (hk : k ∈ zoneSet a)
    (hd : ‖d‖ ≤ P) (hkP : 2 * π * P ≤ ‖k‖) :
    ‖k‖ ^ 2 / (4 * π ^ 2) ≤ symbol a (fun i => k i + d i) := by
  have h1 := sqrt_symbol_shift ha (fun i => k i) (fun i => d i)
  rw [sq4_norm d, Real.sqrt_sq (norm_nonneg d)] at h1
  have h2 := sqrt_symbol_zone ha hk
  have hP' : P ≤ ‖k‖ / (2 * π) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have e : ‖k‖ / π - ‖k‖ / (2 * π) = ‖k‖ / (2 * π) := by ring
  have h3 : ‖k‖ / (2 * π) ≤ Real.sqrt (symbol a (fun i => k i + d i)) := by linarith
  have h4 : 0 ≤ ‖k‖ / (2 * π) := by positivity
  have h5 := pow_le_pow_left₀ h4 h3 2
  rw [Real.sq_sqrt (symbol_nonneg a _)] at h5
  calc ‖k‖ ^ 2 / (4 * π ^ 2) = (‖k‖ / (2 * π)) ^ 2 := by ring
    _ ≤ _ := h5

/-- **The combined denominator, uniformly in the spacing.** For `k` in the zone with
`|k| ≥ 2π P`, `P ≥ |p|, |q|`, the vertex's combined denominator is at least `|k|²/(4π²)`. -/
theorem combined_lower_uniform {a u v m1 m2 l2 P : ℝ} {k p q : Mom} (ha : 0 < a)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hl : 0 ≤ l2)
    (hk : k ∈ zoneSet a) (hp : ‖p‖ ≤ P) (hq : ‖q‖ ≤ P) (hkP : 2 * π * P ≤ ‖k‖) :
    ‖k‖ ^ 2 / (4 * π ^ 2) ≤
      combined a u v m1 m2 l2 (fun i => k i) (fun i => p i) (fun i => q i) := by
  have hw : 0 ≤ 1 - u - v := by linarith
  have h1 := leg_lower_uniform ha hk hp hkP
  have h2 := leg_lower_uniform ha hk hq hkP
  have h0 : ‖k‖ ^ 2 / (4 * π ^ 2) ≤ symbol a (fun i => k i) := by
    have hz := symbol_zone_lower' ha hk
    have : ‖k‖ ^ 2 / (4 * π ^ 2) ≤ ‖k‖ ^ 2 / π ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [sq_nonneg π])
    linarith
  have e : combined a u v m1 m2 l2 (fun i => k i) (fun i => p i) (fun i => q i) =
      u * symbol a (fun i => k i + p i) + v * symbol a (fun i => k i + q i) +
        (1 - u - v) * symbol a (fun i => k i) + (u * m1 + v * m2 + (1 - u - v) * l2) := by
    simp only [combined]; ring
  rw [e]
  have hsum : u * (‖k‖ ^ 2 / (4 * π ^ 2)) + v * (‖k‖ ^ 2 / (4 * π ^ 2)) +
      (1 - u - v) * (‖k‖ ^ 2 / (4 * π ^ 2)) = ‖k‖ ^ 2 / (4 * π ^ 2) := by ring
  linarith only [hsum, mul_le_mul_of_nonneg_left h1 hu, mul_le_mul_of_nonneg_left h2 hv,
    mul_le_mul_of_nonneg_left h0 hw, mul_nonneg hu hm1, mul_nonneg hv hm2, mul_nonneg hw hl]

/-! ## The limit: the substrate's vertex integral is the continuum's -/

open Filter Topology

/-- The symbol tends to `|w|²` as the spacing shrinks. -/
lemma symbol_tendsto (w : Fin 4 → ℝ) :
    Tendsto (fun a => symbol a w) (𝓝[>] 0) (𝓝 (sq4 w)) := by
  have hlow : Tendsto (fun a : ℝ => sq4 w - a ^ 2 / 12 * sq4 w ^ 2) (𝓝[>] 0) (𝓝 (sq4 w)) := by
    have h : Tendsto (fun a : ℝ => sq4 w - a ^ 2 / 12 * sq4 w ^ 2) (𝓝 0)
        (𝓝 (sq4 w - (0 : ℝ) ^ 2 / 12 * sq4 w ^ 2)) :=
      ((continuous_const.sub (((continuous_pow 2).div_const 12).mul continuous_const)).tendsto 0)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul,
      sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have := (symbol_gap ha w).2
    linarith
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact symbol_le ha w

lemma combined_tendsto (u v m1 m2 l2 : ℝ) (k p q : Fin 4 → ℝ) :
    Tendsto (fun a => combined a u v m1 m2 l2 k p q) (𝓝[>] 0)
      (𝓝 (combinedC u v m1 m2 l2 k p q)) := by
  unfold combined combinedC
  exact ((((symbol_tendsto _).add_const m1).const_mul u).add
    (((symbol_tendsto _).add_const m2).const_mul v)).add
      (((symbol_tendsto _).add_const l2).const_mul (1 - u - v))

/-- The near bound: inside a fixed radius the kernel is bounded by the mass part. -/
lemma bound_near {c Δ0 R x X W : ℝ} (hc : 0 ≤ c) (hΔ0 : 0 < Δ0) (hx0 : 0 ≤ x) (hxR : x ≤ R)
    (hX : Δ0 ≤ X) (hW : W ≤ c * (1 + x)) :
    W / X ^ 3 ≤ c * (1 + R) ^ 6 / Δ0 ^ 3 / (1 + x) ^ 5 := by
  have hX0 : 0 < X := lt_of_lt_of_le hΔ0 hX
  have h1 : W / X ^ 3 ≤ c * (1 + x) / Δ0 ^ 3 := by
    rcases le_or_gt W 0 with hW0 | hW0
    · exact (div_nonpos_of_nonpos_of_nonneg hW0 (by positivity)).trans (by positivity)
    · calc W / X ^ 3 ≤ W / Δ0 ^ 3 :=
            div_le_div_of_nonneg_left hW0.le (by positivity) (pow_le_pow_left₀ hΔ0.le hX 3)
        _ ≤ c * (1 + x) / Δ0 ^ 3 := div_le_div_of_nonneg_right hW (by positivity)
  refine h1.trans ?_
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : (1 + x) ^ 5 ≤ (1 + R) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
  have hx1 : 1 + x ≤ 1 + R := by linarith
  have hR : 0 ≤ 1 + R := by linarith
  have := mul_le_mul hx1 h5 (by positivity) hR
  have hc' : 0 ≤ c * Δ0 ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this hc']

/-- The far bound: outside radius one, with the combined denominator at least `x²/(4π²)`. -/
lemma bound_far {c x X W : ℝ} (hc : 0 ≤ c) (hx1 : 1 ≤ x) (hX : x ^ 2 / (4 * π ^ 2) ≤ X)
    (hW : W ≤ c * (1 + x)) :
    W / X ^ 3 ≤ 4096 * π ^ 6 * c / (1 + x) ^ 5 := by
  have hY : 0 < x ^ 2 / (4 * π ^ 2) := by positivity
  have hX0 : 0 < X := lt_of_lt_of_le hY hX
  have h1 : W / X ^ 3 ≤ c * (1 + x) / (x ^ 2 / (4 * π ^ 2)) ^ 3 := by
    rcases le_or_gt W 0 with hW0 | hW0
    · exact (div_nonpos_of_nonpos_of_nonneg hW0 (by positivity)).trans (by positivity)
    · calc W / X ^ 3 ≤ W / (x ^ 2 / (4 * π ^ 2)) ^ 3 :=
            div_le_div_of_nonneg_left hW0.le (pow_pos hY 3) (pow_le_pow_left₀ hY.le hX 3)
        _ ≤ c * (1 + x) / (x ^ 2 / (4 * π ^ 2)) ^ 3 :=
            div_le_div_of_nonneg_right hW (by positivity)
  refine h1.trans ?_
  have e : (x ^ 2 / (4 * π ^ 2)) ^ 3 * (64 * π ^ 6) = x ^ 6 := by
    rw [div_pow, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    ring
  rw [div_le_div_iff₀ (pow_pos hY 3) (by positivity)]
  have h6 : (1 + x) ^ 6 ≤ (2 * x) ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
  have hπ : 0 ≤ π ^ 6 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h6 (mul_nonneg hc hπ), e]

/-- **The substrate's vertex integral is the continuum's.** For weights on the simplex, a positive
mass part, and any substrate numerator `w a` that tends to `w₀` pointwise and is bounded by
`c (1 + |k|)` (a constant or linear Dirac numerator, e.g. `sin(a k)/a`), the zone integral of
`w a / combined³` tends to the continuum's `∫_{ℝ⁴} w₀ / combinedC³` as the spacing goes to zero. -/
theorem vertex_tendsto {u v m1 m2 l2 c : ℝ} {p q : Mom} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v ≤ 1) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hl : 0 ≤ l2)
    (hΔ0 : 0 < u * m1 + v * m2 + (1 - u - v) * l2) (hc : 0 ≤ c)
    (w : ℝ → Mom → ℝ) (w0 : Mom → ℝ) (hwm : ∀ a, AEStronglyMeasurable (w a) volume)
    (hwb : ∀ a k, |w a k| ≤ c * (1 + ‖k‖))
    (hwt : ∀ k, Tendsto (fun a => w a k) (𝓝[>] 0) (𝓝 (w0 k))) :
    Tendsto (fun a => ∫ k in zoneSet a,
        w a k / combined a u v m1 m2 l2 (fun i => k i) (fun i => p i) (fun i => q i) ^ 3)
      (𝓝[>] 0)
      (𝓝 (∫ k, w0 k / combinedC u v m1 m2 l2 (fun i => k i) (fun i => p i) (fun i => q i) ^ 3)) := by
  set Δ0 := u * m1 + v * m2 + (1 - u - v) * l2 with hΔ0def
  set P := ‖p‖ + ‖q‖ with hPdef
  set R := 2 * π * P + 1 with hRdef
  have hw : 0 ≤ 1 - u - v := by linarith
  have hP0 : 0 ≤ P := add_nonneg (norm_nonneg p) (norm_nonneg q)
  have hpP : ‖p‖ ≤ P := by linarith [norm_nonneg q]
  have hqP : ‖q‖ ≤ P := by linarith [norm_nonneg p]
  have hR1 : 1 ≤ R := by
    have h2 : 0 ≤ 2 * π * P := by positivity
    linarith
  -- the substrate denominator is at least the mass part
  have hlow : ∀ a (k : Mom),
      Δ0 ≤ combined a u v m1 m2 l2 (fun i => k i) (fun i => p i) (fun i => q i) := by
    intro a k
    have h1 := symbol_nonneg a (fun i => k i + p i)
    have h2 := symbol_nonneg a (fun i => k i + q i)
    have h0 := symbol_nonneg a (fun i => k i)
    have e : combined a u v m1 m2 l2 (fun i => k i) (fun i => p i) (fun i => q i) =
        u * symbol a (fun i => k i + p i) + v * symbol a (fun i => k i + q i) +
          (1 - u - v) * symbol a (fun i => k i) + (u * m1 + v * m2 + (1 - u - v) * l2) := by
      simp only [combined]; ring
    rw [e, hΔ0def]
    linarith only [mul_nonneg hu h1, mul_nonneg hv h2, mul_nonneg hw h0]
  have hlowC : ∀ k : Mom,
      Δ0 ≤ combinedC u v m1 m2 l2 (fun i => k i) (fun i => p i) (fun i => q i) := by
    intro k
    have h1 := sq4_nonneg (fun i => k i + p i)
    have h2 := sq4_nonneg (fun i => k i + q i)
    have h0 := sq4_nonneg (fun i => k i)
    have e : combinedC u v m1 m2 l2 (fun i => k i) (fun i => p i) (fun i => q i) =
        u * sq4 (fun i => k i + p i) + v * sq4 (fun i => k i + q i) +
          (1 - u - v) * sq4 (fun i => k i) + (u * m1 + v * m2 + (1 - u - v) * l2) := by
      simp only [combinedC]; ring
    rw [e, hΔ0def]
    linarith only [mul_nonneg hu h1, mul_nonneg hv h2, mul_nonneg hw h0]
  -- the integrand family on all of ℝ⁴
  set F : ℝ → Mom → ℝ := fun a => (zoneSet a).indicator (fun k =>
    w a k / combined a u v m1 m2 l2 (fun i => k i) (fun i => p i) (fun i => q i) ^ 3) with hFdef
  have hF : ∀ a, (∫ k in zoneSet a,
      w a k / combined a u v m1 m2 l2 (fun i => k i) (fun i => p i) (fun i => q i) ^ 3) =
        ∫ k, F a k := fun a => (integral_indicator (measurableSet_zoneSet a)).symm
  simp_rw [hF]
  set K := c * (1 + R) ^ 6 / Δ0 ^ 3 + 4096 * π ^ 6 * c with hKdef
  have hK : 0 ≤ K := by positivity
  have hrpow : ∀ k : Mom, (1 + ‖k‖) ^ (-(5 : ℝ)) = ((1 + ‖k‖) ^ 5)⁻¹ := fun k => by
    rw [Real.rpow_neg (by positivity)]
    norm_cast
  have hbound_int : Integrable (fun k : Mom => K * ((1 + ‖k‖) ^ 5)⁻¹) volume := by
    have h := (integrable_one_add_norm (E := Mom) (μ := volume) (r := 5)
      (by rw [finrank_euclideanSpace_fin]; norm_num)).const_mul K
    refine h.congr (Filter.Eventually.of_forall fun k => ?_)
    simp only [hrpow]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun k : Mom => K * ((1 + ‖k‖) ^ 5)⁻¹) ?_ ?_ hbound_int ?_
  · -- measurability
    refine Filter.Eventually.of_forall fun a => ?_
    have hc' : Continuous fun k : Mom =>
        combined a u v m1 m2 l2 (fun i => k i) (fun i => p i) (fun i => q i) := by
      unfold combined symbol rk; fun_prop
    exact (((hwm a).aemeasurable.div (hc'.measurable.pow_const 3).aemeasurable).indicator
      (measurableSet_zoneSet a)).aestronglyMeasurable
  · -- the uniform bound
    filter_upwards [self_mem_nhdsWithin] with a ha
    refine Filter.Eventually.of_forall fun k => ?_
    simp only [hFdef]
    by_cases hk : k ∈ zoneSet a
    · rw [Set.indicator_of_mem hk, Real.norm_eq_abs, abs_div,
        abs_of_pos (pow_pos (lt_of_lt_of_le hΔ0 (hlow a k)) 3)]
      have hW := hwb a k
      have hx0 := norm_nonneg k
      have hinv : 0 ≤ ((1 + ‖k‖) ^ 5)⁻¹ := by positivity
      rcases le_or_gt ‖k‖ R with hkR | hkR
      · have h := bound_near hc hΔ0 hx0 hkR (hlow a k) hW
        calc |w a k| / _ ≤ c * (1 + R) ^ 6 / Δ0 ^ 3 / (1 + ‖k‖) ^ 5 := h
          _ = c * (1 + R) ^ 6 / Δ0 ^ 3 * ((1 + ‖k‖) ^ 5)⁻¹ := by rw [div_eq_mul_inv]
          _ ≤ K * ((1 + ‖k‖) ^ 5)⁻¹ := by
              apply mul_le_mul_of_nonneg_right _ hinv
              have : 0 ≤ 4096 * π ^ 6 * c := by positivity
              linarith
      · have hkP : 2 * π * P ≤ ‖k‖ := by linarith
        have hfar := combined_lower_uniform ha hu hv huv hm1 hm2 hl hk hpP hqP hkP
        have h := bound_far hc (by linarith) hfar hW
        calc |w a k| / _ ≤ 4096 * π ^ 6 * c / (1 + ‖k‖) ^ 5 := h
          _ = 4096 * π ^ 6 * c * ((1 + ‖k‖) ^ 5)⁻¹ := by rw [div_eq_mul_inv]
          _ ≤ K * ((1 + ‖k‖) ^ 5)⁻¹ := by
              apply mul_le_mul_of_nonneg_right _ hinv
              have : 0 ≤ c * (1 + R) ^ 6 / Δ0 ^ 3 := by positivity
              linarith
    · rw [Set.indicator_of_notMem hk, norm_zero]
      positivity
  · -- the pointwise limit
    refine Filter.Eventually.of_forall fun k => ?_
    have hlim : Tendsto (fun a => w a k /
        combined a u v m1 m2 l2 (fun i => k i) (fun i => p i) (fun i => q i) ^ 3) (𝓝[>] 0)
        (𝓝 (w0 k / combinedC u v m1 m2 l2 (fun i => k i) (fun i => p i) (fun i => q i) ^ 3)) :=
      (hwt k).div ((combined_tendsto u v m1 m2 l2 _ _ _).pow 3)
        (pow_pos (lt_of_lt_of_le hΔ0 (hlowC k)) 3).ne'
    refine hlim.congr' ?_
    have hb : (0 : ℝ) < 2 / (‖k‖ + 1) := by positivity
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds]
      with a ha hab
    have hzone : k ∈ zoneSet a := by
      apply ball_sub_zone ha
      show a ^ 2 * ‖k‖ ^ 2 ≤ 6
      have h1 : a * (‖k‖ + 1) < 2 := by
        rw [lt_div_iff₀ (by positivity)] at hab; linarith
      have h2 : a * ‖k‖ ≤ 2 := by nlinarith [norm_nonneg k, (show (0:ℝ) < a from ha).le]
      have h3 : 0 ≤ a * ‖k‖ := mul_nonneg (show (0:ℝ) < a from ha).le (norm_nonneg k)
      nlinarith
    simp only [hFdef]
    rw [Set.indicator_of_mem hzone]

end PMAction.SubstrateLimit
