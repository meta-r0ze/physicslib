import E8Action.SubstrateLimit

/-!
# The vertex limit with moving parameters (shared step for B6 and B7)

`SubstrateLimit.vertex_tendsto` takes the vertex's masses and external momenta fixed. Two uses need
them to move with the spacing:

* B6 (the electron loop): the dressed photon is a sum of massive poles (`SpectralForm`); the photon
  mass of each pole is a substrate eigenvalue, which moves as the substrate is refined.
* B7 (the photonic two loop): an inner loop's external momentum is the outer loop's momentum, read
  at the same spacing.

`vertex_tendsto_param`: if the masses and momenta converge, stay in a bounded set, and keep a
positive mass floor, the substrate's vertex integral tends to the continuum's at the limiting
parameters. The domination is `combined_lower_uniform`, which depends on the parameters only
through those bounds. `symbol_tendsto_param` is the moving-argument form of `symbol_tendsto`.

This limit fixes the simplex weights. A spectral sum or outer loop still needs
control of its endpoints and tails and a justified exchange of limits.
-/

noncomputable section
namespace E8Action.VertexParam
open Real MeasureTheory Metric Set Filter Topology E8Action.LeadingLog E8Action.ZoneBound
  E8Action.FiniteKernel E8Action.MassiveKernel E8Action.ShiftedKernel E8Action.SubstrateLimit

/-- **The symbol at a moving argument.** -/
lemma symbol_tendsto_param {w : ℝ → Fin 4 → ℝ} {w' : Fin 4 → ℝ}
    (hw : Tendsto w (𝓝[>] 0) (𝓝 w')) :
    Tendsto (fun a => symbol a (w a)) (𝓝[>] 0) (𝓝 (sq4 w')) := by
  have hsq : Continuous sq4 := by unfold sq4; fun_prop
  have hs : Tendsto (fun a => sq4 (w a)) (𝓝[>] 0) (𝓝 (sq4 w')) := (hsq.tendsto w').comp hw
  have ha2 : Tendsto (fun a : ℝ => a ^ 2 / 12) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun a : ℝ => a ^ 2 / 12) (𝓝 0) (𝓝 ((0 : ℝ) ^ 2 / 12)) :=
      ((continuous_pow 2).div_const 12).tendsto 0
    rw [show (0 : ℝ) ^ 2 / 12 = 0 by norm_num] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hlow : Tendsto (fun a => sq4 (w a) - a ^ 2 / 12 * sq4 (w a) ^ 2) (𝓝[>] 0)
      (𝓝 (sq4 w')) := by
    have h := hs.sub (ha2.mul (hs.pow 2))
    rwa [zero_mul, sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hs ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have := (symbol_gap ha (w a)).2
    linarith
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact symbol_le ha (w a)

/-- A momentum read in coordinates converges with the momentum. -/
lemma shift_tendsto (k : Mom) {p : ℝ → Mom} {p' : Mom} (hp : Tendsto p (𝓝[>] 0) (𝓝 p')) :
    Tendsto (fun a => fun i => k i + p a i) (𝓝[>] 0) (𝓝 (fun i => k i + p' i)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.add ?_
  have hc : Continuous fun x : Mom => x i := by fun_prop
  exact (hc.tendsto p').comp hp

/-- **The vertex limit with moving parameters.** -/
theorem vertex_tendsto_param {u v c Δ0 P m1' m2' l2' : ℝ} {p' q' : Mom} (hu : 0 ≤ u)
    (hv : 0 ≤ v) (huv : u + v ≤ 1) (m1 m2 l2 : ℝ → ℝ) (p q : ℝ → Mom)
    (hm1 : ∀ a, 0 ≤ m1 a) (hm2 : ∀ a, 0 ≤ m2 a) (hl : ∀ a, 0 ≤ l2 a)
    (hΔ0 : 0 < Δ0) (hΔ : ∀ a, Δ0 ≤ u * m1 a + v * m2 a + (1 - u - v) * l2 a)
    (hP : ∀ a, ‖p a‖ ≤ P ∧ ‖q a‖ ≤ P)
    (hm1t : Tendsto m1 (𝓝[>] 0) (𝓝 m1')) (hm2t : Tendsto m2 (𝓝[>] 0) (𝓝 m2'))
    (hlt : Tendsto l2 (𝓝[>] 0) (𝓝 l2')) (hpt : Tendsto p (𝓝[>] 0) (𝓝 p'))
    (hqt : Tendsto q (𝓝[>] 0) (𝓝 q')) (hc : 0 ≤ c)
    (w : ℝ → Mom → ℝ) (w0 : Mom → ℝ) (hwm : ∀ a, AEStronglyMeasurable (w a) volume)
    (hwb : ∀ a k, |w a k| ≤ c * (1 + ‖k‖))
    (hwt : ∀ k, Tendsto (fun a => w a k) (𝓝[>] 0) (𝓝 (w0 k))) :
    Tendsto (fun a => ∫ k in zoneSet a, w a k / combined a u v (m1 a) (m2 a) (l2 a)
        (fun i => k i) (fun i => p a i) (fun i => q a i) ^ 3) (𝓝[>] 0)
      (𝓝 (∫ k, w0 k / combinedC u v m1' m2' l2' (fun i => k i) (fun i => p' i)
        (fun i => q' i) ^ 3)) := by
  have hw : 0 ≤ 1 - u - v := by linarith
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP 0).1
  set R := 2 * π * P + 1 with hRdef
  have hR1 : 1 ≤ R := by
    have h2 : 0 ≤ 2 * π * P := mul_nonneg (by positivity) hP0
    linarith
  have hKa : 0 ≤ c * (1 + R) ^ 6 / Δ0 ^ 3 :=
    div_nonneg (mul_nonneg hc (pow_nonneg (by linarith) 6)) (pow_pos hΔ0 3).le
  set K := c * (1 + R) ^ 6 / Δ0 ^ 3 + 4096 * π ^ 6 * c with hKdef
  have hK : 0 ≤ K := add_nonneg hKa (by positivity)
  have hlow : ∀ a (k : Mom), Δ0 ≤ combined a u v (m1 a) (m2 a) (l2 a) (fun i => k i)
      (fun i => p a i) (fun i => q a i) := by
    intro a k
    have h1 := symbol_nonneg a (fun i => k i + p a i)
    have h2 := symbol_nonneg a (fun i => k i + q a i)
    have h0 := symbol_nonneg a (fun i => k i)
    have e : combined a u v (m1 a) (m2 a) (l2 a) (fun i => k i) (fun i => p a i)
        (fun i => q a i) = u * symbol a (fun i => k i + p a i) +
          v * symbol a (fun i => k i + q a i) + (1 - u - v) * symbol a (fun i => k i) +
            (u * m1 a + v * m2 a + (1 - u - v) * l2 a) := by
      simp only [combined]; ring
    rw [e]
    linarith only [mul_nonneg hu h1, mul_nonneg hv h2, mul_nonneg hw h0, hΔ a]
  have hΔ' : 0 < u * m1' + v * m2' + (1 - u - v) * l2' :=
    hΔ0.trans_le (ge_of_tendsto (((hm1t.const_mul u).add (hm2t.const_mul v)).add
      (hlt.const_mul (1 - u - v))) (Eventually.of_forall hΔ))
  have hlowC : ∀ k : Mom, 0 < combinedC u v m1' m2' l2' (fun i => k i) (fun i => p' i)
      (fun i => q' i) := by
    intro k
    have h1 := sq4_nonneg (fun i => k i + p' i)
    have h2 := sq4_nonneg (fun i => k i + q' i)
    have h0 := sq4_nonneg (fun i => k i)
    have e : combinedC u v m1' m2' l2' (fun i => k i) (fun i => p' i) (fun i => q' i) =
        u * sq4 (fun i => k i + p' i) + v * sq4 (fun i => k i + q' i) +
          (1 - u - v) * sq4 (fun i => k i) + (u * m1' + v * m2' + (1 - u - v) * l2') := by
      simp only [combinedC]; ring
    rw [e]
    linarith only [mul_nonneg hu h1, mul_nonneg hv h2, mul_nonneg hw h0, hΔ']
  refine zone_dct (fun a k => w a k / combined a u v (m1 a) (m2 a) (l2 a) (fun i => k i)
    (fun i => p a i) (fun i => q a i) ^ 3) _ hK ?_ ?_ ?_
  · intro a
    have hc' : Continuous fun k : Mom => combined a u v (m1 a) (m2 a) (l2 a) (fun i => k i)
        (fun i => p a i) (fun i => q a i) := by
      unfold combined symbol rk; fun_prop
    exact ((hwm a).aemeasurable.div (hc'.measurable.pow_const 3).aemeasurable).aestronglyMeasurable
  · intro a ha k hk
    show |w a k / combined a u v (m1 a) (m2 a) (l2 a) (fun i => k i) (fun i => p a i)
      (fun i => q a i) ^ 3| ≤ K / (1 + ‖k‖) ^ 5
    have hX0 := lt_of_lt_of_le hΔ0 (hlow a k)
    rw [abs_div, abs_of_pos (pow_pos hX0 3)]
    have hW := hwb a k
    have hx0 := norm_nonneg k
    rcases le_or_gt ‖k‖ R with hkR | hkR
    · have h := bound_near hc hΔ0 hx0 hkR (hlow a k) hW
      refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      have : 0 ≤ 4096 * π ^ 6 * c := by positivity
      linarith
    · have hkP : 2 * π * P ≤ ‖k‖ := by linarith
      have hfar := combined_lower_uniform ha hu hv huv (hm1 a) (hm2 a) (hl a) hk (hP a).1
        (hP a).2 hkP
      have h := bound_far hc (by linarith) hfar hW
      refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      linarith
  · intro k
    have hcomb : Tendsto (fun a => combined a u v (m1 a) (m2 a) (l2 a) (fun i => k i)
        (fun i => p a i) (fun i => q a i)) (𝓝[>] 0)
        (𝓝 (combinedC u v m1' m2' l2' (fun i => k i) (fun i => p' i) (fun i => q' i))) := by
      unfold combined combinedC
      exact ((((symbol_tendsto_param (shift_tendsto k hpt)).add hm1t).const_mul u).add
        (((symbol_tendsto_param (shift_tendsto k hqt)).add hm2t).const_mul v)).add
          (((symbol_tendsto _).add hlt).const_mul (1 - u - v))
    exact (hwt k).div (hcomb.pow 3) (pow_pos (hlowC k) 3).ne'

end E8Action.VertexParam
