import E8Transitions.Region
import E8Transitions.Differences

/-!
# The smallest state

A least discrete cost (`PersistenceMechanics.Growth.orbit_minimum`) need
not give a smooth minimum of size. `no_turn` assumes a positive differentiable
size on the real line diverging at both ends and the quotient law everywhere.
At a stopped clock the quotient has no operational meaning. `stopped_turn`
shows why clearing denominators there changes the conclusion.

`room` bounds load. It implies saturation only if equality is attained.
-/

noncomputable section
namespace E8Transitions.Smallest
open Filter Topology

/-- The everywhere-defined flat quotient law excludes a smooth minimum under these hypotheses. `clock t` is what a tick is worth at `t`. -/
theorem no_turn {a a₁ : ℝ → ℝ} {N Λ : ℝ} (hN : 0 < N) (pos : ∀ t, 0 < a t)
    (ha : ∀ t, HasDerivAt a (a₁ t) t) (future : Tendsto a atTop atTop) (past : Tendsto a atBot atTop)
    {clock : ℝ → ℝ} (law : ∀ t, 3 * (a₁ t / (clock t * a t)) ^ 2 = N / a t ^ 3 + Λ) : False := by
  have hΛ : 0 ≤ Λ := Region.lambda_nonneg (H := fun t => a₁ t / (clock t * a t)) future (.of_forall law)
  have hc : Continuous a := continuous_iff_continuousAt.2 fun t => (ha t).continuousAt
  have big : Tendsto a (cocompact ℝ) atTop := by
    rw [cocompact_eq_atBot_atTop]; exact past.sup future
  obtain ⟨t, ht⟩ := hc.exists_forall_le big
  have h0 : a₁ t = 0 := IsLocalMin.hasDerivAt_eq_zero (.of_forall ht) (ha t)
  have := law t
  have hp : 0 < N / a t ^ 3 := div_pos hN (pow_pos (pos t) 3)
  rw [h0, zero_div, zero_pow two_ne_zero, mul_zero] at this
  linarith

/-- Size 1+t² turns at zero. With load 3 and Λ zero, the cleared
equation holds even there because the clock |2t|√a stops. -/
theorem stopped_turn (t : ℝ) :
    let a := 1 + t^2
    let clock := |2*t| * Real.sqrt a
    HasDerivAt (fun x : ℝ => 1 + x^2) (2*t) t ∧
      (clock = 0 ↔ t = 0) ∧ 3 * (2*t)^2 = (3 / a^3) * (clock * a)^2 := by
  dsimp
  refine ⟨by simpa using ((hasDerivAt_id' t).pow 2).const_add 1, ?_, ?_⟩
  · have h : 0 < Real.sqrt (1 + t^2) := by positivity
    simp [mul_eq_zero, h.ne']
  · rw [mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
    have h : 0 < 1 + t^2 := by positivity
    field_simp

/-- **A turn needs a bend.** Where `H = 0` the bend carries the whole budget. -/
theorem turn_needs_bend {a ρ Λ k : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hΛ : 0 ≤ Λ)
    (law : 3 * (0 : ℝ) ^ 2 = ρ + Λ - 3 * k / a ^ 2) : 3 * k / a ^ 2 = ρ + Λ ∧ 0 < k := by
  have h : 3 * k / a ^ 2 = ρ + Λ := by linarith
  refine ⟨h, ?_⟩
  have : 0 < 3 * k / a ^ 2 := by rw [h]; linarith
  have := (div_pos_iff_of_pos_right (pow_pos ha 2)).mp this
  linarith

/-- **A smallest size needs `ρ ≤ 2Λ`.** At a smallest size the size does not bend down, and the patch rule
`a'' = Λa/3 - N/(6a²)` then bounds the density. -/
theorem turn_needs_lambda {a N Λ : ℝ} (ha : 0 < a) (up : 0 ≤ Differences.patch Λ N a) :
    N / a ^ 3 ≤ 2 * Λ := by
  have e : Differences.patch Λ N a = a / 6 * (2 * Λ - N / a ^ 3) := by
    unfold Differences.patch; field_simp; ring
  rw [e] at up
  have := nonneg_of_mul_nonneg_right up (by positivity : (0 : ℝ) < a / 6)
  linarith

/-- **A load needs room.** Sites that hold at most `ν` each hold at most `ν n` together, with equality only if
every site is full. -/
theorem room {n : ℕ} {ν : ℝ} (K : Fin n → ℝ) (cap : ∀ i, K i ≤ ν) :
    ∑ i, K i ≤ n * ν ∧ (∑ i, K i = n * ν → ∀ i, K i = ν) := by
  have h : ∑ i, K i ≤ ∑ _i : Fin n, ν := Finset.sum_le_sum fun i _ => cap i
  have c : ∑ _i : Fin n, ν = n * ν := by simp
  refine ⟨by rwa [c] at h, fun e i => ?_⟩
  rw [← c] at e
  exact (Finset.sum_eq_sum_iff_of_le fun i _ => cap i).mp e i (Finset.mem_univ i)

end E8Transitions.Smallest
