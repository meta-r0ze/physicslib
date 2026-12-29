import PMCosmology.Sky.Differences
import PMCosmology.Sky.Observer
import E8Transitions.OwnRoute

/-!
# One law for both accounts

Account A: nodes keep their steps and move apart, with no load. Account B: `3H² = ρ + Λ`, for a measure that changes (`TwoAccounts`). Now let the nodes of A pull each other. A length `x` between them then falls by the rule
of `Differences.patch`: `x'' = Λx/3 − N/(6x²)`.

* `energy_kept`: then `v² − N/(3x) − Λx²/3` is one number `E` for all time. It is what is left of the steps after the pull.
* `one_law`: **so `3H² = ρ + Λ + 3E/x²`.** Both accounts are cases of it.

| Case | Law | Account |
| --- | --- | --- |
| No load, `Λ = 0` | `x` in proportion to time (`only_motion`) | A |
| `E = 0` | `3H² = ρ + Λ` (`only_stretch`) | B |

So as laws for a length they differ in two numbers only: A has no load, and B has nothing left over. In B this comes from slices that are flat and alike everywhere (`Alike.alike_form`).

**What a load does.** With `Λ = 0`:
* `slowing_between`: the slowing is between `0` and `1/2`. It is never negative. `slowing_fades`: with `E > 0` it goes to `0`, so A is what is left at late times.
* `age_between`: from one place, **the rate times the age is between `2/3` and `1`**, for each load and each `E ≥ 0`. `Falls` asks for the law at each time after the start. There is such a growth for each `E ≥ 0` (`PMCosmology.LoadCurve.falls_open`, `falls_flat`) and none for `E < 0` with a load (`PMCosmology.LoadCurve.ends`).

**On nodes.** `equal_pull`: nodes at equal distances with the centre at zero, that pull as the inverse square, move by this law and keep their shape. `tetra`: the four corners of a seed are such nodes.

**How many places?** `eleven`: the settled ticks have eleven different steps in space. `few_places`: so single nodes that start at one place and keep their ticks are at eleven places at most, however many they are.
**They cannot be a sky.** The things that move apart in a sky have to be records, which have more speeds (`ParticleSubstrate.Packet`).

**Premise:** nodes pull each other as the inverse square. The static round load of `E8Action.CapacityMetric` has such a potential. That this holds at each tick for loads that move in any way is `MovingPull.load_now`: the part of gravity that reads the load has no difference in time.
-/

noncomputable section
open Filter Topology Finset
namespace PMCosmology.OneLaw
open E8Transitions
open Differences Observer

/-- A length that falls by the rule of a round patch, after the time `t₀`. -/
structure Falls (x v : ℝ → ℝ) (N Λ t₀ : ℝ) : Prop where
  pos : ∀ t, t₀ < t → 0 < x t
  moves : ∀ t, t₀ < t → HasDerivAt x (v t) t
  pulled : ∀ t, t₀ < t → HasDerivAt v (patch Λ N (x t)) t

/-- What is left of the steps after the pull. -/
def energy (N Λ x v : ℝ) : ℝ := v ^ 2 - N / (3 * x) - Λ * x ^ 2 / 3

variable {x v : ℝ → ℝ} {N Λ t₀ : ℝ}

theorem const_after {f : ℝ → ℝ} (h : ∀ t, t₀ < t → HasDerivAt f 0 t) : ∃ c, ∀ t, t₀ < t → f t = c := by
  refine ⟨f (t₀ + 1), fun t ht => ?_⟩
  refine (convex_Ioi t₀).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (fun s hs => (h s hs).differentiableAt.differentiableWithinAt) (fun s hs => ?_) ht (by simp)
  rw [fderivWithin_eq_fderiv (isOpen_Ioi.uniqueDiffWithinAt hs) (h s hs).differentiableAt]
  ext; simp [(h s hs).deriv]

/-- **One number is kept.** -/
theorem energy_kept (h : Falls x v N Λ t₀) : ∃ E, ∀ t, t₀ < t → energy N Λ (x t) (v t) = E := by
  refine const_after fun t ht => ?_
  have p := (h.pos t ht).ne'
  have a := ((h.pulled t ht).fun_pow 2).fun_sub ((hasDerivAt_const t N).fun_div ((h.moves t ht).const_mul 3) (mul_ne_zero three_ne_zero p))
  have b := a.fun_sub ((((h.moves t ht).fun_pow 2).const_mul Λ).div_const 3)
  refine b.congr_deriv ?_
  unfold patch
  push_cast
  field_simp
  ring

/-- **One law.** -/
theorem one_law {x v : ℝ} (hx : x ≠ 0) (N Λ : ℝ) : 3 * (v / x) ^ 2 = N / x ^ 3 + Λ + 3 * energy N Λ x v / x ^ 2 := by
  unfold energy; field_simp; ring

/-- **Account A** is the case with no load. -/
theorem only_motion (h : Falls x v 0 0 t₀) : ∃ A c, ∀ t, t₀ < t → v t = c ∧ x t = A + c * t := by
  obtain ⟨c, hc⟩ := const_after (f := v) fun t ht => (h.pulled t ht).congr_deriv (by simp [patch])
  obtain ⟨A, hA⟩ := const_after (f := fun t => x t - c * t) fun t ht => ((h.moves t ht).fun_sub ((hasDerivAt_id' t).const_mul c)).congr_deriv (by rw [hc t ht]; ring)
  exact ⟨A, c, fun t ht => ⟨hc t ht, by linarith [hA t ht]⟩⟩

/-- **Account B** is the case with nothing left over. -/
theorem only_stretch {x v : ℝ} (hx : x ≠ 0) (N Λ : ℝ) : energy N Λ x v = 0 ↔ 3 * (v / x) ^ 2 = N / x ^ 3 + Λ := by
  rw [one_law hx N Λ]
  constructor
  · intro h; rw [h]; simp
  · intro h
    have : 3 * energy N Λ x v / x ^ 2 = 0 := by linarith
    simpa [hx] using this

/-- The slowing of a length that falls with no `Λ`. -/
def slows (N x v : ℝ) : ℝ := -(x * patch 0 N x) / v ^ 2

/-- **A load only slows**, by at most `1/2`. -/
theorem slowing_between {x v N : ℝ} (hx : 0 < x) (hv : 0 < v) (hN : 0 ≤ N) (hE : 0 ≤ energy N 0 x v) : 0 ≤ slows N x v ∧ slows N x v ≤ 1 / 2 := by
  have e : slows N x v = N / (6 * x) / v ^ 2 := by unfold slows patch; field_simp; ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have : N / (6 * x) = N / (3 * x) / 2 := by field_simp; ring
  unfold energy at hE
  rw [this]; linarith

/-- **The slowing fades** as the length grows, if something is left over. -/
theorem slowing_fades {x v : ℝ → ℝ} {N E : ℝ} (hE : 0 < E) (kept : ∀ᶠ t in atTop, energy N 0 (x t) (v t) = E) (grow : Tendsto x atTop atTop) :
    Tendsto (fun t => v t ^ 2) atTop (𝓝 E) ∧ Tendsto (fun t => slows N (x t) (v t)) atTop (𝓝 0) := by
  have z (c : ℝ) (hc : 0 < c) : Tendsto (fun t => N / (c * x t)) atTop (𝓝 0) := (grow.const_mul_atTop hc).const_div_atTop N
  have a : Tendsto (fun t => v t ^ 2) atTop (𝓝 E) := by
    have := (z 3 three_pos).const_add E
    rw [add_zero] at this
    refine this.congr' (kept.mono fun t h => ?_)
    unfold energy at h; linarith
  refine ⟨a, ?_⟩
  have := (z 6 (by norm_num)).div a hE.ne'
  rw [zero_div] at this
  refine this.congr' ((grow.eventually_gt_atTop 0).mono fun t h => ?_)
  simp only [slows, patch, Pi.div_apply]
  field_simp
  ring

/-- **From one place the rate times the age is between `2/3` and `1`.** `x / v` is the inverse of the rate. -/
theorem age_between (h : Falls x v N 0 0) (hN : 0 ≤ N) (hv : ∀ t, 0 < t → 0 < v t) (hE : ∀ t, 0 < t → 0 ≤ energy N 0 (x t) (v t))
    (start : Tendsto (fun t => x t / v t) (𝓝[>] 0) (𝓝 0)) {t : ℝ} (ht : 0 < t) : 2 / 3 ≤ t * v t / x t ∧ t * v t / x t ≤ 1 := by
  have d (t : ℝ) (ht : 0 < t) : HasDerivAt (fun t => x t / v t) (1 + slows N (x t) (v t)) t := by
    have p := (hv t ht).ne'
    refine ((h.moves t ht).fun_div (h.pulled t ht) p).congr_deriv ?_
    unfold slows; field_simp; ring
  have q (t : ℝ) (ht : 0 < t) := slowing_between (h.pos t ht) (hv t ht) hN (hE t ht)
  have up (f f' : ℝ → ℝ) (hf : ∀ t, 0 < t → HasDerivAt f (f' t) t) (pos : ∀ t, 0 < t → 0 ≤ f' t) (z : Tendsto f (𝓝[>] 0) (𝓝 0)) : 0 ≤ f t := by
    have m : MonotoneOn f (Set.Ioi 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (fun t ht => (hf t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
      · rw [interior_Ioi] at ht; exact (hf t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Ioi] at ht; rw [(hf t ht).deriv]; exact pos t ht
    refine le_of_tendsto z ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    exact m hs.1 ht hs.2.le
  have id0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have a := up (fun t => x t / v t - t) _ (fun t ht => (d t ht).fun_sub (hasDerivAt_id' t)) (fun t ht => by linarith [(q t ht).1]) (by simpa using start.sub id0)
  have b := up (fun t => 3 / 2 * t - x t / v t) _ (fun t ht => ((hasDerivAt_id' t).const_mul (3 / 2)).fun_sub (d t ht)) (fun t ht => by linarith [(q t ht).2]) (by simpa using (id0.const_mul (3 / 2)).sub start)
  have px := h.pos t ht
  have pv := hv t ht
  simp only [sub_nonneg] at a b
  rw [le_div_iff₀ pv] at a
  rw [div_le_iff₀ pv] at b
  exact ⟨by rw [le_div_iff₀ px]; linarith, by rw [div_le_one px]; exact a⟩

/-! ## On nodes -/

/-- **Nodes at equal distances keep their shape.** At the scale `s` the pull of all the others, as the inverse square, points to the centre and is `−(n m / d³) / s²` times the place. -/
theorem equal_pull {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℝ W] {y : ι → W} {d s : ℝ} (hd : 0 < d) (hs : 0 < s) (eq : ∀ i j, i ≠ j → ‖y j - y i‖ = d)
    (centre : ∑ i, y i = 0) (m : ℝ) (i : ι) :
    ∑ j, (m / ‖s • y j - s • y i‖ ^ 3) • (s • y j - s • y i) = (-(Fintype.card ι * m / d ^ 3) / s ^ 2) • y i := by
  have t (j : ι) : (m / ‖s • y j - s • y i‖ ^ 3) • (s • y j - s • y i) = (m / (d ^ 3 * s ^ 2)) • (y j - y i) := by
    by_cases h : i = j
    · simp [h]
    · rw [← smul_sub, norm_smul, eq i j h, Real.norm_of_nonneg hs.le, smul_smul]
      congr 1
      field_simp
  rw [sum_congr rfl fun j _ => t j, ← smul_sum, sum_sub_distrib, centre, sum_const, card_univ, zero_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_neg, smul_smul, ← neg_smul]
  congr 1
  field_simp

open Space OwnRoute in
/-- **The four corners of a seed** are such nodes: their distances are `√2` hops, and the centre stands still. -/
theorem tetra : (∀ i j, i ≠ j → ‖point (own j) - point (own i)‖ = √2) ∧ ∑ i, point (own i) = 0 := by
  constructor
  · have f : ∀ i j, i ≠ j → far (own j - own i) = 8 := by decide +kernel
    intro i j h
    rw [← point_sub, ← Real.sqrt_sq (norm_nonneg _), point_far, f i j h]
    norm_num
  · have f : place (∑ i, own i) = 0 := by decide +kernel
    have g : ∑ i, point (own i) = point (∑ i, own i) := by simp [Fin.sum_univ_four, point_add]
    rw [g]
    ext k
    simp [point, f]

open Space TickSpeeds in
/-- **Eleven steps in space.** -/
theorem eleven : (ticks.map place).toFinset.card = 11 := by decide +kernel

open Space TickSpeeds E8Action.ClockRing in
/-- **Few places.** Nodes that start at one place and keep their settled ticks are at eleven places at most, at each time. -/
theorem few_places {ι : Type*} (x : V) (r : ι → V) (hr : ∀ i, r i ∈ ticks) (n : ℕ) : (Set.range fun i => place (x + n • r i)).ncard ≤ 11 := by
  classical
  have s : (Set.range fun i => place (x + n • r i)) ⊆ (((ticks.map place).toFinset.image fun p => place x + (n : ℤ) • p : Finset _) : Set _) := by
    rintro _ ⟨i, rfl⟩
    simp only [coe_image, Set.mem_image, mem_coe, List.mem_toFinset, List.mem_map]
    exact ⟨place (r i), ⟨r i, hr i, rfl⟩, by rw [place_add, place_nsmul]⟩
  refine (Set.ncard_le_ncard s (finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact card_image_le.trans eleven.le

end PMCosmology.OneLaw
