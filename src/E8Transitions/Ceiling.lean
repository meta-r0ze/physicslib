import E8Transitions.Spread
import E8Transitions.Growth

/-!
# Is there room for a constant rate?

`Growth.expansion_law` leaves one constant, `Λ`. If it is more than zero, distances grow by a fixed share in each unit of time, for ever. Can distances on E8 do this?

**New nodes do not help.** A new node starts at one step from an old one.
* `from_start`: so each node, old or new, is within `n` hops of a start after `n` ticks.
* `births_no_faster`: any two are at most `D + 2n` hops apart, for each number of births. So **distances on E8 grow in proportion to time at most, with births or without.**

**So there is no constant rate.**
* `no_steady_rate`: a length that stays below a straight line cannot keep a rate above a fixed `h > 0`.
* `lambda_not_pos`: with `3H² = ρ + Λ` and a load that is not negative, `Λ ≤ 0`. `lambda_zero`: if the load thins out to nothing, **`Λ = 0`**.

**Speeding up can happen, and it has a top.** `speed_has_top`: while a length never slows, its speed stays below that of the line. So speeding up fades.
* `trades_keep_rate`: nodes that give their steps to each other, at any distance, keep the sum of the squares of the relative steps. So the speed at late times is the same as before.

**The one way out.** The length would have to be other than the distance on E8. The lattice cannot be stretched: its shortest message is `2` and its cell is `1`. So a length that grows faster is not one of E8, or the rulers get shorter.

| Premise | Used for |
| --- | --- |
| Each step is one forward message of the least cost | One hop for each tick |
| A new node is one step from an old one | Births |
| The length `a` is a distance on E8 | `Λ` |
-/

noncomputable section
open Filter Topology
namespace E8Transitions.Ceiling
open E8Action.ClockRing Space

/-- Places that are taken at each tick. A place is taken only if a node was one step before it. Nodes can come and go. -/
def Taken (S : ℕ → Set V) : Prop := ∀ n, ∀ y ∈ S (n + 1), ∃ x ∈ S n, Forward (y - x)

/-- **Each node is near a start.** -/
theorem from_start {S : ℕ → Set V} (h : Taken S) (n : ℕ) : ∀ y ∈ S n, ∃ x ∈ S 0, Space.dist y x ≤ n := by
  induction n with
  | zero => exact fun y hy => ⟨y, hy, by simp [Space.dist]⟩
  | succ n ih =>
    intro y hy
    obtain ⟨z, hz, f⟩ := h n y hy
    obtain ⟨x, hx, d⟩ := ih z hz
    refine ⟨x, hx, ?_⟩
    have o := one_hop f
    rw [point_sub] at o
    have := norm_sub_le_norm_sub_add_norm_sub (point y) (point z) (point x)
    unfold Space.dist at d ⊢
    push_cast; linarith

/-- **New nodes do not go faster.** -/
theorem births_no_faster {S : ℕ → Set V} (h : Taken S) {D : ℝ} (start : ∀ x ∈ S 0, ∀ y ∈ S 0, Space.dist x y ≤ D) (n : ℕ) :
    ∀ x ∈ S n, ∀ y ∈ S n, Space.dist x y ≤ D + 2 * n := by
  intro x hx y hy
  obtain ⟨a, ha, da⟩ := from_start h n x hx
  obtain ⟨b, hb, db⟩ := from_start h n y hy
  have s := start a ha b hb
  have t1 := norm_sub_le_norm_sub_add_norm_sub (point x) (point a) (point y)
  have t2 := norm_sub_le_norm_sub_add_norm_sub (point a) (point b) (point y)
  unfold Space.dist at *
  rw [norm_sub_rev] at db
  linarith

/-- A length whose speed is at least `w` from `s` on. -/
theorem at_least {a v : ℝ → ℝ} {s w : ℝ} (d : ∀ t, s ≤ t → HasDerivAt a (v t) t) (h : ∀ t, s ≤ t → w ≤ v t) {t : ℝ} (ht : s ≤ t) : a s + w * (t - s) ≤ a t := by
  have m : MonotoneOn (fun t => a t - w * t) (Set.Ici s) := by
    have e (t : ℝ) (ht : s ≤ t) : HasDerivAt (fun t => a t - w * t) (v t - w * 1) t := (d t ht).fun_sub ((hasDerivAt_id' t).const_mul w)
    refine monotoneOn_of_deriv_nonneg (convex_Ici s) (fun t ht => (e t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ici] at ht; exact (e t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht; rw [(e t (le_of_lt ht)).deriv]; linarith [h t (le_of_lt ht)]
  have := m Set.self_mem_Ici ht ht
  simp only at this
  linarith

/-- A length below a line cannot keep a speed above that of the line. -/
theorem below_line {a v : ℝ → ℝ} {s w A B : ℝ} (d : ∀ t, s ≤ t → HasDerivAt a (v t) t) (line : ∀ t, s ≤ t → a t ≤ A + B * t) (h : ∀ t, s ≤ t → w ≤ v t) : w ≤ B := by
  by_contra c
  push Not at c
  have p : 0 < w - B := by linarith
  set t := max s ((A - a s + w * s) / (w - B) + 1)
  have h1 : s ≤ t := le_max_left _ _
  have h2 : (A - a s + w * s) / (w - B) + 1 ≤ t := le_max_right _ _
  have h3 : (A - a s + w * s) / (w - B) < t := by linarith
  rw [div_lt_iff₀ p] at h3
  have := at_least d h h1
  have := line t h1
  nlinarith

/-- **Speeding up has a top.** While the speed never goes down, it stays below the speed of the line. -/
theorem speed_has_top {a v : ℝ → ℝ} {t₀ A B : ℝ} (d : ∀ t, t₀ ≤ t → HasDerivAt a (v t) t) (line : ∀ t, t₀ ≤ t → a t ≤ A + B * t)
    (up : MonotoneOn v (Set.Ici t₀)) {s : ℝ} (hs : t₀ ≤ s) : v s ≤ B :=
  below_line (fun t ht => d t (hs.trans ht)) (fun t ht => line t (hs.trans ht)) fun _ ht => up hs (hs.trans ht) ht

/-- **No constant rate.** A length below a line cannot keep the rate `H ≥ h > 0`. -/
theorem no_steady_rate {a H : ℝ → ℝ} {t₀ A B h : ℝ} (hh : 0 < h) (pos : ∀ t, t₀ ≤ t → 0 < a t) (d : ∀ t, t₀ ≤ t → HasDerivAt a (H t * a t) t)
    (line : ∀ t, t₀ ≤ t → a t ≤ A + B * t) (rate : ∀ t, t₀ ≤ t → h ≤ H t) : False := by
  have p0 := pos t₀ le_rfl
  have slow (t : ℝ) (ht : t₀ ≤ t) : h * a t ≤ H t * a t := mul_le_mul_of_nonneg_right (rate t ht) (pos t ht).le
  have grow {s t : ℝ} (hs : t₀ ≤ s) (ht : s ≤ t) : a s ≤ a t := by
    have := at_least (w := 0) (fun t ht => d t (hs.trans ht)) (fun t ht => (mul_pos hh (pos t (hs.trans ht))).le.trans (slow t (hs.trans ht))) ht
    linarith
  -- at some time the length is more than `(B + 1) / h`
  obtain ⟨s, hs, big⟩ : ∃ s, t₀ ≤ s ∧ (B + 1) / h ≤ a s := by
    set c := h * a t₀
    have hc : 0 < c := mul_pos hh p0
    refine ⟨t₀ + |(B + 1) / h| / c, by have := div_nonneg (abs_nonneg ((B + 1) / h)) hc.le; linarith, ?_⟩
    have k : 0 ≤ |(B + 1) / h| / c := div_nonneg (abs_nonneg _) hc.le
    have := at_least (w := c) d (fun t ht => (mul_le_mul_of_nonneg_left (grow le_rfl ht) hh.le).trans (slow t ht)) (t := t₀ + |(B + 1) / h| / c) (by linarith)
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hc.ne'] at this
    linarith [le_abs_self ((B + 1) / h)]
  have := below_line (w := B + 1) (fun t ht => d t (hs.trans ht)) (fun t ht => line t (hs.trans ht)) fun t ht => by
    refine le_trans ?_ (slow t (hs.trans ht))
    rw [div_le_iff₀ hh] at big
    nlinarith [grow hs ht]
  linarith

/-- **`Λ` is not more than zero**, if the length stays below a line and the load is not negative. -/
theorem lambda_not_pos {a H ρ : ℝ → ℝ} {t₀ A B Λ : ℝ} (pos : ∀ t, t₀ ≤ t → 0 < a t) (d : ∀ t, t₀ ≤ t → HasDerivAt a (H t * a t) t)
    (line : ∀ t, t₀ ≤ t → a t ≤ A + B * t) (up : ∀ t, t₀ ≤ t → 0 ≤ H t) (load : ∀ t, t₀ ≤ t → 0 ≤ ρ t) (law : ∀ t, t₀ ≤ t → 3 * H t ^ 2 = ρ t + Λ) : Λ ≤ 0 := by
  by_contra c
  push Not at c
  refine no_steady_rate (h := √(Λ / 3)) (by positivity) pos d line fun t ht => Real.sqrt_le_iff.2 ⟨up t ht, ?_⟩
  linarith [law t ht, load t ht]

/-- **`Λ` is zero**, if the load thins out to nothing. -/
theorem lambda_zero {a H ρ : ℝ → ℝ} {t₀ A B Λ : ℝ} (pos : ∀ t, t₀ ≤ t → 0 < a t) (d : ∀ t, t₀ ≤ t → HasDerivAt a (H t * a t) t)
    (line : ∀ t, t₀ ≤ t → a t ≤ A + B * t) (up : ∀ t, t₀ ≤ t → 0 ≤ H t) (load : ∀ t, t₀ ≤ t → 0 ≤ ρ t) (law : ∀ t, t₀ ≤ t → 3 * H t ^ 2 = ρ t + Λ)
    (thin : Tendsto ρ atTop (𝓝 0)) : Λ = 0 := by
  refine le_antisymm (lambda_not_pos pos d line up load law) ?_
  have t : Tendsto (fun t => ρ t + Λ) atTop (𝓝 Λ) := by simpa using thin.add_const Λ
  refine ge_of_tendsto t ?_
  filter_upwards [eventually_ge_atTop t₀] with s hs
  rw [← law s hs]; positivity

/-- **Trades keep the rate.** If nodes give their steps to each other, at any distance, the sum of the squares of the relative steps is the same. -/
theorem trades_keep_rate {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [InnerProductSpace ℝ W] (σ : Equiv.Perm ι) (v : ι → W) : Spread.rate (v ∘ σ) = Spread.rate v := by
  unfold Spread.rate
  exact (Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ fun j => ‖v (σ i) - v j‖ ^ 2).trans (Equiv.sum_comp σ fun i => ∑ j, ‖v i - v j‖ ^ 2)

end E8Transitions.Ceiling
