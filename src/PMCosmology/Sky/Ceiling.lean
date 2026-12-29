import PMCosmology.Sky.Growth
import PMCosmology.Sky.Observer

/-!
# Is there room for a constant rate?

`Growth.expansion_law` leaves one constant, `Λ`. If it is more than zero, distances grow by a fixed share in each unit of time, for ever. Can distances on E8 do this?

**New nodes do not help.** A new node starts at one step from an old one.
* `from_start`: so each node, old or new, is within `n` hops of a start after `n` ticks.
* `births_no_faster`: any two are at most `D + 2n` hops apart, for each number of births. So **distances on E8 grow in proportion to time at most, with births or without.**

**So there is no constant rate.** Call a length `Tame` if it grows as a power of the time at most.
* `no_steady_rate`: a tame length cannot keep a rate above a fixed `h > 0`.
* `lambda_not_pos`: with `3H² = ρ + Λ` and a load that is not negative, `Λ ≤ 0`. `lambda_zero`: if the load thins out to nothing, **`Λ = 0`**.

**Each length that E8 offers is tame.**

| Length | Why | Theorem |
| --- | --- | --- |
| A distance in space | One hop for each tick | `births_no_faster` |
| A count of addresses, in all eight directions, with births | In a lattice the order of the steps does not matter | `few_addresses`, `addresses_tame` |
| A distance in units of a record that shrinks | A ruler has two ends, and they are at least `√3/2` of a hop apart | `ruler_tame`, `ruler_least` |
| A length read with another clock | If the clock does not run slower without end | `clock_tame` |

**Speeding up can happen, and it has a top.** `speed_has_top`: while a length never slows, its speed stays below that of the line. So speeding up fades.
* `trades_keep_rate`: nodes that give their steps to each other, at any distance, keep the sum of the squares of the relative steps. So the speed at late times is the same as before.

A count is not held to that line. `power_slowing`: a length `tᵏ` has the slowing `1/k − 1` and the rate times age `k`, for all time.

| Premise | Used for |
| --- | --- |
| Each step is one forward message of the least cost | One hop for each tick |
| A new node is one step from an old one | Births |
| The length `a` is tame. All four kinds above are | `Λ` |
| The load is not negative and thins out | `Λ` |
| The law holds for all time, and `a` is a function of a clock with a floor | `Λ` |

**What this does not say.** It excludes a constant rate for good. It does not exclude one for a time: in our gravity a push goes with clocks that have no floor (`Horizon.tame`, `no_floor`). `Horizon.no_even_push` excludes a push at any time, from the finite capacity of a site and the static field law.
-/

noncomputable section
open Filter Topology
namespace PMCosmology.Ceiling
open E8Transitions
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

/-- A length that grows as a power of the time at most. -/
def Tame (a : ℝ → ℝ) (t₀ : ℝ) : Prop := ∃ (C : ℝ) (k : ℕ), ∀ t, t₀ ≤ t → a t ≤ C * (1 + t) ^ k

/-- **No constant rate.** A length below a power of the time cannot keep the rate `H ≥ h > 0`. -/
theorem no_steady_rate {a H : ℝ → ℝ} {t₀ h : ℝ} (hh : 0 < h) (pos : ∀ t, t₀ ≤ t → 0 < a t) (d : ∀ t, t₀ ≤ t → HasDerivAt a (H t * a t) t)
    (tame : Tame a t₀) (rate : ∀ t, t₀ ≤ t → h ≤ H t) : False := by
  obtain ⟨C, k, bound⟩ := tame
  have e (t : ℝ) (ht : t₀ ≤ t) : HasDerivAt (fun t => a t * Real.exp (-(h * t))) ((H t - h) * a t * Real.exp (-(h * t))) t :=
    ((d t ht).fun_mul (((hasDerivAt_id' t).const_mul h).fun_neg.exp)).congr_deriv (by ring)
  have up (t : ℝ) (ht : t₀ ≤ t) : a t₀ * Real.exp (-(h * t₀)) ≤ a t * Real.exp (-(h * t)) := by
    have := at_least (w := 0) e (fun t ht => mul_nonneg (mul_nonneg (by linarith [rate t ht]) (pos t ht).le) (Real.exp_pos _).le) ht
    linarith
  have z : Tendsto (fun t : ℝ => C * (1 + t) ^ k * Real.exp (-(h * t))) atTop (𝓝 0) := by
    have g : Tendsto (fun t : ℝ => h * (1 + t)) atTop atTop := (tendsto_atTop_add_const_left _ 1 tendsto_id).const_mul_atTop hh
    have q := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp g).const_mul (C / h ^ k * Real.exp h)
    rw [mul_zero] at q
    refine q.congr fun t => ?_
    simp only [Function.comp_apply, mul_pow]
    rw [show -(h * (1 + t)) = -h + -(h * t) by ring, Real.exp_add, Real.exp_neg h]
    field_simp
  have := ge_of_tendsto z ((eventually_ge_atTop t₀).mono fun t ht => (up t ht).trans (mul_le_mul_of_nonneg_right (bound t ht) (Real.exp_pos _).le))
  exact absurd this (not_le.2 (mul_pos (pos t₀ le_rfl) (Real.exp_pos _)))

/-- **`Λ` is not more than zero**, if the length is tame and the load is not negative. -/
theorem lambda_not_pos {a H ρ : ℝ → ℝ} {t₀ Λ : ℝ} (pos : ∀ t, t₀ ≤ t → 0 < a t) (d : ∀ t, t₀ ≤ t → HasDerivAt a (H t * a t) t)
    (tame : Tame a t₀) (up : ∀ t, t₀ ≤ t → 0 ≤ H t) (load : ∀ t, t₀ ≤ t → 0 ≤ ρ t) (law : ∀ t, t₀ ≤ t → 3 * H t ^ 2 = ρ t + Λ) : Λ ≤ 0 := by
  by_contra c
  push Not at c
  refine no_steady_rate (h := √(Λ / 3)) (by positivity) pos d tame fun t ht => Real.sqrt_le_iff.2 ⟨up t ht, ?_⟩
  linarith [law t ht, load t ht]

/-- **`Λ` is zero**, if the load thins out to nothing. -/
theorem lambda_zero {a H ρ : ℝ → ℝ} {t₀ Λ : ℝ} (pos : ∀ t, t₀ ≤ t → 0 < a t) (d : ∀ t, t₀ ≤ t → HasDerivAt a (H t * a t) t)
    (tame : Tame a t₀) (up : ∀ t, t₀ ≤ t → 0 ≤ H t) (load : ∀ t, t₀ ≤ t → 0 ≤ ρ t) (law : ∀ t, t₀ ≤ t → 3 * H t ^ 2 = ρ t + Λ)
    (thin : Tendsto ρ atTop (𝓝 0)) : Λ = 0 := by
  refine le_antisymm (lambda_not_pos pos d tame up load law) ?_
  have t : Tendsto (fun t => ρ t + Λ) atTop (𝓝 Λ) := by simpa using thin.add_const Λ
  refine ge_of_tendsto t ?_
  filter_upwards [eventually_ge_atTop t₀] with s hs
  rw [← law s hs]; positivity

/-! ## Which lengths are tame? -/

/-- **Addresses are few.** In a lattice the order of the steps does not matter. So after `n` steps from a finite set `R`, a finite start reaches at most `(n + 1) ^ |R|` addresses for each address of the start. -/
theorem few_addresses {G : Type*} [AddCommGroup G] [DecidableEq G] (R : Finset G) {S : ℕ → Set G} (fin : (S 0).Finite) (h : ∀ n, ∀ y ∈ S (n + 1), ∃ x ∈ S n, y - x ∈ R) (n : ℕ) :
    (S n).ncard ≤ (S 0).ncard * (n + 1) ^ R.card := by
  classical
  have r (n : ℕ) : ∀ y ∈ S n, ∃ x ∈ S 0, ∃ c : R → Fin (n + 1), y = x + ∑ i, (c i : ℕ) • (i : G) := by
    induction n with
    | zero => exact fun y hy => ⟨y, hy, fun _ => 0, by simp⟩
    | succ n ih =>
      intro y hy
      obtain ⟨z, hz, k⟩ := h n y hy
      obtain ⟨x, hx, c, rfl⟩ := ih z hz
      refine ⟨x, hx, fun i => ⟨c i + if i = ⟨_, k⟩ then 1 else 0, by have := (c i).2; split <;> omega⟩, ?_⟩
      simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      abel
  have s : S n ⊆ (fun p : G × (R → Fin (n + 1)) => p.1 + ∑ i, (p.2 i : ℕ) • (i : G)) '' (S 0 ×ˢ Set.univ) := by
    intro y hy
    obtain ⟨x, hx, c, e⟩ := r n y hy
    exact ⟨(x, c), ⟨hx, trivial⟩, e.symm⟩
  have f : (S 0 ×ˢ (Set.univ : Set (R → Fin (n + 1)))).Finite := fin.prod Set.finite_univ
  refine (Set.ncard_le_ncard s (f.image _)).trans ((Set.ncard_image_le f).trans ?_)
  rw [Set.ncard_prod, Set.ncard_univ]
  simp

/-- **On E8.** The number of addresses that a finite start can take in `n` ticks is below a power of `n`. So no count of addresses, with or without births, and seen in space or not, has a constant rate. -/
theorem addresses_tame {S : ℕ → Set V} (fin : (S 0).Finite) (h : Taken S) (n : ℕ) : (S n).ncard ≤ (S 0).ncard * (n + 1) ^ (rootList.toFinset).card :=
  few_addresses _ fin (fun n y hy => by obtain ⟨x, hx, f⟩ := h n y hy; exact ⟨x, hx, List.mem_toFinset.2 f.1⟩) n

/-- **Rulers do not help.** A tame length, measured with a ruler that is never shorter than `l > 0`, is tame. -/
theorem ruler_tame {a l : ℝ → ℝ} {t₀ l₀ : ℝ} (h0 : 0 < l₀) (h : ∀ t, t₀ ≤ t → l₀ ≤ l t) (pos : ∀ t, t₀ ≤ t → 0 ≤ a t) (tame : Tame a t₀) : Tame (fun t => a t / l t) t₀ := by
  obtain ⟨C, k, b⟩ := tame
  refine ⟨C / l₀, k, fun t ht => ?_⟩
  have := div_le_div₀ ((pos t ht).trans (b t ht)) (b t ht) h0 (h t ht)
  rwa [div_mul_eq_mul_div]

/-- **There is a shortest ruler.** Two ends that are not at one place are at least `√3/2` of a hop apart. -/
theorem ruler_least {x y : V} (h : place (x - y) ≠ 0) : √3 / 2 ≤ Space.dist x y := by
  have g := (Space.grain (x - y)).resolve_left h
  have g' : (3 : ℝ) ≤ far (x - y) := by exact_mod_cast g
  unfold Space.dist
  rw [← point_sub]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [point_far, div_pow, Real.sq_sqrt (by norm_num)]
  linarith

/-- **Clocks do not help.** Read a tame length with a clock `τ`, where `s τ` is the tick at the reading `τ`. If the clock never runs slower than a fixed share of the ticks, the length is tame in `τ`. -/
theorem clock_tame {a s : ℝ → ℝ} {t₀ τ₀ M : ℝ} (after : ∀ τ, τ₀ ≤ τ → t₀ ≤ s τ ∧ 0 ≤ 1 + s τ) (slow : ∀ τ, τ₀ ≤ τ → 1 + s τ ≤ M * (1 + τ)) (tame : Tame a t₀) :
    Tame (fun τ => a (s τ)) τ₀ := by
  obtain ⟨C, k, b⟩ := tame
  refine ⟨|C| * M ^ k, k, fun τ hτ => ?_⟩
  obtain ⟨p, q⟩ := after τ hτ
  calc a (s τ) ≤ C * (1 + s τ) ^ k := b _ p
    _ ≤ |C| * (1 + s τ) ^ k := mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg q k)
    _ ≤ |C| * (M * (1 + τ)) ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q (slow τ hτ) k) (abs_nonneg C)
    _ = |C| * M ^ k * (1 + τ) ^ k := by rw [mul_pow, mul_assoc]

/-- **A power law can speed up for good.** A length `tᵏ` has the slowing `1/k − 1`. So a length that counts more than distance could have a slowing below zero for all time, but never `−1`. -/
theorem power_slowing {k t : ℝ} (hk : k ≠ 0) (ht : 0 < t) : -(t ^ k * (k * (k - 1) * t ^ (k - 2))) / (k * t ^ (k - 1)) ^ 2 = 1 / k - 1 ∧ t * (k * t ^ (k - 1)) / t ^ k = k := by
  have p := (Real.rpow_pos_of_pos ht k).ne'
  rw [Real.rpow_sub ht, Real.rpow_sub ht, Real.rpow_one, Real.rpow_two]
  constructor <;> · field_simp <;> ring

/-- **Trades keep the rate.** If nodes give their steps to each other, at any distance, the sum of the squares of the relative steps is the same. -/
theorem trades_keep_rate {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [InnerProductSpace ℝ W] (σ : Equiv.Perm ι) (v : ι → W) : Spread.rate (v ∘ σ) = Spread.rate v := by
  unfold Spread.rate
  exact (Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ fun j => ‖v (σ i) - v j‖ ^ 2).trans (Equiv.sum_comp σ fun i => ∑ j, ‖v i - v j‖ ^ 2)

end PMCosmology.Ceiling
