import E8Transitions.Space
import PMCosmology.Sky.Growth
import PMCosmology.Sky.Waves

/-!
# Two accounts of growth, and where they part

`Relative` and `Space`: a fixed set of nodes, each with its own step, in a space whose measure does not change.
`Growth`: nodes that keep their places while the measure of space changes by a factor `a`.

**If they were one.** Let the factor be `a = C t`, with `t` the ticks.
* `linear_forces`: the two laws of `Growth` then ask for `ρ = 3/t² − Λ` and `p = Λ − 1/t²`, and nothing else.
  `linear_ratio`: at `Λ = 0` this is `p = −ρ/3`.
* `linear_allowed`: such a load is kept, for every `Λ` and every `C`. So these laws alone do not refute it.

**No ledger here gives that load.** Let a ledger hold the total `E tᵏ` in the volume `(C t)³`. `ledger_law`: if it is kept, its pressure is `−k ρ / 3`.
* `only_linear`: the law for the rate holds only for `k = 1` and `E = 3 C³`, whatever `Λ` is.
* A step costs the same at every tick, so the steps have `k = 0`. The arrangement costs `n²` times the relative step, so it has `k = 2`
  (`arrangement_work`). New nodes that fill the volume, at one price for each, have `k = 3`.
* `no_carrier`: a kept count of carriers has no pressure below zero.
* The number of ticks so far has `k = 1`. It is a sum over the past. Nothing here says that a node still holds it, or that its size is `3 C³`.
  An address such as `count` or `hop` reads such a number from the end of a path. Over the differences of a collection it adds up to zero (`StepCharge.pairs_cancel`).

**Where they part: volume counts events.** `CountedEvents` takes this as a premise. In `Relative` distance is read from the difference of two
nodes, and there need be no event between them.
* `one_event`: let the nodes be fixed, one event for each node and tick, and a tick one unit of time. Then the factor is `1`. `not_one`: so
  `C t` breaks the count at every time but one. `nodes_needed`: it needs `(C t)³` times the nodes.
* `relative_is_still`: a factor `1` has no curvature, and the laws ask for no load but `ρ = −Λ`, `p = Λ`.
* `curvature_differs`: the factor `C t` has the curvature `−3/t²`. So the two spaces differ, though the distances between nodes grow alike.

**Then the clock and the slices.** `own_clocks`: read the motion of `Relative` with a clock for each node, as light does. This gives a factor `τ`
with no load, on slices that are not flat. `Growth` has flat slices, from `Alike.alike_form`. So the load `3/t²` above is what motion looks like when it
is read as a stretch of flat slices. It is not a thing. The rule for own clocks is that of a light cone. It is not derived for the nodes of `Relative`,
which share one tick count.
* `signals_differ`: with the shared clock, a message does not go at the same rate as seen by every node.

**What the expansion law rests on.** `Growth.expansion_law` takes two laws as given: one for the rate, one for the load. No execution on E8 supplies them.
* `carriers_expand`: for a kept count of carriers the second follows. The first is the trace-free equation of `CountedEvents`, on flat slices that are alike
  everywhere. That equation is a premise, and so are the carriers' count, their step label and a smooth `a`.

So `Relative` is motion in a world that does not grow. `Growth` is a change of the measure of the world. They are two systems, not two
descriptions of one.
-/

noncomputable section
open Matrix Filter Topology
namespace PMCosmology.TwoAccounts
open E8Transitions
open E8Substrate E8Substrate.Lattices E8Action.CapacityMetric E8Action.CountedEvents E8Action.ClockRing Growth Space

/-! ## If they were one -/

/-- The rate of `a = C t`. -/
theorem linear_rate {C t : ℝ} (hC : C ≠ 0) (ht : t ≠ 0) : HasDerivAt (fun s => C * s) C t ∧ C / (C * t) = 1 / t ∧
    HasDerivAt (fun s : ℝ => 1 / s) (-1 / t ^ 2) t := by
  refine ⟨by simpa using (hasDerivAt_id' t).const_mul C, by field_simp, ?_⟩
  simpa [one_div, neg_div] using hasDerivAt_inv ht

/-- **What `a = C t` asks for.** The first hypothesis is the law for the rate, the second the expansion law. -/
theorem linear_forces {t ρ p Λ : ℝ} :
    (-1 / t ^ 2 = -(ρ + p) / 2 ∧ 3 * (1 / t) ^ 2 = ρ + Λ) ↔ ρ = 3 / t ^ 2 - Λ ∧ p = Λ - 1 / t ^ 2 := by
  have e : (1 / t) ^ 2 = 1 / t ^ 2 := by rw [div_pow, one_pow]
  have e3 : 3 / t ^ 2 = 3 * (1 / t ^ 2) := by ring
  have e1 : -1 / t ^ 2 = -(1 / t ^ 2) := by ring
  rw [e, e3, e1]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨rfl, rfl⟩; constructor <;> ring

/-- With no constant part the pressure is minus a third of the density. -/
theorem linear_ratio {t ρ p : ℝ} (h : ρ = 3 / t ^ 2 - 0 ∧ p = 0 - 1 / t ^ 2) : p = -ρ / 3 := by
  rw [h.1, h.2]; field_simp; ring

/-- **It is allowed.** This load is kept for every `Λ`. -/
theorem linear_allowed (Λ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s => 3 / s ^ 2 - Λ) (-3 * (1 / t) * ((3 / t ^ 2 - Λ) + (Λ - 1 / t ^ 2))) t := by
  have h := ((hasDerivAt_const t (3 : ℝ)).fun_div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht)).sub_const Λ
  refine h.congr_deriv ?_
  push_cast
  field_simp
  ring

/-! ## The ledgers -/

/-- A total `E tᵏ` spread over the volume `(C t)³`. -/
def density (E C : ℝ) (k : ℕ) (t : ℝ) : ℝ := E * t ^ k / (C * t) ^ 3

/-- **The pressure of a ledger.** The total changes as the volume grows, and `p = −k ρ / 3` is the work. -/
theorem ledger_law (E : ℝ) {C t : ℝ} (k : ℕ) (hC : C ≠ 0) (ht : t ≠ 0) (p : ℝ) :
    HasDerivAt (density E C k) (-3 * (1 / t) * (density E C k t + p)) t ↔ p = -(k : ℝ) * density E C k t / 3 := by
  have h : HasDerivAt (density E C k) (((k : ℝ) - 3) * density E C k t / t) t := by
    have a := ((hasDerivAt_pow k t).const_mul E).fun_div (((hasDerivAt_id' t).const_mul C).fun_pow 3)
      (pow_ne_zero 3 (mul_ne_zero hC ht))
    refine a.congr_deriv ?_
    unfold density
    rcases k with _ | k
    · push_cast; field_simp; ring
    · simp only [Nat.add_sub_cancel, pow_succ]; push_cast; field_simp
  constructor
  · intro H
    have e := h.unique H
    field_simp at e ⊢
    linarith
  · rintro rfl
    convert h using 1
    field_simp; ring

/-- **Only a total that grows as `t` fits, and only one size of it.** -/
theorem only_linear {E C : ℝ} (hC : C ≠ 0) (k : ℕ)
    (law : ∀ t : ℝ, 0 < t → density E C k t + -(k : ℝ) * density E C k t / 3 = 2 / t ^ 2) : k = 1 ∧ E = 3 * C ^ 3 := by
  have h1 := law 1 one_pos
  have h2 := law 2 two_pos
  have c3 : C ^ 3 ≠ 0 := pow_ne_zero 3 hC
  simp only [density, one_pow, mul_one] at h1
  simp only [density, mul_pow] at h2
  have m : E * (3 - k) = 6 * C ^ 3 := by field_simp at h1; linarith
  have n : E * (3 - k) * 2 ^ k = 12 * C ^ 3 := by field_simp at h2; linarith
  have two : (2 : ℝ) ^ k = 2 ^ 1 := by
    rw [m] at n
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (6 : ℝ) ≠ 0) c3) (by linarith)
  have hk : k = 1 := by exact_mod_cast pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) two
  subst hk
  refine ⟨rfl, ?_⟩
  push_cast at m
  linarith

/-- **No carrier fits.** A kept count of carriers has a pressure that is not below zero (`Waves.pressure_bounds`). -/
theorem no_carrier {N m k a : ℝ} (hN : 0 < N) (ha : 0 < a) (hr : 0 < m ^ 2 + (k / a) ^ 2) :
    Waves.pressure N m k a ≠ -Waves.density N m k a / 3 := by
  have h := (Waves.pressure_bounds hN.le ha hr).1
  have r : 0 < Waves.rate m k a := Real.sqrt_pos.2 hr
  have d : 0 < Waves.density N m k a := by unfold Waves.density; positivity
  intro e; linarith

/-- **The work of an arrangement.** In one tick the cost of a difference `d` changes by `2 d·u + u·u`. From a common start, `n` ticks make it
`n²` times the cost of the relative step `u`, and `u` itself does not change. The steps do not lose this. -/
theorem arrangement_work (d u : V) (n : ℕ) :
    pairing (d + u) (d + u) - pairing d d = 2 * pairing d u + pairing u u ∧
      pairing (((n : ℕ) + 1) • u) ((n + 1) • u) - pairing (n • u) (n • u) = (2 * n + 1) * pairing u u := by
  have q (m : ℕ) : pairing (m • u) (m • u) = m ^ 2 * pairing u u := by
    change E8Unique.B _ _ _ = _ * E8Unique.B _ _ _
    rw [← natCast_zsmul, E8Unique.B_smul_left, E8Unique.B_smul_right]; ring
  constructor
  · have := E8Unique.Q_add E8Unique.hyp_gram d u
    change pairing (d + u) (d + u) = pairing d d + 2 * pairing d u + pairing u u at this
    linarith
  · rw [q, q]; push_cast; ring

/-! ## Where they part -/

/-- **One event for each node and tick leaves the measure alone.** -/
theorem one_event {a : ℝ} (ha : 0 < a) (x : Point) :
    events (![fun _ => -(1 : ℝ) ^ 2, fun _ => a ^ 2, fun _ => a ^ 2, fun _ => a ^ 2]) x = 1 ↔ a = 1 := by
  rw [count_kept_iff ha one_pos, eq_div_iff (by positivity), one_mul]
  constructor
  · intro h
    exact (pow_eq_one_iff_of_nonneg ha.le three_ne_zero).1 h
  · rintro rfl; norm_num

/-- **The two are not one.** The factor `C t` keeps one event for each node and tick at a single time only. -/
theorem not_one {C t : ℝ} (hC : 0 < C) (ht : 0 < t) (x : Point) :
    events (![fun _ => -(1 : ℝ) ^ 2, fun _ => (C * t) ^ 2, fun _ => (C * t) ^ 2, fun _ => (C * t) ^ 2]) x = 1 ↔ t = 1 / C := by
  rw [one_event (mul_pos hC ht), eq_div_iff hC.ne', mul_comm]

/-- With a tick of one unit of time, a cell that stretches by `a` holds `a³` events for each tick. So it needs `a³` times the nodes. -/
theorem nodes_needed {a : ℝ} (ha : 0 < a) (x : Point) :
    events (![fun _ => -(1 : ℝ) ^ 2, fun _ => a ^ 2, fun _ => a ^ 2, fun _ => a ^ 2]) x = a ^ 3 := by
  unfold events
  rw [Fin.prod_univ_four]
  simp only [Matrix.cons_val]
  rw [show -(1 : ℝ) ^ 2 * a ^ 2 * a ^ 2 * a ^ 2 = -((a ^ 3) ^ 2) by ring, abs_neg, abs_sq, Real.sqrt_sq (by positivity)]

/-- **The space of `Relative` does not grow.** It has no curvature, and the laws ask for no load but `ρ = −Λ`, `p = Λ`. -/
theorem relative_is_still (x : Point) (i j : Fin 4) {ρ p Λ : ℝ} :
    einstein (growing fun _ => 1) i j x = 0 ∧ ((0 : ℝ) = -(ρ + p) / 2 ∧ 3 * (0 : ℝ) ^ 2 = ρ + Λ ↔ ρ = -Λ ∧ p = Λ) := by
  constructor
  · have h := einstein_growing (a := fun _ => 1) (a₁ := fun _ => 0) (a₂ := 0) (x := x) one_ne_zero
      (Eventually.of_forall fun s => hasDerivAt_const s 1) (hasDerivAt_const _ 0) i j
    rw [h]; split_ifs <;> simp
  · constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨rfl, rfl⟩; constructor <;> ring

/-- **A space that stretches as `C t` is curved.** -/
theorem curvature_differs {C : ℝ} (hC : C ≠ 0) (x : Point) (hx : x 0 ≠ 0) :
    einstein (growing fun s => C * s) 0 0 x = -3 / x 0 ^ 2 ∧ einstein (growing fun s => C * s) 0 0 x ≠ einstein (growing fun _ => 1) 0 0 x := by
  have h := einstein_growing (a := fun s => C * s) (a₁ := fun _ => C) (a₂ := 0) (x := x) (mul_ne_zero hC hx)
    (Eventually.of_forall fun s => by simpa using (hasDerivAt_id' s).const_mul C) (hasDerivAt_const _ C) 0 0
  have e : einstein (growing fun s => C * s) 0 0 x = -3 / x 0 ^ 2 := by
    rw [h]; simp only [ite_true]; field_simp
  refine ⟨e, ?_⟩
  rw [e, (relative_is_still (ρ := 0) (p := 0) (Λ := 0) x 0 0).1]
  exact div_ne_zero (by norm_num) (pow_ne_zero 2 hx)

/-- **The same motion with own clocks.** Take a space that does not grow, with time `T` and distance `R` from the common start. Give each node
its own time `τ`: `T = τ cosh χ`, `R = τ sinh χ`, with `χ` fixed for each node. The measure is then `−dτ² + τ² (dχ² + sinh² χ w²)`: a factor
`τ`, no load, and slices that are not flat. `w` is the step in angle. -/
theorem own_clocks {τ χ : ℝ → ℝ} {τ₁ χ₁ w s : ℝ} (h : HasDerivAt τ τ₁ s) (g : HasDerivAt χ χ₁ s) :
    ∃ T₁ R₁, HasDerivAt (fun s => τ s * Real.cosh (χ s)) T₁ s ∧ HasDerivAt (fun s => τ s * Real.sinh (χ s)) R₁ s ∧
      -T₁ ^ 2 + R₁ ^ 2 + (τ s * Real.sinh (χ s) * w) ^ 2 = -τ₁ ^ 2 + τ s ^ 2 * (χ₁ ^ 2 + Real.sinh (χ s) ^ 2 * w ^ 2) := by
  refine ⟨_, _, h.fun_mul g.cosh, h.fun_mul g.sinh, ?_⟩
  linear_combination (τ s ^ 2 * χ₁ ^ 2 - τ₁ ^ 2) * Real.cosh_sq (χ s)

/-- **Signals are not the same for every node.** To a node that takes a spacetime tick, one message stands still in space and the opposite one
goes two hops for each tick. -/
theorem signals_differ : ∀ u ∈ RestTicks.spacetimeTicks, ∃ r ∈ RestTicks.spacetimeTicks, ∃ s ∈ RestTicks.spacetimeTicks,
    r + s = RestTicks.rest ∧ far (r - u) = 0 ∧ far (s - u) = 16 := by decide +kernel

/-! ## What the expansion law rests on -/

/-- **One of the two laws follows for carriers.** Let the count and the step label of the carriers be kept, and let the trace-free equation hold at
each time after `t₀`. Then `3H² = ρ + Λ`. -/
theorem carriers_expand {N m k t₀ : ℝ} {a a₁ a₂ : ℝ → ℝ} (ha : ∀ t ∈ Set.Ioi t₀, 0 < a t)
    (h1 : ∀ t ∈ Set.Ioi t₀, HasDerivAt a (a₁ t) t) (h2 : ∀ t ∈ Set.Ioi t₀, HasDerivAt a₁ (a₂ t) t)
    (hr : ∀ t ∈ Set.Ioi t₀, 0 < m ^ 2 + (k / a t) ^ 2)
    (law : ∀ x : Point, x 0 ∈ Set.Ioi t₀ → ∀ i j,
      einstein (growing a) i j x - (if i = j then (∑ l, einstein (growing a) l l x) / 4 else 0) =
        restLoad (Waves.density N m k (a (x 0))) (Waves.pressure N m k (a (x 0))) i j -
          (if i = j then (∑ l, restLoad (Waves.density N m k (a (x 0))) (Waves.pressure N m k (a (x 0))) l l) / 4 else 0)) :
    ∃ Λ : ℝ, ∀ t ∈ Set.Ioi t₀, 3 * (a₁ t / a t) ^ 2 = Waves.density N m k (a t) + Λ := by
  refine expansion_law (H := fun t => a₁ t / a t) (ρ := fun t => Waves.density N m k (a t))
    (p := fun t => Waves.pressure N m k (a t)) (fun t ht => ?_) fun t ht => ?_
  · have e := (traceFree_growing (x := fun _ => t) (ha t ht).ne'
      (Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht) h1) (h2 t ht)).1 (law (fun _ => t) ht)
    refine ((h2 t ht).fun_div (h1 t ht) (ha t ht).ne').congr_deriv ?_
    rw [← e]
    have := (ha t ht).ne'
    field_simp
  · refine ((Waves.carrier_pressure (N := N) (ha t ht) (hr t ht)).comp t (h1 t ht)).congr_deriv ?_
    have := (ha t ht).ne'
    field_simp

end PMCosmology.TwoAccounts
