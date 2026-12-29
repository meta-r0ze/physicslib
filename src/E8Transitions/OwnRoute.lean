import E8Transitions.Opening
import E8Action.Machine.CarrierTriality

/-!
# Where a spinor carrier goes

`Opening.own_step` sends each spinor carrier along its own place. Is this forced?

**E8 leaves two ways.** `own_or_still`: take a tick to a corner and all slice reflections that keep it. A forward tick that they all keep stands still, or goes to the same corner. There is no third place.
* `never_back`: **the opposite way is not among the forward ticks.** So a spinor carrier has an arrow of its own.
* `axis_both`: a tick along an axis has none. The symmetries that keep it leave three places: still, its own end and the other end.
* `one_stabilizer`: for a slice reflection it is the same to keep the root, the carrier and the place. The reflection in `cu` keeps the place and changes the root.
* `rules`: so a rule that is the same for all slice reflections does one of four things with the four ticks of `Volume.four`: all stand still, with one of two labels, or all go to their own corners, with one of two labels.

**A forward clock does not mean a step in space.** `stay_facts`: the internal tick `RestTicks.stillTick` moves the clock by one, keeps the place, and keeps the sector key of the address. The own root changes the sector key at each tick, and it is back after two. So each rule is legal for one node.

**When the differences of place change.** The state is more than these differences: the rule reads which carrier it moves (`PMCosmology.ClosedStart.zero_stays`).
* `still_in_step`: if all four stand still, they take one common tick. Then no difference of place changes.
* `forced`: **if some difference changes at each tick, all four go to their own corners at each tick.** `forced_iff`: and this is enough.
* PM does not ask that differences of place change. It asks that the whole is not static (`PersistenceMechanics.CausalityReadings`). Carriers can change too, so some worlds can wait (`PMCosmology.ClosedStart.small_world`, `mixed_waits`). Four carriers of one label cannot, if they stay forward roots and their sum is kept (`PMCosmology.ClosedStart.uniform_must_open`).

| The conclusion | Comes from |
| --- | --- |
| Still, or its own way. Never back | E8: the forward ticks and the slice symmetries |
| All four do the same | Closure: no preferred corner |
| Not still | The paper's "not static", for one label, with a kept sum of forward roots (`PMCosmology.ClosedStart.uniform_must_open`) |
| Four cells of one register | Representation (`Opening.channel`, `one_register`) |
| Four carriers of one label at one site | The start. Not derived |
| The label of the step, `r` or `r − cu` | Open. It does not show in space |

**Triality does not give it.** The vector class has a routing (`NativeCarrierProtocol`). Relabel it to a spinor class.
* `relabelled_even`: a program of ticks and root events sends a carrier and its opposite to one site. This stays true for each relabelling that keeps opposites, and triality does (`triality_opposite`).
* `own_step` sends opposites opposite ways. So `not_relabelled`: **no program of the vector class is `own_step` on the whole register, after any such relabelling.** On the four carriers of a seed alone it can agree, because no two of them are opposite (`Opening`, `SiteSeparation.four_places`).
* `clock_counts`: seven of the eight vector carriers are parts of forward ticks, and four of eight in each spinor class. So `relabel_breaks_clock`: no relabelling from the vector class to a spinor class keeps which carriers are forward. **Triality is not a symmetry of the clock. It changes the execution.**

* `vector_own`: the rule `own_step` on the vector class serves the three axes of space alike. Six carriers go and two stay. The reference routing moves four and leaves four.

**The opening.** `opens`: from one site the four carriers go to the four corners. The start site is empty, so the parent keeps nothing. `opens_back`: the inverse brings them back.
-/

noncomputable section
open Matrix Finset
namespace E8Transitions.OwnRoute
open E8Substrate E8Substrate.Lattices E8Action E8Action.ClockRing E8Action.ClockAlignment CarrierEvents TickCount TickSpeeds Space Seed Opening
open Volume (mirror)

/-! ## The symmetries that keep a carrier -/

/-- **Still, or its own way.** -/
theorem own_or_still : ∀ r ∈ ticks, far r = 3 → ∀ t ∈ ticks, (∀ a ∈ sliceRoots, mirror a r = r → mirror a t = t) ↔ (place t = 0 ∨ place t = place r) := by decide +kernel

/-- **Never back.** -/
theorem never_back : ∀ r ∈ ticks, far r = 3 → ∀ t ∈ ticks, place t ≠ -place r := by decide +kernel

/-- **An axis has no arrow.** -/
theorem axis_both : ∀ r ∈ ticks, far r = 4 → (∀ t ∈ ticks, (∀ a ∈ sliceRoots, mirror a r = r → mirror a t = t) ↔ (place t = 0 ∨ place t = place r ∨ place t = -place r)) ∧ ∃ t ∈ ticks, place t = -place r := by decide +kernel

/-- **To keep the root, the carrier or the place is the same**, for the slice reflections. For the reflection in `cu` it is not. -/
theorem one_stabilizer : (∀ r ∈ ticks, ∀ a ∈ sliceRoots, (mirror a r = r ↔ place (mirror a r) = place r) ∧ (mirror a r = r ↔ coords (mirror a r) = coords r)) ∧
    ∀ r ∈ ticks, place (mirror ClockPlane.cu r) = place r ∧ mirror ClockPlane.cu r ≠ r := by decide +kernel

/-! ## The rules -/

/-- The four ticks of `Volume.four`. -/
def own : Fin 4 → V := ![![-1, -2, -3, -4, -3, -3, -2, -1], ![1, 1, 1, 2, 2, 1, 0, 0], ![1, 1, 1, 2, 2, 1, 1, 0], ![1, 1, 1, 2, 2, 1, 1, 1]]

theorem own_facts : List.ofFn own = Volume.four ∧ (∀ i, own i ∈ ticks) ∧ (∀ i, place (own i) = corner i) ∧ ∀ i, far (own i) = 3 := by decide +kernel

/-- A rule gives each of the four a forward tick, and it is the same for all slice reflections. -/
def Same (T : V → V) : Prop := (∀ i, T (own i) ∈ ticks) ∧ ∀ a ∈ sliceRoots, ∀ i, T (mirror a (own i)) = mirror a (T (own i))

theorem from_first : ∀ i, i = 0 ∨ ∃ a ∈ sliceRoots, mirror a (own 0) = own i := by decide +kernel

theorem first_ways : ∀ t ∈ ticks, place t = 0 ∨ place t = place (own 0) → place t = 0 ∨ t = own 0 ∨ t = own 0 - ClockPlane.cu := by decide +kernel

theorem still_kept : ∀ t ∈ ticks, place t = 0 → ∀ a ∈ sliceRoots, mirror a t = t := by decide +kernel

theorem lower_moves : ∀ a ∈ sliceRoots, ∀ i, mirror a (own i - ClockPlane.cu) = mirror a (own i) - ClockPlane.cu := by decide +kernel

/-- **Four rules and no more.** -/
theorem rules {T : V → V} (h : Same T) : (∃ c ∈ ticks, place c = 0 ∧ ∀ i, T (own i) = c) ∨ (∀ i, T (own i) = own i) ∨ ∀ i, T (own i) = own i - ClockPlane.cu := by
  have k : place (T (own 0)) = 0 ∨ place (T (own 0)) = place (own 0) :=
    (own_or_still _ (own_facts.2.1 0) (own_facts.2.2.2 0) _ (h.1 0)).1 fun a ha e => by rw [← h.2 a ha, e]
  have go (i : Fin 4) : i = 0 ∨ ∃ a ∈ sliceRoots, mirror a (own 0) = own i ∧ T (own i) = mirror a (T (own 0)) := by
    rcases from_first i with e | ⟨a, ha, e⟩
    · exact .inl e
    · exact .inr ⟨a, ha, e, by rw [← e, h.2 a ha]⟩
  rcases first_ways _ (h.1 0) k with e | e | e
  · refine .inl ⟨T (own 0), h.1 0, e, fun i => ?_⟩
    rcases go i with rfl | ⟨a, ha, -, q⟩
    · rfl
    · rw [q, still_kept _ (h.1 0) e a ha]
  · refine .inr (.inl fun i => ?_)
    rcases go i with rfl | ⟨a, ha, p, q⟩
    · exact e
    · rw [q, e, p]
  · refine .inr (.inr fun i => ?_)
    rcases go i with rfl | ⟨a, ha, p, q⟩
    · exact e
    · rw [q, e, lower_moves a ha, p]

/-- **To stay is legal for one node.** The internal tick keeps the place and the sector key, and moves the clock. The own root changes the sector key, and it is back after two. -/
theorem stay_facts : RestTicks.stillTick ∈ ticks ∧ place RestTicks.stillTick = 0 ∧ clockReading RestTicks.stillTick = 1 ∧ glueKey RestTicks.stillTick = 0 ∧
    ∀ i, clockReading (own i) = 1 ∧ glueKey (own i) ≠ 0 ∧ glueKey (own i + own i) = 0 := by decide +kernel

/-! ## The differences decide -/

/-- **If all stand still, no difference changes.** -/
theorem still_in_step {T : V → V} {c : V} (h : ∀ i, T (own i) = c) (x : Fin 4 → V) (i j : Fin 4) : (x i + T (own i)) - (x j + T (own j)) = x i - x j := by rw [h, h]; abel

/-- **If a difference of place changes at each tick, each carrier goes to its own corner at each tick.** The rule may be another one at each tick. -/
theorem forced (T : ℕ → V → V) (h : ∀ n, Same (T n)) (x : ℕ → Fin 4 → V) (move : ∀ n i, x (n + 1) i = x n i + T n (own i)) (change : ∀ n, ∃ i j, x (n + 1) i - x (n + 1) j ≠ x n i - x n j) (n : ℕ) :
    (∀ i, place (T n (own i)) = corner i) ∧ ((∀ i, T n (own i) = own i) ∨ ∀ i, T n (own i) = own i - ClockPlane.cu) := by
  have low : ∀ i, place (own i - ClockPlane.cu) = corner i := by decide +kernel
  rcases rules (h n) with ⟨c, -, -, e⟩ | e | e
  · obtain ⟨i, j, ne⟩ := change n
    exact absurd (by rw [move, move]; exact still_in_step e (x n) i j) ne
  · exact ⟨fun i => by rw [e, own_facts.2.2.1], .inl e⟩
  · exact ⟨fun i => by rw [e, low], .inr e⟩

/-- **And this is enough.** -/
theorem forced_iff (T : ℕ → V → V) (h : ∀ n, Same (T n)) (x : ℕ → Fin 4 → V) (move : ∀ n i, x (n + 1) i = x n i + T n (own i)) :
    (∀ n, ∃ i j, x (n + 1) i - x (n + 1) j ≠ x n i - x n j) ↔ ∀ n i, place (T n (own i)) = corner i := by
  refine ⟨fun c n => (forced T h x move c n).1, fun p n => ⟨0, 1, fun e => ?_⟩⟩
  rw [move, move, add_sub_add_comm, add_eq_left] at e
  have := congrArg place e
  rw [place_sub, p, p] at this
  exact absurd this (by decide +kernel)

/-- Both kinds of rule are there. -/
theorem both_rules : Same (fun _ => RestTicks.stillTick) ∧ Same id := by
  refine ⟨⟨fun _ => stay_facts.1, fun a ha _ => (still_kept _ stay_facts.1 stay_facts.2.1 a ha).symm⟩, own_facts.2.1, fun _ _ _ => rfl⟩

/-! ## Triality -/

/-- A program of the vector class, relabelled. -/
def relabelled {X : Type*} [DecidableEq X] {c : Fin 3} (φ : Carrier 0 ≃ Carrier c) (w : List (SiteSeparation.Step X)) (p : X × Carrier c) : X × Carrier c :=
  ((SiteSeparation.play w (p.1, φ.symm p.2)).1, φ (SiteSeparation.play w (p.1, φ.symm p.2)).2)

/-- **A carrier and its opposite go to one site**, after each relabelling that keeps opposites. -/
theorem relabelled_even {X : Type*} [DecidableEq X] {c : Fin 3} (φ : Carrier 0 ≃ Carrier c) (h : ∀ v, φ (CarrierParity.antipode 0 v) = CarrierParity.antipode c (φ v)) (w : List (SiteSeparation.Step X)) (x : X) (v : Carrier c) :
    (relabelled φ w (x, CarrierParity.antipode c v)).1 = (relabelled φ w (x, v)).1 := by
  have e : φ.symm (CarrierParity.antipode c v) = CarrierParity.antipode 0 (φ.symm v) := by rw [Equiv.symm_apply_eq, h, Equiv.apply_symm_apply]
  simp only [relabelled, e, SiteSeparation.opposite_together]

theorem triality_opposite (c : Fin 3) (v : Carrier c) : CarrierTriality.carrierTriality c (CarrierParity.antipode c v) = CarrierParity.antipode (c + 1) (CarrierTriality.carrierTriality c v) := by
  apply vector_injective
  rw [CarrierTriality.carrierTriality_vector, CarrierParity.antipode_vector, CarrierParity.antipode_vector, CarrierTriality.carrierTriality_vector]
  exact neg_out c v
where neg_out : ∀ (c : Fin 3) (v : Carrier c), GluedRegister.triality (-vector v) = -GluedRegister.triality (vector v) := by decide +kernel

/-- **`own_step` is not a relabelled program of the vector class.** `go` reads the place. It is odd, and it is not its own opposite for one carrier. -/
theorem not_relabelled {X : Type*} [AddCommGroup X] [DecidableEq X] {c : Fin 3} (go : (Fin 4 → ℤ) → X) (odd : ∀ y, go (-y) = -go y) {v : Carrier c} (ne : go (vector v) ≠ -go (vector v))
    (φ : Carrier 0 ≃ Carrier c) (h : ∀ v, φ (CarrierParity.antipode 0 v) = CarrierParity.antipode c (φ v)) (w : List (SiteSeparation.Step X)) : relabelled φ w ≠ own_step c go := by
  intro e
  have k := relabelled_even φ h w 0 v
  rw [e] at k
  simp only [own_step, Equiv.coe_fn_mk, CarrierParity.antipode_vector, odd, zero_add] at k
  exact ne k.symm

/-- The carriers that are parts of forward ticks. -/
def forward (c : Fin 3) : Finset (Carrier c) := univ.filter fun v => ∃ r ∈ ticks, coords r = vector v

theorem clock_counts : (forward 0).card = 7 ∧ (forward 1).card = 4 ∧ (forward 2).card = 4 := by decide +kernel

/-- **No relabelling from the vector class to a spinor class keeps the clock.** -/
theorem relabel_breaks_clock {c : Fin 3} (hc : c ≠ 0) (φ : Carrier 0 ≃ Carrier c) : ¬ ∀ v, v ∈ forward 0 ↔ φ v ∈ forward c := by
  intro h
  have e : (forward 0).card = (forward c).card := card_equiv φ h
  obtain ⟨a, b, d⟩ := clock_counts
  fin_cases c
  · exact hc rfl
  · rw [a] at e; exact absurd (e.trans b) (by decide)
  · rw [a] at e; exact absurd (e.trans d) (by decide)

/-- **The same rule on the vector class.** Two carriers stay, the ones on the axis of `rest`. The other six go one hop, each to its own end of an axis. -/
theorem vector_own : (univ.filter fun v : Carrier 0 => ![vector v 0, vector v 1, vector v 2] = 0).card = 2 ∧
    (univ.image fun v : Carrier 0 => ![vector v 0, vector v 1, vector v 2]).card = 7 ∧ ∀ v : Carrier 0, vector v 0 ^ 2 + vector v 1 ^ 2 + vector v 2 ^ 2 = 0 ∨ vector v 0 ^ 2 + vector v 1 ^ 2 + vector v 2 ^ 2 = 4 := by decide +kernel

/-! ## The opening -/

/-- The place in the four numbers of a carrier. -/
def go (w : Fin 4 → ℤ) : Fin 3 → ℤ := ![w 0, w 1, w 2]

theorem four_carriers : ∃ v : Fin 4 → Carrier 2, ∀ i, vector (v i) = coords (own i) := by
  have k : ∀ i, ∃ v : Carrier 2, vector v = coords (own i) := by decide +kernel
  exact ⟨fun i => (k i).choose, fun i => (k i).choose_spec⟩

/-- **One site becomes the four corners, and the start site is empty.** -/
theorem opens (v : Fin 4 → Carrier 2) (h : ∀ i, vector (v i) = coords (own i)) (x : Fin 3 → ℤ) :
    (∀ i, own_step 2 go (x, v i) = (x + corner i, v i)) ∧ (∀ i, (own_step 2 go (x, v i)).1 ≠ x) ∧ Function.Injective fun i => (own_step 2 go (x, v i)).1 := by
  have g : ∀ i, go (coords (own i)) = corner i := by decide +kernel
  have e (i : Fin 4) : own_step 2 go (x, v i) = (x + corner i, v i) := by
    change (x + go (vector (v i)), v i) = _
    rw [h, g]
  refine ⟨e, fun i z => ?_, fun i j z => ?_⟩
  · rw [e] at z
    exact absurd (add_eq_left.1 z) ((by decide : ∀ i, corner i ≠ 0) i)
  · simp only [e] at z
    exact (by decide : ∀ i j, corner i = corner j → i = j) i j (add_left_cancel z)

/-- **The inverse brings them back.** -/
theorem opens_back (v : Fin 4 → Carrier 2) (h : ∀ i, vector (v i) = coords (own i)) (x : Fin 3 → ℤ) (i : Fin 4) : (own_step 2 go).symm (x + corner i, v i) = (x, v i) := by
  rw [Equiv.symm_apply_eq, (opens v h x).1]

end E8Transitions.OwnRoute
