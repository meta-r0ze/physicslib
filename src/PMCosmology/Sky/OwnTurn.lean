import PMCosmology.Sky.ClosedStart

/-!
# Can a world turn its own labels?

`ClosedStart.turn` reflects each carrier in the clock root `cu`. Which event does this?

**Not the events inside one sector.** `sector_keeps`: a reflection in a root with the trivial sector key keeps the sector key of what it acts on, and so does each word of them. The two labels have different keys (`keys_differ`). So the simple roots of the two D₄s, on which the carrier machine runs, cannot do it. A root that lies across both sectors has to take part. The machine has such events (`E8Action.GluedRegister.crossingWord`).

**The small world does it with its own carriers.** `three_events`: if two roots overlap by `1`, the reflections in the one, the other and the one again make the reflection in their difference. The two still carriers overlap by `1`, and their difference is `cu`.
* `own_turn`: so three root events do the turn, and **the roots are the two carriers themselves**. Nothing is brought from outside.
* `either_first`: it does not matter which of the two goes first. So no name is needed.
* `runs_itself`: the small world under this rule is the small world under `turn`, at each tick.

**Four carriers to the corners cannot.** `kept_by`: an address that overlaps none of the carriers is blind to every word of reflections in them. `uniform_cannot`, `mixed_cannot`: for one label, and for two of each, there is such an address, and it sees the other label. So no word of their own reflections gives a carrier the other label. **`ClosedStart.mixed_waits` therefore needs an event from outside. The small world does not.**

**What is still a premise.** That a carrier acts on what it meets by the reflection in its own root. This is the premise of `SplitRecord`. The root event itself is one of E8 (`E8Action.SubstrateReflection`). The three events are one update here, and what a tick is made of is not derived. On a bill they are three operations.
-/

noncomputable section
open Matrix Finset
namespace PMCosmology.OwnTurn
open E8Transitions
open E8Substrate E8Substrate.Lattices E8Action.ClockRing E8Action.ClockAlignment TickCount TickSpeeds Space Opening OwnRoute ClosedStart
open Volume (mirror)

theorem pair_sub (a b c : V) : pairing (a - b) c = pairing a c - pairing b c := by rw [sub_eq_add_neg, pair_add_left, pair_neg_left]; ring


theorem mirror_eq (a v : V) : mirror a v = v - pairing v a • a := rfl

/-- The same reflection has a second name in the machine files. -/
theorem reflectIn_eq (a v : V) : E8Action.SubstrateWeylRoots.reflectIn a v = mirror a v := rfl

/-! ## Sectors -/

/-- **A root inside a sector keeps the sector key.** -/
theorem sector_keeps (w : List V) (h : ∀ a ∈ w, glueKey a = 0) (v : V) : glueKey (w.foldr mirror v) = glueKey v := by
  have z (n : ℤ) (a : V) (e : glueKey a = 0) : glueKey (n • a) = 0 := by
    let f : V →+ E8Substrate.Glue := ⟨⟨glueKey, by decide +kernel⟩, glueKey_add⟩
    change f (n • a) = 0
    rw [map_zsmul, show f a = 0 from e, smul_zero]
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.foldr_cons, mirror_eq, sub_eq_add_neg, ← neg_smul, glueKey_add, z _ a (h a (by simp)), add_zero]
    exact ih fun b hb => h b (by simp [hb])

theorem keys_differ : glueKey (ClosedStart.pair 0) ≠ glueKey (ClosedStart.pair 1) ∧ ∀ i, glueKey (own i) ≠ glueKey (own i - ClockPlane.cu) := by decide +kernel

/-- **So no word inside the sectors turns a label.** -/
theorem sector_cannot (w : List V) (h : ∀ a ∈ w, glueKey a = 0) : w.foldr mirror (ClosedStart.pair 0) ≠ ClosedStart.pair 1 := fun e =>
  keys_differ.1 (by rw [← e, sector_keeps w h])

/-! ## Three events -/

/-- **One, the other, and the one again** is the reflection in the difference. -/
theorem three_events {p r : V} (hp : pairing p p = 2) (o : pairing p r = 1) (v : V) : mirror p (mirror r (mirror p v)) = mirror (p - r) v := by
  have o' : pairing r p = 1 := by rw [Release.comm]; exact o
  have d : pairing v (p - r) = pairing v p - pairing v r := by rw [Release.comm, pair_sub, Release.comm p, Release.comm r]
  simp only [mirror_eq, pair_sub, pair_smul_left, hp, o, o', d]
  module

/-- The three events with two carriers. -/
def word (c : Fin 2 → V) (v : V) : V := mirror (c 0) (mirror (c 1) (mirror (c 0) v))

theorem pair_roots : pairing (ClosedStart.pair 0) (ClosedStart.pair 0) = 2 ∧ pairing (ClosedStart.pair 1) (ClosedStart.pair 1) = 2 ∧ pairing (ClosedStart.pair 0) (ClosedStart.pair 1) = 1 ∧ ClosedStart.pair 0 - ClosedStart.pair 1 = ClockPlane.cu := by decide +kernel

/-- **The two carriers turn the labels.** -/
theorem own_turn (v : V) : word ClosedStart.pair v = mirror ClockPlane.cu v := by
  obtain ⟨a, -, c, d⟩ := pair_roots
  rw [word, three_events a c, d]

/-- **Either can go first.** -/
theorem either_first (v : V) : word (fun i => ClosedStart.pair (1 - i)) v = word ClosedStart.pair v := by
  obtain ⟨-, b, c, d⟩ := pair_roots
  change mirror (ClosedStart.pair 1) (mirror (ClosedStart.pair 0) (mirror (ClosedStart.pair 1) v)) = _
  rw [three_events b (by rw [Release.comm]; exact c), own_turn, show ClosedStart.pair 1 - ClosedStart.pair 0 = -ClockPlane.cu by rw [← d, neg_sub], mirror_eq, mirror_eq]
  rw [Release.comm v (-ClockPlane.cu), pair_neg_left, Release.comm _ v]
  module

/-- Each carrier is a step, and then the carriers act on each other. -/
def ownRule (w : World (Fin 2)) : World (Fin 2) := (w.1 + w.2, fun i => word w.2 (w.2 i))

/-- **The small world runs itself.** -/
theorem runs_itself (x : V) (n : ℕ) : ownRule^[n] (fun _ => x, ClosedStart.pair) = turn^[n] (fun _ => x, ClosedStart.pair) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have c := congrArg Prod.snd (small_world x n).1
    change (turn^[n] (fun _ => x, ClosedStart.pair)).2 = _ at c
    refine Prod.ext rfl (funext fun i => ?_)
    change word (turn^[n] (fun _ => x, ClosedStart.pair)).2 ((turn^[n] (fun _ => x, ClosedStart.pair)).2 i) = mirror ClockPlane.cu ((turn^[n] (fun _ => x, ClosedStart.pair)).2 i)
    by_cases e : Even n
    · rw [ite_eq_left e] at c
      rw [c]; exact own_turn _
    · rw [ite_eq_right e] at c
      rw [c]; exact (either_first _).trans (own_turn _)

/-! ## The corners -/

/-- **What no carrier overlaps stays blind.** -/
theorem kept_by (z : V) (w : List V) (h : ∀ a ∈ w, pairing a z = 0) (v : V) : pairing (w.foldr mirror v) z = pairing v z := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.foldr_cons, mirror_eq, pair_sub, pair_smul_left, h a (by simp), mul_zero, sub_zero]
    exact ih fun b hb => h b (by simp [hb])

/-- **One label.** No word of reflections in the four carriers gives one of them the other label. -/
theorem uniform_cannot (w : List V) (h : ∀ a ∈ w, ∃ i, a = own i) (i : Fin 4) : w.foldr mirror (own i) ≠ own i - ClockPlane.cu := by
  have k : ∀ i, pairing (own i) ![-2, -2, -2, -2, 0, 0, 0, 0] = 0 ∧ pairing (own i - ClockPlane.cu) ![-2, -2, -2, -2, 0, 0, 0, 0] ≠ 0 := by decide +kernel
  intro e
  refine (k i).2 ?_
  rw [← e, kept_by _ w fun a ha => by obtain ⟨j, rfl⟩ := h a ha; exact (k j).1]
  exact (k i).1

/-- Two labels of each kind. -/
def mixed : Fin 4 → V := ![own 0, own 1, own 2 - ClockPlane.cu, own 3 - ClockPlane.cu]

/-- **Two of each label.** The same. -/
theorem mixed_cannot (w : List V) (h : ∀ a ∈ w, ∃ i, a = mixed i) (i : Fin 4) : w.foldr mirror (mixed i) ≠ mirror ClockPlane.cu (mixed i) := by
  have k : ∀ i, pairing (mixed i) ![-1, -2, -1, -2, -2, -2, -2, -1] = 0 ∧ pairing (mirror ClockPlane.cu (mixed i)) ![-1, -2, -1, -2, -2, -2, -2, -1] ≠ 0 := by decide +kernel
  intro e
  refine (k i).2 ?_
  rw [← e, kept_by _ w fun a ha => by obtain ⟨j, rfl⟩ := h a ha; exact (k j).1]
  exact (k i).1

end PMCosmology.OwnTurn
