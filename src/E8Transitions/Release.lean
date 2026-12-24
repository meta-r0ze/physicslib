import E8Transitions.Still
import E8Transitions.Reproduction
import PersistenceMechanics.OperationalBilling

/-!
# The cost that a seed gives off

The cheapest seed `seed` costs `12` and its four ticks cost `8`. Where do the other `4` go?

**Two silent roots can carry them.** A silent root is one of the 22 roots that count no tick and leave the clock alone. A `Tree` is a way to split in two again and again. If each split is at a right angle (`Square`), the sum and the cost are both kept at each stage (`square_keeps`).
* `tetra_tree`: such a tree opens the seed to the tetrahedron. Its two silent roots are opposite, so they add up to zero.
* `line_tree`: **another one opens the same seed on a line.** Its two silent roots do not add up to zero. `plane_tree`, `other_tree`: others give a plane, and a volume that is not the tetrahedron.

**So with silent roots the tetrahedron is not forced.** `Seed.seed_opens` stands. It is about parts that all go forward. The two do not meet: `balance_needs_silent`: if the parts are roots and the cost is kept exactly, one part does not go forward.

**What brings the tetrahedron back.**
* `closed_opens`: the silent parts add up to zero.
* `blind_opens`, `resting_opens`: less is enough. For two silent roots it is enough that together they do not move in space.
* `never_flat`: with two silent roots of any kind the four ticks do not all stay together. So the seed always parts in space.

**Is the sum of the silent parts forced to be zero?**
* By PM: no. `rule`: for any two states of six addresses there is an update that obeys PM and takes one to the other. It keeps the sum of all steps if the two sums are the same, and the cost if the two costs are the same. `pm_permits_all`: so PM, the kept sum and the kept cost all permit the tetrahedron and the line. (This is a permutation of states. It is not an event of E8.)
* By reference maintenance or Protocol: no. `ReturnCoordination` and `TickRegistration.return_free` count returns. Which returns there are is an input. A completed round (`CompletedWord`) need not be a round that changes nothing.
* By the clock: **yes, on a premise.** `residue_no_node`: the four ticks use up the tick count of the seed. So a rest that is not empty has a part with no tick of its own. If all that carries a part of the kept sum is a node that takes one forward tick, a root (the premise of `Birth`), there is no rest, and the tetrahedron is forced (`all_clocks_open`). `clock_not_enough`: that each part counts a tick is not enough. The step has to be a root.

**What a silent root is.**

| Read as | Legal? | Why |
| --- | --- | --- |
| A node that lasts by itself | No, on the premise that each node has a clock | It counts no tick (`residue_no_node`). Each one in both trees also goes farther than one hop (`silent_too_far`) |
| A record that is given off | On the premise of `SplitRecord` | It is the difference of two ticks (`TickRecord.every_silent_root`). It then has to be held by something |
| A step between the parts | Consistent | In `tetra_tree` one half gives it and the other half takes it (`silent_passes`). The rest is zero |

A reflection in a silent root is another thing. It is an operation, it is its own inverse, and it adds no fixed step. So a closed pair of reflections and two silent steps with the sum zero are not the same statement.

**Was any cost given off? No bill shows it.**
* `cross_terms`: the cost of a sum is the costs of the parts and all their overlaps. For the seed `12 = 8 + 4`, and the `4` is the overlap of two pairs of ticks. It says how the steps lie to each other.
* `same_bill`: a bill counts operations, each at the price `c` (`OperationalBilling`). One node that takes the four ticks in turn, and four nodes that take one each, both pay `4 c`. A census does not see the order. No `12` occurs in it.
* `silent_bill`: two silent operations would make it `6 c`. `same_time_bill`: over the same four ticks four nodes pay `16 c`. So **parted nodes pay more in the same time, not less.**
* So the silent roots are permitted. They are needed only if the quadratic cost has to be kept exactly from message to message. PM does not ask for that: `pm_permits_loss` is a rule that obeys PM and takes `12` to `8`.
* **So the "released cost" is not work. It is the difference of two descriptions.** That price and norm are the same is a premise (SCOPE, Growth inventory and balance).

**The event.**
* One node can have the seed as its displacement: it takes the four ticks in turn. It is then at the end of the path, and there is one node. `not_one_tick`: it cannot take the seed as one tick.
* `stays_whole`: no reflection of E8, and no word of them, turns the seed into a tick or into a blank. `seed_kept`: a seed that is held as one value stays one value in one cell, for any number of reference updates. This counts cells and not sites. Values in more than one cell of a site can part (`E8Action.SiteSeparation`).
* A meeting of ticks keeps their number (`Birth.number_kept`), so it does not make four from one.
* **Missing: an opening.** One update of E8 with one occupied address before it and four after it, whose steps add up to the seed. `E8Transitions.Opening` says which seeds can open without a choice, and which routing would do it. If it is complete, the parent has nothing left: the rest is zero.

The search over all trees with four ticks and two silent roots is numerical (`tools/seed_trees.py`): 66 choices have the rest zero, and all of them are the tetrahedron. The others give a line, a plane or a volume.
-/

noncomputable section
open Matrix Finset
namespace E8Transitions.Release
open E8Substrate E8Substrate.Lattices E8Action.ClockRing E8Action.ClockAlignment PersistenceMechanics TickCount TickSpeeds Space Seed

/-- The cheapest seed. -/
def seed : V := ![0, 1, 0, 2, 3, 0, 0, 0]

/-- The roots that leave the clock alone. -/
def silent : List V := rootList.filter fun r => clockReading r = 0

theorem comm (a b : V) : pairing a b = pairing b a := E8Unique.B_comm E8Unique.hyp_gram a b

theorem silent_facts : silent.length = 22 ∧ ∀ r ∈ silent, pairing r r = 2 ∧ pairing r count = 0 := by decide +kernel

/-! ## Trees -/

/-- A way to split in two, again and again. -/
inductive Tree
  | leaf (r : V)
  | join (a b : Tree)

namespace Tree
def sum : Tree → V
  | leaf r => r
  | join a b => a.sum + b.sum

def leaves : Tree → List V
  | leaf r => [r]
  | join a b => a.leaves ++ b.leaves

/-- The overlap at each split. -/
def overlaps : Tree → List ℤ
  | leaf _ => []
  | join a b => pairing a.sum b.sum :: (a.overlaps ++ b.overlaps)

/-- Each split is at a right angle. -/
def Square (t : Tree) : Prop := ∀ z ∈ t.overlaps, z = 0

instance (t : Tree) : Decidable t.Square := by unfold Square; infer_instance

theorem sum_leaves (t : Tree) : t.sum = t.leaves.sum := by
  induction t with
  | leaf r => simp [sum, leaves]
  | join a b ha hb => simp [sum, leaves, ha, hb]

/-- **Right angles keep the cost.** -/
theorem square_keeps (t : Tree) (h : t.Square) : pairing t.sum t.sum = (t.leaves.map fun r => pairing r r).sum := by
  induction t with
  | leaf r => simp [sum, leaves]
  | join a b ha hb =>
    have h0 : pairing a.sum b.sum = 0 := h _ (by simp [overlaps])
    have h1 := ha fun z hz => h z (by simp [overlaps, hz])
    have h2 := hb fun z hz => h z (by simp [overlaps, hz])
    have s : pairing b.sum a.sum = 0 := by rw [comm]; exact h0
    simp only [sum, leaves, List.map_append, List.sum_append, ← h1, ← h2]
    rw [pair_add_left, comm _ (a.sum + b.sum), comm _ (a.sum + b.sum), pair_add_left, pair_add_left, h0, s]
    ring
end Tree


def tetra : Tree := .join (.join (.leaf ![-2, -2, -3, -4, -3, -3, -2, -1]) (.join (.leaf ![0, 1, 1, 2, 2, 1, 0, 0]) (.leaf ![2, 3, 4, 6, 5, 4, 3, 2])))
  (.join (.leaf ![1, 1, 1, 2, 2, 1, 1, 1]) (.join (.leaf ![1, 1, 1, 2, 2, 1, 1, 0]) (.leaf ![-2, -3, -4, -6, -5, -4, -3, -2])))

def line : Tree := .join (.join (.leaf ![0, 1, 1, 2, 2, 1, 0, 0]) (.join (.leaf ![-2, -2, -3, -4, -3, -3, -2, -1]) (.leaf ![0, 0, 0, 0, 0, 0, 1, 1])))
  (.join (.leaf ![-1, -2, -3, -4, -3, -3, -2, -1]) (.join (.leaf ![1, 1, 1, 2, 2, 1, 0, 0]) (.leaf ![2, 3, 4, 6, 5, 4, 3, 1])))

def plane : Tree := .join (.join (.leaf ![2, 3, 4, 6, 5, 4, 3, 2]) (.join (.leaf ![1, 2, 2, 4, 4, 3, 2, 1]) (.leaf ![-1, -2, -3, -4, -3, -3, -2, -1])))
  (.join (.join (.leaf ![1, 1, 1, 2, 2, 1, 1, 0]) (.leaf ![-2, -2, -3, -4, -3, -3, -2, -1])) (.leaf ![-1, -1, -1, -2, -2, -2, -2, -1]))

def other : Tree := .join (.join (.leaf ![1, 2, 2, 4, 4, 3, 2, 1]) (.join (.leaf ![1, 1, 1, 2, 2, 1, 1, 1]) (.leaf ![0, -1, -1, -2, -2, -2, -1, -1])))
  (.join (.join (.leaf ![1, 2, 2, 4, 4, 3, 2, 1]) (.leaf ![-2, -2, -3, -4, -3, -3, -2, -1])) (.leaf ![-1, -1, -1, -2, -2, -2, -2, -1]))

/-- The ticks and the silent roots among the leaves. -/
def moving (t : Tree) : List V := t.leaves.filter fun r => r ∈ ticks
def resting (t : Tree) : List V := t.leaves.filter fun r => r ∈ silent

/-- **What all four trees share.** Four ticks, two silent roots, right angles, and the seed as the sum. -/
theorem trees : ∀ t ∈ [tetra, line, plane, other], t.sum = seed ∧ t.Square ∧ (moving t).length = 4 ∧ (resting t).length = 2 ∧ (∀ r ∈ t.leaves, r ∈ rootList) ∧ (t.leaves.map fun r => pairing r r).sum = 12 := by
  decide +kernel

/-- **The tetrahedron.** Its silent roots are opposite. -/
theorem tetra_tree : (∀ k, ((moving tetra).filter fun r => place r = corner k).length = 1) ∧ (resting tetra).sum = 0 := by decide +kernel

/-- **The line.** Two ticks go to one place and two to another. The silent roots leave a rest. -/
theorem line_tree : (moving line).map place = [corner 1, corner 0, corner 0, corner 1] ∧ (resting line).sum ≠ 0 ∧ place (resting line).sum ≠ 0 := by decide +kernel

/-- **A plane**: three steps that differ, and no volume. -/
theorem plane_tree : (moving plane).map place = [corner 0, corner 2, corner 0, ![-2, 0, 0]] ∧ ¬ ∃ m : ℤ, ∃ n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ m • (corner 2 - corner 0) = n • (![-2, 0, 0] - corner 0) := by
  refine ⟨by decide +kernel, ?_⟩
  rintro ⟨m, n, h, e⟩
  have a := congrFun e 0
  have b := congrFun e 1
  simp [corner] at a b
  omega

/-- **A volume that is not the tetrahedron.** -/
theorem other_tree : (moving other).map place = [corner 3, ![0, -2, 0], corner 0, ![-2, 0, 0]] ∧
    Volume.vol ![1, 1, 1, 2, 2, 1, 1, 1] ![0, -1, -1, -2, -2, -2, -1, -1] ![-2, -2, -3, -4, -3, -3, -2, -1] ![-1, -1, -1, -2, -2, -2, -2, -1] ≠ 0 := by decide +kernel

/-! ## What brings the tetrahedron back -/

theorem seed_facts : pairing seed seed = 12 ∧ pairing seed wall = 0 ∧ place seed = 0 ∧ pairing seed count = 4 := by decide +kernel

/-- One tick to each corner. -/
def Opens (L : List V) : Prop := L.length = 4 ∧ (∀ r ∈ L, r ∈ ticks) ∧ ∀ k, (L.filter fun r => place r = corner k).length = 1

/-- **A rest that does not move, counts no tick and is blind to `wall`** is enough. -/
theorem blind_opens (L : List V) (h : ∀ r ∈ L, Forward r) (d : V) (s : L.sum + d = seed) (w : pairing d wall = 0) (p : place d = 0) (c : pairing d count = 0) : Opens L := by
  obtain ⟨-, a, b, e⟩ := seed_facts
  rw [← s, pair_add_left, w, add_zero] at a
  rw [← s, place_add, p, add_zero] at b
  rw [← s, pair_add_left, c, add_zero] at e
  exact seed_opens L h a b e

/-- **If the silent parts close, the seed opens to the tetrahedron.** -/
theorem closed_opens (L S : List V) (h : ∀ r ∈ L, Forward r) (s : L.sum + S.sum = seed) (z : S.sum = 0) : Opens L :=
  blind_opens L h S.sum s (by rw [z]; decide +kernel) (by rw [z]; decide +kernel) (by rw [z]; decide +kernel)

theorem resting_blind : ∀ a ∈ silent, ∀ b ∈ silent, place a + place b = 0 → pairing a wall + pairing b wall = 0 := by decide +kernel

/-- **Two silent roots that together do not move in space** are enough. -/
theorem resting_opens (L : List V) (h : ∀ r ∈ L, Forward r) {a b : V} (ha : a ∈ silent) (hb : b ∈ silent) (s : L.sum + (a + b) = seed) (p : place (a + b) = 0) : Opens L := by
  rw [place_add] at p
  exact blind_opens L h _ s (by rw [pair_add_left]; exact resting_blind a ha b hb p) (by rw [place_add]; exact p) (by rw [pair_add_left, (silent_facts.2 a ha).2, (silent_facts.2 b hb).2]; rfl)

theorem flat_no : ∀ a ∈ silent, ∀ b ∈ silent, ∀ p ∈ steps, place a + place b = -(4 • p) → pairing a hop + pairing b hop + 4 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) ≠ 12 := by decide +kernel

/-- **The seed always parts in space**, whatever the two silent roots are. -/
theorem never_flat (x : Fin 4 → V) (h : ∀ i, x i ∈ ticks) {a b : V} (ha : a ∈ silent) (hb : b ∈ silent) (s : ∑ i, x i + (a + b) = seed) : ¬ ∀ i j, place (x i) = place (x j) := by
  intro e
  have p := congrArg place s
  rw [place_add, place_add, seed_facts.2.2.1, StepCharge.place_sum, sum_congr rfl fun i _ => e i 0, sum_const, card_univ, Fintype.card_fin] at p
  have c := congrArg (fun z => pairing z hop) s
  simp only [pair_add_left] at c
  rw [← StepCharge.charge_fin x h, sum_congr rfl fun i _ => show far (x i) = far (x 0) by unfold far; rw [e i 0], sum_const, card_univ, Fintype.card_fin, show pairing seed hop = 12 by decide +kernel] at c
  refine flat_no a ha b hb _ (steps_all _ (h 0)) (eq_neg_of_add_eq_zero_right p) ?_
  simp only [nsmul_eq_mul] at c
  unfold far at c
  push_cast at c
  linarith

/-- **Kept cost and forward parts exclude each other.** -/
theorem balance_needs_silent (L : List V) (h : ∀ r ∈ L, r ∈ rootList) (s : L.sum = seed) (q : (L.map fun r => pairing r r).sum = 12) : ∃ r ∈ L, pairing r count ≤ 0 := by
  by_contra c
  push Not at c
  obtain ⟨-, a, b, e⟩ := seed_facts
  rw [← s] at a b e
  have l := (seed_opens L (fun r hr => ⟨h r hr, c r hr⟩) a b e).1
  have k : ∀ M : List V, (∀ r ∈ M, r ∈ rootList) → (M.map fun r => pairing r r).sum = 2 * M.length := by
    intro M
    induction M with
    | nil => simp
    | cons r M ih =>
      intro hM
      rw [List.map_cons, List.sum_cons, ih fun q hq => hM q (List.mem_cons_of_mem _ hq), rootList_roots r (hM r List.mem_cons_self), List.length_cons]
      push_cast; ring
  rw [k L h, l] at q
  norm_num at q

/-! ## Is the rest forced to be zero? -/

/-- Six addresses. -/
abbrev Six := Fin 6 → V

def bill (x : Six) : ℤ := ∑ i, pairing (x i) (x i)

open Classical in
/-- **A rule that obeys PM and takes `c` to `d`.** -/
def rule (c d : Six) : Requirements.PMRequirements Six where
  step := Equiv.swap c d
  cost x := bill x
  finiteness e := by
    have one := (Relative.pair 0 0).finiteness e
    refine (Set.Finite.pi fun _ : Fin 6 => one).subset fun x hx i _ => ?_
    change (pairing (x i) (x i) : ℝ) ≤ e
    have p : ∀ j ∈ (univ : Finset (Fin 6)), 0 ≤ pairing (x j) (x j) := fun j _ => E8Unique.Q_nonneg E8Unique.hyp_gram (x j)
    have q : pairing (x i) (x i) ≤ bill x := single_le_sum p (mem_univ i)
    exact (by exact_mod_cast q : (pairing (x i) (x i) : ℝ) ≤ bill x).trans hx
  conservation := (Equiv.swap c d).injective
  causality := (Equiv.swap c d).surjective

/-- It keeps each quantity that `c` and `d` share. -/
theorem rule_keeps {A : Type*} (f : Six → A) {c d : Six} (e : f c = f d) (x : Six) : f ((rule c d).step x) = f x := by
  classical
  change f (Equiv.swap c d x) = f x
  by_cases h : x = c
  · rw [h, Equiv.swap_apply_left, e]
  · by_cases h' : x = d
    · rw [h', Equiv.swap_apply_right, e]
    · rw [Equiv.swap_apply_of_ne_of_ne h h']

theorem rule_goes (c d : Six) : (rule c d).step c = d := by classical exact Equiv.swap_apply_left c d

def whole : Six := ![seed, 0, 0, 0, 0, 0]
def spread (t : Tree) : Six := fun i => t.leaves.getD i 0
def lost : Six := ![![-2, -2, -3, -4, -3, -3, -2, -1], ![0, 1, 1, 2, 2, 1, 0, 0], ![1, 1, 1, 2, 2, 1, 1, 1], ![1, 1, 1, 2, 2, 1, 1, 0], 0, 0]

/-- **PM, the kept sum and the kept cost permit the tetrahedron and the line.** -/
theorem pm_permits_all : ∀ t ∈ [tetra, line, plane, other], ∃ r : Requirements.PMRequirements Six, r.step whole = spread t ∧ (∀ x, ∑ i, r.step x i = ∑ i, x i) ∧ ∀ x, bill (r.step x) = bill x := by
  have k : ∀ t ∈ [tetra, line, plane, other], ∑ i, whole i = ∑ i, spread t i ∧ bill whole = bill (spread t) := by decide +kernel
  exact fun t ht => ⟨rule _ _, rule_goes _ _, rule_keeps (fun x => ∑ i, x i) (k t ht).1, rule_keeps bill (k t ht).2⟩

/-- **PM does not ask for the kept cost.** This rule keeps the sum and takes `12` to `8`. -/
theorem pm_permits_loss : ∃ r : Requirements.PMRequirements Six, r.step whole = lost ∧ (∀ x, ∑ i, r.step x i = ∑ i, x i) ∧ bill whole = 12 ∧ bill lost = 8 :=
  ⟨rule _ _, rule_goes _ _, rule_keeps (fun x => ∑ i, x i) (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- **The rest has no clock.** Four ticks use up the tick count of the seed. -/
theorem residue_no_node (L M : List V) (h : ∀ r ∈ L, r ∈ ticks) (l : L.length = 4) (s : L.sum + M.sum = seed) (ne : M ≠ []) : ∃ m ∈ M, pairing m count ≤ 0 := by
  by_contra c
  push Not at c
  have a := Birth.clocks_le M c
  have b := TickCount.ticks L fun r hr => mem_ticks.1 (h r hr)
  have e := seed_facts.2.2.2
  rw [← s, pair_add_left, b, l] at e
  have : 0 < M.length := List.length_pos_iff.2 ne
  push_cast at e
  omega

/-- **If all parts are roots and each has a clock, the seed opens to the tetrahedron.** -/
theorem all_clocks_open (L : List V) (h : ∀ r ∈ L, r ∈ rootList ∧ 1 ≤ pairing r count) (s : L.sum = seed) : Opens L := by
  refine blind_opens L h 0 (by rw [add_zero, s]) ?_ ?_ ?_ <;> decide +kernel

/-- **A clock alone is not enough.** Let two ticks each take up a silent root. Four parts, each with a tick count of `1`, no rest, and the cost `12` is kept. But they are not ticks, and two of them go farther than one hop. -/
theorem clock_not_enough : ∃ a b c d : V, a + b + c + d = seed ∧ (pairing a count = 1 ∧ pairing b count = 1 ∧ pairing c count = 1 ∧ pairing d count = 1) ∧
    pairing a a + pairing b b + pairing c c + pairing d d = 12 ∧ b ∉ ticks ∧ d ∉ ticks ∧ 4 < far b ∧ 4 < far d :=
  ⟨![-2, -2, -3, -4, -3, -3, -2, -1], ![0, 1, 1, 2, 2, 1, 0, 0] + ![2, 3, 4, 6, 5, 4, 3, 2], ![1, 1, 1, 2, 2, 1, 1, 1], ![1, 1, 1, 2, 2, 1, 1, 0] - ![2, 3, 4, 6, 5, 4, 3, 2], by decide +kernel⟩

/-- The silent roots of both trees go farther than one hop, and count no tick. -/
theorem silent_too_far : ∀ r ∈ resting tetra ++ resting line, 4 < far r ∧ pairing r count = 0 := by decide +kernel

/-- **One half gives what the other half takes.** With the step both halves are at a right angle. Without it they overlap. -/
theorem silent_passes : ∃ a b c d s : V, a ∈ ticks ∧ b ∈ ticks ∧ c ∈ ticks ∧ d ∈ ticks ∧ s ∈ silent ∧ (a + b + s) + (c + d - s) = seed ∧ pairing (a + b + s) (c + d - s) = 0 ∧
    pairing a b + pairing c d + pairing (a + b) (c + d) = 2 :=
  ⟨![-2, -2, -3, -4, -3, -3, -2, -1], ![0, 1, 1, 2, 2, 1, 0, 0], ![1, 1, 1, 2, 2, 1, 1, 1], ![1, 1, 1, 2, 2, 1, 1, 0], ![2, 3, 4, 6, 5, 4, 3, 2], by decide +kernel⟩

/-! ## The bill -/

/-- **The cost of a sum** is the cost of the parts and all overlaps. -/
theorem cross_terms {n : ℕ} (x : Fin n → V) : pairing (∑ i, x i) (∑ i, x i) = ∑ i, pairing (x i) (x i) + ∑ i, ∑ j ∈ univ.erase i, pairing (x i) (x j) := by
  have l (y : V) : pairing (∑ i, x i) y = ∑ i, pairing (x i) y := by
    let f : V →+ ℤ := ⟨⟨fun v => pairing v y, by simp [pairing]⟩, fun a b => pair_add_left a b y⟩
    exact map_sum f x _
  rw [l, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [comm, l, ← add_sum_erase _ _ (mem_univ i)]
  exact congrArg _ (sum_congr rfl fun j _ => comm _ _)

open OperationalBilling

/-- One node takes the four ticks in turn. -/
def inTurn (c : ℝ) (hc : 0 ≤ c) : Cycle (Fin 4) (Fin 1) 4 := ⟨id, fun _ => 0, fun _ => c, fun _ => hc⟩

/-- Four nodes take one tick each at the first tick. -/
def sideBySide (c : ℝ) (hc : 0 ≤ c) : Cycle (Fin 4) (Fin 4) 4 := ⟨fun _ => 0, id, fun _ => c, fun _ => hc⟩

/-- **The same bill.** -/
theorem same_bill (c : ℝ) (hc : 0 ≤ c) : ∑ t, (inTurn c hc).workAt t = 4 * c ∧ ∑ t, (sideBySide c hc).workAt t = 4 * c := by
  constructor <;> rw [Cycle.workAt_total] <;> simp [inTurn, sideBySide]

/-- Two silent operations add to it. -/
theorem silent_bill (c : ℝ) (hc : 0 ≤ c) : ∑ t, ((sideBySide c hc).append (⟨fun _ => 0, fun _ => 0, fun _ => c, fun _ => hc⟩ : Cycle (Fin 2) (Fin 4) 4)).workAt t = 6 * c := by
  rw [Cycle.workAt_total, Fintype.sum_sum_type]
  simp [Cycle.append, sideBySide]; ring

/-- **Over the same four ticks four nodes pay four times as much.** Each node `p.1` takes one tick at each time `p.2`. -/
theorem same_time_bill (c : ℝ) (hc : 0 ≤ c) : ∑ t, (⟨Prod.snd, Prod.fst, fun _ => c, fun _ => hc⟩ : Cycle (Fin 4 × Fin 4) (Fin 4) 4).workAt t = 16 * c := by
  rw [Cycle.workAt_total]; simp

/-! ## The event -/

theorem not_one_tick : seed ∉ ticks := by decide +kernel

/-- **No word of reflections takes the seed apart.** -/
theorem stays_whole (w : List V) (hw : ∀ r ∈ w, pairing r r = 2) : w.foldr (Splitting.flip Lattices.gram) seed ∉ ticks ∧ w.foldr (Splitting.flip Lattices.gram) seed ≠ 0 := by
  have k : pairing (w.foldr (Splitting.flip Lattices.gram) seed) (w.foldr (Splitting.flip Lattices.gram) seed) = pairing seed seed := symmetry_keeps w hw seed
  rw [seed_facts.1] at k
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := rootList_roots _ (mem_ticks.1 h).1
    omega
  · rw [h, show pairing (0 : V) 0 = 0 by decide +kernel] at k
    norm_num at k

/-- **The reference update does not split a value.** The number of cells that hold the seed does not change. The cell can be at another site. -/
theorem seed_kept {X : Type*} [Fintype X] [DecidableEq X] (o : X) (e : Equiv.Perm X) (s : E8Action.NativeCarrierState.Config X V) (n : ℕ) :
    (∑ q, if (E8Action.NativeCarrierState.tick o e)^[n] s q = seed then 1 else 0) = ∑ q, if s q = seed then 1 else 0 := SplitRecord.only_moves o e s seed n

end E8Transitions.Release
