import E8Transitions.Volume
import E8Substrate.Threshold

/-!
# The seed of three dimensions

A seed is one message whose parts are the first ticks of a collection. Four ticks to the corners of a tetrahedron are a frame (`Volume.four`). Their sum is a seed.

**The total step fixes the picture.** `wall` is an address that overlaps each forward root by at least `0`, and by `0` exactly the eight ticks that go to a corner.
* `forced`: **take a message with no overlap with `wall` and no part in space. However it comes apart into forward roots, equally many go to each corner.** The parts need not be ticks. No other rule is used, only that the sum is kept. **All parts have to go forward.** With parts that count no tick the picture is not fixed (`E8Transitions.Release`).
* `seed_opens`: with a tick count of `4` there are four parts, one for each corner. So this message cannot open flat, on a line, or not at all.
* `one_way`: the sum of `four` comes apart in one way only. No choice is left, not even of labels.

**The seeds.** Each corner has two ticks, which differ by the label `cu`. So there are sixteen frames.
* `sixteen`: the sums cost `12`, `14` or `20`. The four ticks together cost `8`. So the sum costs at least two minima more than its parts. This is their overlap and not a bill (`Release.cross_terms`).
* The cost of the frame (the six differences) is `32` less the cost of its sum. **So the cheapest seed gives the dearest frame.** `four` has the least frame cost, `12`: its six differences are single roots.
* `no_stage_pays`: whichever way it splits, two and two and then one and one, no stage has to be paid.
* `inner_seed`: a seed of cost `12` has no part in the spacetime D₄. It is an internal message, and its parts open space.
* `cheap_volume`: four ticks that only have to enclose a volume, with no demand on direction, can come from a message of cost `8`. That is the least for four ticks if no stage pays.
* `keeps_direction`: a message with no part in space is the same for all slice reflections. So a seed prefers no direction, and its parts do not either.

| | Four corners | Six ends of the axes |
| --- | --- | --- |
| Nodes, ticks | `4` | `6` |
| Cost of the ticks | `8` | `12` |
| Cost of the sum | `12`, `14`, `20` | `18` to `36`. `RestTicks.spacetimeTicks`: `36`, the sum is `3 rest` |
| Least cost of the frame | `12` | `36` |
| Sectors | each tick crosses both D₄s (`corner_mixed`) | all six in the spacetime D₄, or up to six that cross |
| Does the sum force the frame? | yes (`seed_opens`) | no: `3 rest` can open on a line (`six_not_forced`) |

**Which frame is least?** `least_frame`: up to six nodes, the steps in space that prefer no direction are the four corners, the six ends of the axes, and the four corners with nodes that stand still. No two or three nodes do it. So the tetrahedron has the fewest nodes, the fewest ticks and the least costs. **Economy picks it, if a frame with no preferred direction is required.** Nothing requires that. If it is not required, nodes in step cost nothing.

**The total step also fixes the rate.** `sum_decides`: the rate of parting of any ticks is read from their sum and their number. So a message is a seed of growth or not before it splits.

**What has to happen.** This is arithmetic of one message. It is not an event.
* The machine that is known moves values between cells and does not split one (`SplitRecord.only_moves`, `Birth.native_cannot_copy`). It can bring values that are in different cells of one site to different sites (`E8Action.SiteSeparation`). The operation needed: one address becomes four, or two and then two each.
* A meeting cannot make the frame from other ticks. It keeps the number that goes to each corner, by `forced`. So the seed is made before, or at the start.
* One node can take the four ticks one after the other. Then the sum is the end of its path, and there is no frame.
* A message with a tick count of `4` that is held and has not split is a node with more than one tick for each tick. That such a node is admitted is not derived. No bill shows a cost that is given off (`Release.same_bill`).
-/

noncomputable section
open Matrix Finset
namespace E8Transitions.Seed
open E8Substrate E8Substrate.Lattices E8Action.ClockRing E8Action.ClockAlignment TickCount TickSpeeds Space

/-- The corners of the tetrahedron, in half hops. -/
def corner : Fin 4 → Fin 3 → ℤ := ![![-1, -1, -1], ![-1, 1, 1], ![1, -1, 1], ![1, 1, -1]]

/-- The address that is blind to ticks that go to a corner. -/
def wall : V := ![1, 5, 2, 4, 1, 0, 0, 0]

theorem wall_sees : ∀ r ∈ rootList, 1 ≤ pairing r count → 0 ≤ pairing r wall ∧ (pairing r wall = 0 → r ∈ ticks ∧
    ∀ k, 4 * (if place r = corner k then 1 else 0) = 1 + (corner k 0 * place r 0 + corner k 1 * place r 1 + corner k 2 * place r 2)) := by decide +kernel

theorem all_zero (L : List ℤ) (p : ∀ z ∈ L, 0 ≤ z) (h : L.sum = 0) : ∀ z ∈ L, z = 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.sum_cons] at h
    have q := List.sum_nonneg fun z hz => p z (List.mem_cons_of_mem _ hz)
    have r := p a List.mem_cons_self
    intro z hz
    rcases List.mem_cons.1 hz with e | e
    · rw [e]; omega
    · exact ih (fun z hz => p z (List.mem_cons_of_mem _ hz)) (by omega) z e

theorem blind_all (L : List V) (h : ∀ r ∈ L, Forward r) (w : pairing L.sum wall = 0) : ∀ r ∈ L, pairing r wall = 0 := by
  rw [StepCharge.sum_pair] at w
  have p : ∀ z ∈ L.map (fun r => pairing r wall), 0 ≤ z := by
    intro z hz
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hz
    exact (wall_sees r (h r hr).1 (h r hr).2).1
  intro r hr
  exact all_zero _ p w _ (List.mem_map_of_mem hr)

/-- **The sum fixes the picture.** -/
theorem forced (L : List V) (h : ∀ r ∈ L, Forward r) (w : pairing L.sum wall = 0) (s : place L.sum = 0) :
    (∀ r ∈ L, r ∈ ticks) ∧ (L.length : ℤ) = pairing L.sum count ∧ ∀ k, 4 * (L.filter fun r => place r = corner k).length = L.length := by
  have b := blind_all L h w
  have t : ∀ r ∈ L, r ∈ ticks := fun r hr => ((wall_sees r (h r hr).1 (h r hr).2).2 (b r hr)).1
  refine ⟨t, (TickCount.ticks L fun r hr => mem_ticks.1 (t r hr)).symm, fun k => ?_⟩
  have e : ∀ M : List V, (∀ r ∈ M, r ∈ L) → 4 * ((M.filter fun r => place r = corner k).length : ℤ) = M.length + (corner k 0 * place M.sum 0 + corner k 1 * place M.sum 1 + corner k 2 * place M.sum 2) := by
    intro M
    induction M with
    | nil => intro _; simp [place, pairing]
    | cons a M ih =>
      intro hM
      have ha := hM a (by simp)
      have q := ((wall_sees a (h a ha).1 (h a ha).2).2 (b a ha)).2 k
      have i := ih fun r hr => hM r (by simp [hr])
      rw [List.sum_cons, place_add, List.filter_cons]
      by_cases c : place a = corner k
      · simp only [c, decide_true, ite_true, List.length_cons, Pi.add_apply] at q ⊢; push_cast; linarith
      · simp only [c, decide_false, ite_false, List.length_cons, Pi.add_apply, Bool.false_eq_true] at q ⊢; push_cast; linarith
  have := e L fun _ h => h
  rw [s] at this
  simp only [Pi.zero_apply, mul_zero, add_zero] at this
  exact_mod_cast this

/-- **A seed opens to a tetrahedron**, whatever its parts are. -/
theorem seed_opens (L : List V) (h : ∀ r ∈ L, Forward r) (w : pairing L.sum wall = 0) (s : place L.sum = 0) (c : pairing L.sum count = 4) :
    L.length = 4 ∧ (∀ r ∈ L, r ∈ ticks) ∧ ∀ k, (L.filter fun r => place r = corner k).length = 1 := by
  obtain ⟨t, l, n⟩ := forced L h w s
  have : L.length = 4 := by rw [c] at l; exact_mod_cast l
  exact ⟨this, t, fun k => by have := n k; omega⟩

theorem four_seed : pairing Volume.four.sum wall = 0 ∧ place Volume.four.sum = 0 ∧ pairing Volume.four.sum count = 4 ∧ pairing Volume.four.sum ClockPlane.cu = 4 := by decide +kernel

/-- **One way only.** -/
theorem one_way (L : List V) (h : ∀ r ∈ L, Forward r) (s : L.sum = Volume.four.sum) : L.Perm Volume.four := by
  obtain ⟨a, b, c, d⟩ := four_seed
  rw [← s] at a b c d
  obtain ⟨l, t, n⟩ := seed_opens L h a b c
  have up : ∀ r ∈ ticks, 0 ≤ 1 - pairing r ClockPlane.cu := by decide +kernel
  have z : (L.map fun r => 1 - pairing r ClockPlane.cu).sum = 0 := by
    have e (M : List V) : (M.map fun r => 1 - pairing r ClockPlane.cu).sum = M.length - pairing M.sum ClockPlane.cu := by
      rw [StepCharge.sum_pair]
      induction M with
      | nil => simp
      | cons x M ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring
    rw [e, l, d]; norm_num
  have u : ∀ r ∈ L, 1 - pairing r ClockPlane.cu = 0 := fun r hr =>
    all_zero _ (by intro z hz; obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hz; exact up r (t r hr)) z _ (List.mem_map_of_mem hr)
  have only : ∀ k, ∀ r ∈ ticks, place r = corner k → 1 - pairing r ClockPlane.cu = 0 → r = Volume.four.get k := by decide +kernel
  have sub : Volume.four ⊆ L := by
    intro q hq
    obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hq
    obtain ⟨r, hr⟩ := List.length_pos_iff_exists_mem.1 (by rw [n k]; exact one_pos : 0 < (L.filter fun r => place r = corner k).length)
    rw [List.mem_filter, decide_eq_true_eq] at hr
    rw [← only k r (t r hr.1) hr.2 (u r hr.1)]
    exact hr.1
  have nd : Volume.four.Nodup := by decide +kernel
  exact ((List.subperm_of_subset nd sub).perm_of_length_le (by rw [l]; decide)).symm

/-! ## The sixteen seeds -/

/-- The two ticks that go to one corner. -/
def at_corner (k : Fin 4) : List V := ticks.filter fun r => place r = corner k

/-- **All seeds of one tetrahedron.** The last number is the cost of the frame. -/
theorem sixteen : (∀ k, (at_corner k).length = 2) ∧ ∀ a ∈ at_corner 0, ∀ b ∈ at_corner 1, ∀ c ∈ at_corner 2, ∀ d ∈ at_corner 3,
    let x := a + b + c + d
    (pairing x x = 12 ∨ pairing x x = 14 ∨ pairing x x = 20) ∧ pairing x wall = 0 ∧ place x = 0 ∧ pairing x count = 4 ∧
      pairing (a - b) (a - b) + pairing (a - c) (a - c) + pairing (a - d) (a - d) + pairing (b - c) (b - c) + pairing (b - d) (b - d) + pairing (c - d) (c - d) = 32 - pairing x x := by decide +kernel

/-- **No stage pays.** Any two of them, and any two against the other two, overlap by at least `0`. -/
theorem no_stage_pays : (∀ r ∈ ticks, ∀ s ∈ ticks, far r = 3 → far s = 3 → 0 ≤ pairing r s) := by decide +kernel

/-- **An internal message that opens space.** -/
theorem inner_seed : (∃ a ∈ at_corner 0, ∃ b ∈ at_corner 1, ∃ c ∈ at_corner 2, ∃ d ∈ at_corner 3, a + b + c + d = ![0, 1, 0, 2, 3, 0, 0, 0]) ∧
    pairing ![0, 1, 0, 2, 3, 0, 0, 0] ![0, 1, 0, 2, 3, 0, 0, 0] = 12 ∧ ∀ r ∈ spacetimeRoots, pairing ![0, 1, 0, 2, 3, 0, 0, 0] r = 0 := by decide +kernel

theorem keeps_direction {x : V} (h : place x = 0) : ∀ a ∈ sliceRoots, Volume.mirror a x = x := fun a ha => by
  have : E8Unique.B Lattices.gram x a = 0 := (invisible_iff x).1 h a ha
  rw [Volume.mirror, Splitting.flip, this, zero_smul, sub_zero]

theorem corner_mixed : ∀ r ∈ ticks, far r = 3 → r ∉ spacetimeRoots ∧ r ∉ internalRoots := by decide +kernel

/-- **A volume with no other demand** is cheaper. Four ticks whose sum costs `8`, so nothing is paid and nothing is given off at any stage. -/
theorem cheap_volume : ∃ a ∈ ticks, ∃ b ∈ ticks, ∃ c ∈ ticks, ∃ d ∈ ticks, Volume.vol a b c d ≠ 0 ∧ pairing (a + b + c + d) (a + b + c + d) = 8 ∧ pairing a b = 0 ∧ pairing (a + b) c = 0 ∧ pairing (a + b + c) d = 0 :=
  ⟨![-2, -2, -3, -4, -3, -3, -2, -1], by decide +kernel, ![0, -1, -1, -2, -2, -2, -2, -1], by decide +kernel, ![0, 1, 1, 2, 2, 1, 1, 0], by decide +kernel, ![0, -1, -1, -2, -2, -2, -1, 0], by decide +kernel, by decide +kernel⟩

/-! ## The six -/

theorem six_seed : RestTicks.spacetimeTicks.sum = (3 : ℤ) • RestTicks.rest ∧ pairing RestTicks.spacetimeTicks.sum RestTicks.spacetimeTicks.sum = 36 ∧ pairing RestTicks.spacetimeTicks.sum count = 6 ∧
    ((RestTicks.spacetimeTicks.map fun r => (RestTicks.spacetimeTicks.map fun s => pairing (r - s) (r - s)).sum).sum = 2 * 36) := by decide +kernel

/-- The two ticks that go to one end of an axis. -/
def at_end (p : Fin 3 → ℤ) : List V := ticks.filter fun r => place r = p

/-- All 64 frames of the six ends. The cost of the frame is `72` less the cost of the sum. -/
theorem six_costs : ∀ a ∈ at_end ![2, 0, 0], ∀ b ∈ at_end ![-2, 0, 0], ∀ c ∈ at_end ![0, 2, 0], ∀ d ∈ at_end ![0, -2, 0], ∀ e ∈ at_end ![0, 0, 2], ∀ f ∈ at_end ![0, 0, -2],
    let x := a + b + c + d + e + f
    (18 ≤ pairing x x ∧ pairing x x ≤ 36) ∧ (([a, b, c, d, e, f].map fun r => ([a, b, c, d, e, f].map fun s => pairing (r - s) (r - s)).sum).sum = 2 * (72 - pairing x x)) := by decide +kernel

/-- **The same sum on one line.** -/
theorem six_not_forced : ∃ r ∈ ticks, ∃ s ∈ ticks, [r, s, r, s, r, s].sum = RestTicks.spacetimeTicks.sum ∧ place r = -place s ∧ place r ≠ 0 := by decide +kernel

/-! ## The least frame -/

/-- The eleven steps in space. -/
def steps : List (Fin 3 → ℤ) := [![0, 0, 0], ![-1, -1, -1], ![-1, 1, 1], ![1, -1, 1], ![1, 1, -1], ![2, 0, 0], ![-2, 0, 0], ![0, 2, 0], ![0, -2, 0], ![0, 0, 2], ![0, 0, -2]]

theorem steps_all : ∀ r ∈ ticks, place r ∈ steps := by decide +kernel

/-- All ways to take `n` from a list, in any number each. -/
def picks {A : Type*} : List A → ℕ → List (List A)
  | [], 0 => [[]]
  | [], _ + 1 => []
  | a :: P, n => (List.range (n + 1)).flatMap fun k => (picks P (n - k)).map fun M => List.replicate k a ++ M

theorem picks_all {A : Type*} [DecidableEq A] (P : List A) (L : List A) (h : ∀ a ∈ L, a ∈ P) : ∃ M ∈ picks P L.length, M.Perm L := by
  induction P generalizing L with
  | nil =>
    have : L = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by simpa using h a ha
    subst this; exact ⟨[], by simp [picks], .refl _⟩
  | cons a P ih =>
    obtain ⟨M, hM, e⟩ := ih (L.filter (· ≠ a)) fun b hb => by
      rw [List.mem_filter, decide_eq_true_eq] at hb
      exact (List.mem_cons.1 (h b hb.1)).resolve_left hb.2
    have s : (List.replicate (L.count a) a ++ L.filter (· ≠ a)).Perm L := by
      refine List.perm_iff_count.2 fun b => ?_
      rw [List.count_append, List.count_replicate]
      by_cases c : a = b
      · subst c; simp [List.count_eq_zero_of_not_mem]
      · rw [List.count_filter (by simpa using Ne.symm c)]; simp [c]
    have l := s.length_eq
    rw [List.length_append, List.length_replicate] at l
    refine ⟨List.replicate (L.count a) a ++ M, ?_, (e.append_left _).trans s⟩
    rw [picks, List.mem_flatMap]
    exact ⟨L.count a, by rw [List.mem_range]; omega, List.mem_map.2 ⟨M, by rw [show L.length - L.count a = (L.filter (· ≠ a)).length by omega]; exact hM, rfl⟩⟩

/-- `n` times the second moment about the mean. -/
def moment (L : List (Fin 3 → ℤ)) (i j : Fin 3) : ℤ := L.length * (L.map fun p => p i * p j).sum - (L.map fun p => p i).sum * (L.map fun p => p j).sum

/-- No direction is preferred, and the steps are not all one. -/
def Fair (L : List (Fin 3 → ℤ)) : Prop := moment L 0 0 ≠ 0 ∧ moment L 0 0 = moment L 1 1 ∧ moment L 0 0 = moment L 2 2 ∧ moment L 0 1 = 0 ∧ moment L 0 2 = 0 ∧ moment L 1 2 = 0

instance (L : List (Fin 3 → ℤ)) : Decidable (Fair L) := by unfold Fair; infer_instance

def corners : List (Fin 3 → ℤ) := List.ofFn corner

/-- Checked in one pass: each list of `n` steps is unfair, or it is one of `A` in some order. -/
def scan (n : ℕ) (A : List (List (Fin 3 → ℤ))) : Bool := (picks steps n).all fun L => !decide (Fair L) || A.any fun M => L.isPerm M

theorem scan_two : scan 2 [] = true := by decide +kernel
theorem scan_three : scan 3 [] = true := by decide +kernel
theorem scan_four : scan 4 [corners] = true := by decide +kernel
theorem scan_five : scan 5 [0 :: corners] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem scan_six : scan 6 [0 :: 0 :: corners, RestTicks.spacetimeTicks.map place] = true := by decide +kernel

theorem scan_find {n : ℕ} {A : List (List (Fin 3 → ℤ))} (h : scan n A = true) {L : List (Fin 3 → ℤ)} (hL : L ∈ picks steps n) (e : Fair L) : ∃ M ∈ A, L.Perm M := by
  have := List.all_eq_true.1 h L hL
  simp only [e, decide_true, Bool.not_true, Bool.false_or, List.any_eq_true, List.isPerm_iff] at this
  exact this

theorem fair_perm {L M : List (Fin 3 → ℤ)} (h : L.Perm M) (e : Fair M) : Fair L := by
  have m : ∀ i j, moment L i j = moment M i j := fun i j => by
    unfold moment; rw [h.length_eq, (h.map _).sum_eq, (h.map _).sum_eq, (h.map _).sum_eq]
  unfold Fair; rw [m, m, m, m, m, m]; exact e

/-- **The least frame is the tetrahedron**, and it is the only one with four nodes. -/
theorem least_frame (L : List V) (h : ∀ r ∈ L, r ∈ ticks) (two : 2 ≤ L.length) (six : L.length ≤ 6) (e : Fair (L.map place)) :
    4 ≤ L.length ∧ ((L.map place).Perm corners ∨ (L.map place).Perm (0 :: corners) ∨ (L.map place).Perm (0 :: 0 :: corners) ∨ (L.map place).Perm (RestTicks.spacetimeTicks.map place)) := by
  obtain ⟨M, hM, p⟩ := picks_all steps (L.map place) fun a ha => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
    exact steps_all r (h r hr)
  have eM := fair_perm p e
  rw [List.length_map] at hM
  generalize hl : L.length = l at *
  interval_cases l
  · obtain ⟨A, hA, _⟩ := scan_find scan_two hM eM; simp at hA
  · obtain ⟨A, hA, _⟩ := scan_find scan_three hM eM; simp at hA
  · obtain ⟨A, hA, q⟩ := scan_find scan_four hM eM; rw [List.mem_singleton] at hA; subst hA
    exact ⟨le_rfl, .inl (p.symm.trans q)⟩
  · obtain ⟨A, hA, q⟩ := scan_find scan_five hM eM; rw [List.mem_singleton] at hA; subst hA
    exact ⟨by norm_num, .inr (.inl (p.symm.trans q))⟩
  · obtain ⟨A, hA, q⟩ := scan_find scan_six hM eM
    rw [List.mem_cons, List.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨by norm_num, .inr (.inr (.inl (p.symm.trans q)))⟩
    · exact ⟨by norm_num, .inr (.inr (.inr (p.symm.trans q)))⟩

/-! ## The rate -/

/-- **The sum of the ticks decides whether they part in space.** -/
theorem sum_decides {n : ℕ} (x : Fin n → V) (h : ∀ i, x i ∈ ticks) : (∀ i j, place (x i) = place (x j)) ↔ n * pairing (∑ i, x i) hop = far (∑ i, x i) := by
  have p := StepCharge.parting x
  rw [StepCharge.charge_fin x h] at p
  constructor
  · intro e
    have : ∑ i, ∑ j, far (x i - x j) = 0 := sum_eq_zero fun i _ => sum_eq_zero fun j _ => (far_zero _).2 (by rw [place_sub, e i j, sub_self])
    linarith
  · intro e i j
    have z : ∑ i, ∑ j, far (x i - x j) = 0 := by rw [p, e]; ring
    have a := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => far_nonneg _).1 z i (mem_univ i)
    have b := (sum_eq_zero_iff_of_nonneg fun j _ => far_nonneg _).1 a j (mem_univ j)
    rw [far_zero, place_sub, sub_eq_zero] at b
    exact b

end E8Transitions.Seed
