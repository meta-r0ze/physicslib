import E8Action.Machine.NativeCarrierState
import E8Action.Machine.NativePacketRouting
import E8Action.Machine.CarrierWeyl

/-!
# Cells are kept. Occupied sites are not

A **cell** is a site with a carrier label. A **site** is occupied if one of its eight cells is. `NativeCarrierState.occupation_preserved` counts cells.

**One tick can turn one occupied site into two.** The live labels go one way along the ring and the record labels go the other way (`live_goes`, `record_goes`). The other four labels stay (`idle_stays`).
* `separates`: a live and a record channel at one site are at two sites after one tick, if the two neighbours are not one site. `ring_separates`: so on a ring of three sites.
* Nothing is copied. There are two occupied cells before and after.

**How far does it go?** `kind` gives the three groups: live, record, idle.
* `together`: labels of one kind that start at one site stay together, for each word of ticks, whatever the coupling site and the neighbours are. So `at_most_three`: one site becomes at most three. `three_reached`: three is reached in one tick.

**With root events between the ticks the groups open.** The simple roots of `CarrierWeyl` permute the labels at each site. Together they exchange the four axes.
* `four_places`: let four channels at one site lie on the four axes. Three ticks and six root events bring them to four sites, displaced by any four vectors with the sum zero. The corners of a tetrahedron are such vectors (`tetrahedron_reached`). **So the machine can separate four channels, and it copies nothing.**
* `opposite_together`: a label and its opposite (`2e` and `-2e`) always go to one site, for each program. So the machine never sends opposite carriers opposite ways.
* The neighbour permutation of each tick and the order of the events are a supplied program. The reference protocol has one neighbour permutation and no such program.

**Other classes.** `packet_together`: in a packet hop (`NativePacketRouting`) all eight labels of a site go to one site. So it keeps the number of occupied sites. Label-dependent routing is there for the vector class only.

| Word | Meaning | Made here? |
| --- | --- | --- |
| Cell | A site and a label | Kept in number |
| Occupied site | A site with an occupied cell | Yes, up to three by ticks, and four by the program |
| Amplitude on several sites | One excitation, spread. `one_cell_one_site`: an occupied cell by itself is at one site at each tick | Needs an amplitude on more than one cell at the start, or a coherent gate |
| Record that lasts by itself | An admitted execution with its own reference | No. Nothing here gives a channel a reference |
-/

noncomputable section
namespace E8Action.SiteSeparation
open NativeCarrierState hiding C
open NativeCarrierProtocol CarrierEvents

variable {X : Type*} [DecidableEq X]

/-- Where the content of a cell goes in one tick. -/
def goes (o : X) (e : Equiv.Perm X) : Equiv.Perm (X × C) := (lookup o e).symm

theorem goes_iff {o : X} {e : Equiv.Perm X} {p q : X × C} : goes o e p = q ↔ lookup o e q = p := by
  rw [goes, Equiv.symm_apply_eq, eq_comm]

/-- **Content moves with `goes`**, for each alphabet. -/
theorem content_moves [Fintype X] {A : Type*} (o : X) (e : Equiv.Perm X) (s : Config X A) (p : X × C) : tick o e s (goes o e p) = s p := by
  change s (lookup o e ((lookup o e).symm p)) = s p
  rw [Equiv.apply_symm_apply]

theorem live_goes (o : X) (e : Equiv.Perm X) (x : X) (i : Fin 2) :
    goes o e (x, ActualRootRepair.label (.inl i)) = (e x, ActualRootRepair.label (if e x = o then .inr i else .inl i)) := by
  rw [goes_iff, lookup_label]
  refine congrArg labels (?_ : portStep o e (e x, if e x = o then .inr i else .inl i) = (x, .inl i))
  change stream e (e x, if e x = o then Equiv.sumComm _ _ (if e x = o then .inr i else .inl i) else if e x = o then .inr i else .inl i) = _
  by_cases h : e x = o
  · rw [ite_eq_left h, ite_eq_left h]; exact congrArg (·, Sum.inl i) (e.symm_apply_apply x)
  · rw [ite_eq_right h, ite_eq_right h]; exact congrArg (·, Sum.inl i) (e.symm_apply_apply x)

theorem record_goes (o : X) (e : Equiv.Perm X) (x : X) (i : Fin 2) :
    goes o e (x, ActualRootRepair.label (.inr i)) = (e⁻¹ x, ActualRootRepair.label (if e⁻¹ x = o then .inl i else .inr i)) := by
  rw [goes_iff, lookup_label]
  refine congrArg labels (?_ : portStep o e (e⁻¹ x, if e⁻¹ x = o then .inl i else .inr i) = (x, .inr i))
  change stream e (e⁻¹ x, if e⁻¹ x = o then Equiv.sumComm _ _ (if e⁻¹ x = o then .inl i else .inr i) else if e⁻¹ x = o then .inl i else .inr i) = _
  by_cases h : e⁻¹ x = o
  · rw [ite_eq_left h, ite_eq_left h]; exact congrArg (·, Sum.inr i) (e.apply_symm_apply x)
  · rw [ite_eq_right h, ite_eq_right h]; exact congrArg (·, Sum.inr i) (e.apply_symm_apply x)

theorem idle_stays (o : X) (e : Equiv.Perm X) (x : X) (c : C) (h : c ∉ Set.range ActualRootRepair.label) : goes o e (x, c) = (x, c) := by
  rw [goes_iff]; exact lookup_unused o e x c h

/-! ## Sites -/

/-- The occupied sites. -/
def sites [Fintype X] (s : Config X Bool) : Finset X := Finset.univ.filter fun x => ∃ c, s (x, c) = true

/-- Two channels at the site `x`: one live and one record. -/
def pair (x : X) : Config X Bool := fun q => decide (q = (x, ActualRootRepair.label (.inl 0)) ∨ q = (x, ActualRootRepair.label (.inr 0)))

theorem pair_sites [Fintype X] (x : X) : sites (pair x) = {x} := by
  ext y
  simp only [sites, pair, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨c, h | h⟩ <;> exact h.1
  · rintro rfl; exact ⟨_, .inl ⟨rfl, rfl⟩⟩

/-- **One tick, and one site is two.** The coupling site can be anywhere. -/
theorem separates [Fintype X] (o : X) (e : Equiv.Perm X) (x : X) (ne : e x ≠ e⁻¹ x) :
    (sites (pair x)).card = 1 ∧ sites (tick o e (pair x)) = {e x, e⁻¹ x} ∧ (sites (tick o e (pair x))).card = 2 ∧ occupation (tick o e (pair x)) = occupation (pair x) := by
  have s : sites (tick o e (pair x)) = {e x, e⁻¹ x} := by
    ext y
    simp only [sites, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨c, h⟩
      obtain ⟨p, hp⟩ := (goes o e).surjective (y, c)
      rw [← hp, content_moves] at h
      simp only [pair, decide_eq_true_eq] at h
      rcases h with rfl | rfl
      · rw [live_goes] at hp; exact .inl (congrArg Prod.fst hp).symm
      · rw [record_goes] at hp; exact .inr (congrArg Prod.fst hp).symm
    · rintro (rfl | rfl)
      · exact ⟨_, by rw [← live_goes o e x 0, content_moves]; simp [pair]⟩
      · exact ⟨_, by rw [← record_goes o e x 0, content_moves]; simp [pair]⟩
  exact ⟨by rw [pair_sites]; rfl, s, by rw [s, Finset.card_pair ne], occupation_preserved o e _⟩

/-- **On a ring of three sites.** -/
theorem ring_separates (o x : Fin 3) : (sites (pair x)).card = 1 ∧ (sites (tick o (finRotate 3) (pair x))).card = 2 := by
  have h := separates o (finRotate 3) x (by revert x; decide)
  exact ⟨h.1, h.2.2.1⟩

/-! ## Three groups -/

/-- Live `0`, record `1`, idle `2`. -/
def kind (c : C) : Fin 3 := if c = ActualRootRepair.label (.inl 0) ∨ c = ActualRootRepair.label (.inl 1) then 0 else
  if c = ActualRootRepair.label (.inr 0) ∨ c = ActualRootRepair.label (.inr 1) then 1 else 2

theorem kinds (c : C) : (∃ i, c = ActualRootRepair.label (.inl i) ∧ kind c = 0) ∨ (∃ i, c = ActualRootRepair.label (.inr i) ∧ kind c = 1) ∨ (c ∉ Set.range ActualRootRepair.label ∧ kind c = 2) := by
  have k : ∀ c : C, (∃ i, c = ActualRootRepair.label (.inl i) ∧ kind c = 0) ∨ (∃ i, c = ActualRootRepair.label (.inr i) ∧ kind c = 1) ∨ ((∀ j, ActualRootRepair.label j ≠ c) ∧ kind c = 2) := by decide +kernel
  rcases k c with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨fun ⟨j, hj⟩ => h.1 j hj, h.2⟩)

theorem kind_label : (∀ i, kind (ActualRootRepair.label (.inl i)) = 0) ∧ ∀ i, kind (ActualRootRepair.label (.inr i)) = 1 := by decide +kernel

/-- Where a kind at a site goes, and which kind it is then. -/
def kindGoes (o : X) (e : Equiv.Perm X) (p : X × Fin 3) : X × Fin 3 :=
  if p.2 = 0 then (e p.1, if e p.1 = o then 1 else 0) else if p.2 = 1 then (e⁻¹ p.1, if e⁻¹ p.1 = o then 0 else 1) else p

theorem one_kind (o : X) (e : Equiv.Perm X) (p : X × C) : ((goes o e p).1, kind (goes o e p).2) = kindGoes o e (p.1, kind p.2) := by
  obtain ⟨x, c⟩ := p
  rcases kinds c with ⟨i, rfl, h⟩ | ⟨i, rfl, h⟩ | ⟨h, k⟩
  · rw [live_goes]; simp only [kindGoes, h]
    by_cases z : e x = o <;> simp [z, kind_label.1, kind_label.2]
  · rw [record_goes]; simp only [kindGoes, h]
    by_cases z : e⁻¹ x = o <;> simp only [z, ite_true, ite_false, kind_label.1, kind_label.2] <;> simp
  · rw [idle_stays o e x c h]; simp [kindGoes, k]

/-- A word of ticks. Each has its own coupling site and its own neighbours. -/
def run (w : List (X × Equiv.Perm X)) (p : X × C) : X × C := w.foldl (fun q t => goes t.1 t.2 q) p

/-- **Labels of one kind stay together.** -/
theorem together (w : List (X × Equiv.Perm X)) (x : X) {c d : C} (h : kind c = kind d) : (run w (x, c)).1 = (run w (x, d)).1 ∧ kind (run w (x, c)).2 = kind (run w (x, d)).2 := by
  suffices k : ∀ p q : X × C, p.1 = q.1 → kind p.2 = kind q.2 → (run w p).1 = (run w q).1 ∧ kind (run w p).2 = kind (run w q).2 from k _ _ rfl h
  induction w with
  | nil => exact fun p q a b => ⟨a, b⟩
  | cons t w ih =>
    intro p q a b
    have e : ((goes t.1 t.2 p).1, kind (goes t.1 t.2 p).2) = ((goes t.1 t.2 q).1, kind (goes t.1 t.2 q).2) := by rw [one_kind, one_kind, a, b]
    exact ih _ _ (Prod.ext_iff.1 e).1 (Prod.ext_iff.1 e).2

/-- **One site becomes at most three**, by any word of ticks. -/
theorem at_most_three (w : List (X × Equiv.Perm X)) (x : X) : (Finset.univ.image fun c : C => (run w (x, c)).1).card ≤ 3 := by
  let rep : Fin 3 → C := ![ActualRootRepair.label (.inl 0), ActualRootRepair.label (.inr 0), ⟨![2, 2, 4, 2], by decide +kernel⟩]
  have hr : ∀ c, kind (rep (kind c)) = kind c := by decide +kernel
  have s : (Finset.univ.image fun c : C => (run w (x, c)).1) ⊆ Finset.univ.image fun k : Fin 3 => (run w (x, rep k)).1 := by
    intro y hy
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_image.2 ⟨kind c, Finset.mem_univ _, (together w x (hr c)).1⟩
  exact (Finset.card_le_card s).trans (Finset.card_image_le.trans (by simp))

/-- **Three is reached** in one tick, on a ring of three sites. -/
theorem three_reached (o x : Fin 3) : Finset.univ.image (fun c : C => (run [(o, finRotate 3)] (x, c)).1) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro y
  have k : ∀ x y : Fin 3, y = finRotate 3 x ∨ y = (finRotate 3)⁻¹ x ∨ y = x := by decide
  rcases k x y with h | h | h
  · exact Finset.mem_image.2 ⟨ActualRootRepair.label (.inl 0), Finset.mem_univ _, by simp only [run, List.foldl]; rw [live_goes, h]⟩
  · exact Finset.mem_image.2 ⟨ActualRootRepair.label (.inr 0), Finset.mem_univ _, by simp only [run, List.foldl]; rw [record_goes, h]⟩
  · refine Finset.mem_image.2 ⟨⟨![2, 2, 4, 2], by decide +kernel⟩, Finset.mem_univ _, ?_⟩
    simp only [run, List.foldl]
    rw [idle_stays _ _ _ _ (by rintro ⟨j, hj⟩; revert j; decide +kernel), h]

/-- **An occupied cell by itself is at one site at each tick.** -/
theorem one_cell_one_site [Fintype X] (o : X) (e : Equiv.Perm X) (p : X × C) : sites (tick o e (oneHot p)) = {(goes o e p).1} := by
  rw [oneHot_step]
  ext y
  rw [sites, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨-, c, h⟩
    by_cases k : (y, c) = (lookup o e).symm p
    · exact congrArg Prod.fst k
    · rw [oneHot, ite_eq_right k] at h; exact absurd h (by decide)
  · rintro rfl
    exact ⟨Finset.mem_univ _, ((lookup o e).symm p).2, by rw [oneHot, ite_eq_left]; rfl⟩

/-! ## With root events between the ticks -/

/-- The label on the axis `k`. -/
def axisLabel : Fin 4 → C := ![⟨![4, 2, 2, 2], by decide +kernel⟩, ⟨![2, 4, 2, 2], by decide +kernel⟩, ⟨![2, 2, 4, 2], by decide +kernel⟩, ⟨![2, 2, 2, 4], by decide +kernel⟩]

/-- The first three simple roots exchange axes that are next to each other. -/
theorem roots_exchange : ∀ j : Fin 3, ∀ k, CarrierWeyl.simple 0 j.castSucc (axisLabel k) = axisLabel (Equiv.swap j.castSucc j.succ k) := by decide +kernel

theorem axis_kinds : axisLabel 0 = ActualRootRepair.label (.inl 0) ∧ axisLabel 1 = ActualRootRepair.label (.inr 0) ∧ (∀ j, ActualRootRepair.label j ≠ axisLabel 2) ∧ ∀ j, ActualRootRepair.label j ≠ axisLabel 3 := by decide +kernel

inductive Step (X : Type*)
  | tick (o : X) (e : Equiv.Perm X)
  | root (j : Fin 4)

/-- A tick, or one simple root at each site. Both are permutations of the cells. -/
def act : Step X → Equiv.Perm (X × C)
  | .tick o e => goes o e
  | .root j => (Equiv.refl X).prodCongr (CarrierWeyl.simple 0 j)

def play (w : List (Step X)) (p : X × C) : X × C := w.foldl (fun q t => act t q) p

theorem play_injective (w : List (Step X)) : Function.Injective (play w) := by
  induction w with
  | nil => exact fun _ _ h => h
  | cons t w ih => exact fun p q h => (act t).injective (ih h)

/-- Three ticks, and root events that bring the right channel to the right axis. -/
def program [AddGroup X] (o : X) (a b d : X) : List (Step X) :=
  [.tick o (Equiv.addRight a), .root 0, .root 1, .tick o (Equiv.addRight b), .root 2, .root 1, .root 0, .root 1, .tick o (Equiv.addRight d)]

/-- **Four channels at one site go to four places.** The coupling site is off their way. The four displacements add up to zero. -/
theorem four_places [AddCommGroup X] (o x : X) (v : Fin 4 → X) (z : ∑ k, v k = 0)
    (off : x + v 0 ≠ o ∧ x - v 0 ≠ o ∧ x + v 1 ≠ o ∧ x - (v 0 + v 1) ≠ o ∧ x + v 2 ≠ o ∧ x + v 3 ≠ o) (k : Fin 4) :
    (play (program o (v 0) (v 0 + v 1) (v 3)) (x, axisLabel k)).1 = x + v k := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := off
  obtain ⟨l0, l1, l2, l3⟩ := axis_kinds
  have t0 (a y : X) (h : y + a ≠ o) : goes o (Equiv.addRight a) (y, axisLabel 0) = (y + a, axisLabel 0) := by
    rw [l0, live_goes]; simp [h]
  have t1 (a y : X) (h : y - a ≠ o) : goes o (Equiv.addRight a) (y, axisLabel 1) = (y - a, axisLabel 1) := by
    have : (Equiv.addRight a)⁻¹ y = y - a := by rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; simp
    rw [l1, record_goes, this, ite_eq_right h]
  have t2 (a y : X) : goes o (Equiv.addRight a) (y, axisLabel 2) = (y, axisLabel 2) := idle_stays _ _ _ _ fun ⟨j, hj⟩ => l2 j hj
  have t3 (a y : X) : goes o (Equiv.addRight a) (y, axisLabel 3) = (y, axisLabel 3) := idle_stays _ _ _ _ fun ⟨j, hj⟩ => l3 j hj
  obtain ⟨a0, a1, a3, b0, b1, b2, b3, c0, c2, c3⟩ : (CarrierWeyl.simple 0 0 (axisLabel 0) = axisLabel 1 ∧ CarrierWeyl.simple 0 0 (axisLabel 1) = axisLabel 0 ∧ CarrierWeyl.simple 0 0 (axisLabel 3) = axisLabel 3 ∧
      CarrierWeyl.simple 0 1 (axisLabel 0) = axisLabel 0 ∧ CarrierWeyl.simple 0 1 (axisLabel 1) = axisLabel 2 ∧ CarrierWeyl.simple 0 1 (axisLabel 2) = axisLabel 1 ∧ CarrierWeyl.simple 0 1 (axisLabel 3) = axisLabel 3 ∧
      CarrierWeyl.simple 0 2 (axisLabel 0) = axisLabel 0 ∧ CarrierWeyl.simple 0 2 (axisLabel 2) = axisLabel 3 ∧ CarrierWeyl.simple 0 2 (axisLabel 3) = axisLabel 2) := by decide +kernel
  have a2 : CarrierWeyl.simple 0 0 (axisLabel 2) = axisLabel 2 := by decide +kernel
  have c1 : CarrierWeyl.simple 0 2 (axisLabel 1) = axisLabel 1 := by decide +kernel
  have z2 : v 0 + v 1 + v 2 + v 3 = 0 := by rw [← z, Fin.sum_univ_four]
  have e1 : x - v 0 + (v 0 + v 1) = x + v 1 := by abel
  have e2 : x - (v 0 + v 1) - v 3 = x + v 2 := by
    rw [← sub_eq_zero]; rw [← neg_eq_zero, ← z2]; abel
  have m (j : Fin 4) (y : X) (c : C) : act (.root j) (y, c) = (y, CarrierWeyl.simple 0 j c) := rfl
  have n (e : Equiv.Perm X) (p : X × C) : act (.tick o e) p = goes o e p := rfl
  simp only [play, program, List.foldl]
  fin_cases k
  · simp only [Fin.zero_eta, n, m]
    rw [t0 _ _ h0, a0, b1, t2, c2, b3, a3, b3, t3]
  · simp only [Fin.mk_one, n, m]
    rw [t1 _ _ h1, a1, b0, t0 _ _ (by rw [e1]; exact h2), e1, c0, b0, a0, b1, t2]
  · simp only [Fin.reduceFinMk, n, m]
    rw [t2, a2, b2, t1 _ _ h3, c1, b1, a2, b2, t1 _ _ (by rw [e2]; exact h4), e2]
  · simp only [Fin.reduceFinMk, n, m]
    rw [t3, a3, b3, t3, c3, b2, a1, b0, t0 _ _ h5]

/-- **Opposite labels stay together**, for each program. Ticks do not tell a label from its opposite, and root events keep opposites opposite. -/
theorem opposite_together (w : List (Step X)) (x : X) (c : C) : play w (x, CarrierParity.antipode 0 c) = ((play w (x, c)).1, CarrierParity.antipode 0 (play w (x, c)).2) := by
  have lab : (∀ i : Fin 2, CarrierParity.antipode 0 (ActualRootRepair.label (.inl i)) = ActualRootRepair.label (.inl (1 - i))) ∧ ∀ i : Fin 2, CarrierParity.antipode 0 (ActualRootRepair.label (.inr i)) = ActualRootRepair.label (.inr (1 - i)) := by decide +kernel
  have idle : ∀ c : C, (∀ j, ActualRootRepair.label j ≠ c) → ∀ j, ActualRootRepair.label j ≠ CarrierParity.antipode 0 c := by decide +kernel
  have rt : ∀ (j : Fin 4) (c : C), CarrierWeyl.simple 0 j (CarrierParity.antipode 0 c) = CarrierParity.antipode 0 (CarrierWeyl.simple 0 j c) := by decide +kernel
  have one (t : Step X) (p : X × C) : act t (p.1, CarrierParity.antipode 0 p.2) = ((act t p).1, CarrierParity.antipode 0 (act t p).2) := by
    obtain ⟨x, c⟩ := p
    cases t with
    | root j => exact Prod.ext rfl (rt j c)
    | tick o e =>
      change goes o e (x, CarrierParity.antipode 0 c) = ((goes o e (x, c)).1, CarrierParity.antipode 0 (goes o e (x, c)).2)
      rcases kinds c with ⟨i, rfl, -⟩ | ⟨i, rfl, -⟩ | ⟨h, -⟩
      · rw [lab.1, live_goes, live_goes]; by_cases z : e x = o <;> simp only [z, ite_true, ite_false, lab.1, lab.2]
      · rw [lab.2, record_goes, record_goes]; by_cases z : e⁻¹ x = o <;> simp only [z, ite_true, ite_false, lab.1, lab.2]
      · rw [idle_stays o e x c h, idle_stays o e x _ fun ⟨j, hj⟩ => idle c (fun j hj => h ⟨j, hj⟩) j hj]
  induction w generalizing x c with
  | nil => rfl
  | cons t w ih =>
    change play w (act t (x, CarrierParity.antipode 0 c)) = _
    rw [one t (x, c)]; exact ih _ _

/-- The corners of a tetrahedron in a periodic cubic box. -/
def corners : Fin 4 → Fin 3 → ZMod 7 := ![![-1, -1, -1], ![-1, 1, 1], ![1, -1, 1], ![1, 1, -1]]

/-- **From one site to the four corners.** -/
theorem tetrahedron_reached : ∃ w : List (Step (Fin 3 → ZMod 7)), w.length = 9 ∧ (∀ k, (play w (0, axisLabel k)).1 = corners k) ∧ Function.Injective corners := by
  refine ⟨program ![3, 3, 3] (corners 0) (corners 0 + corners 1) (corners 3), rfl, fun k => ?_, by decide +kernel⟩
  rw [four_places _ _ corners (by decide +kernel) (by decide +kernel) k, zero_add]

/-! ## Packet hops -/

omit [DecidableEq X] in
/-- **A packet hop keeps a site together.** Its content goes to one site, whatever the label is. -/
theorem packet_together [Fintype X] (c : Fin 3) (e : Equiv.Perm X) (p : X → NativePacketLinks.Action c) (x : X) (u v : Carrier c) :
    ((NativePacketRouting.lookup c e p).symm (x, u)).1 = ((NativePacketRouting.lookup c e p).symm (x, v)).1 := rfl

end E8Action.SiteSeparation
