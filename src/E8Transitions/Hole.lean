import E8Transitions.Alike
import Mathlib.Tactic
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# A hole and an empty node

An empty node is a site in the reference state. A hole is a place with no site. Are they the same?

* `shows`: no. Let signals move one step per tick, and let nothing be lost. A signal that heads into a missing site is out
  again after one tick, beside the hole and heading away. Through a node it is still inside after one tick (`through`).
  A place that keeps a signal for a tick is a node. So a hole can always be read, and what cannot be read is not a hole.
* `has_edge`: a set of sites with a hole has a site with a step that leads out of the set.
* `empty_opens_none`: empty space cannot open a hole at one place. A rule that is the same at every site opens a hole
  everywhere or nowhere.
* `fill_needs_record`: a hole cannot become an empty node unless a record of it goes somewhere.
* `add_seen_iff`: an empty node put into a row changes nothing, unless something loaded lies beyond it. In empty space the
  state before and the state after are the same state, so no event took place and there is nothing to pay for.

So empty space has no holes, does not make them, and does not show new nodes. A hole is a difference from the reference,
as a load is. New nodes are read only as a greater distance between loads.

**Premises:** a signal goes straight and one step per tick wherever there is a site; the update is the same at every site
and is exact. If instead an outcome is registered at one place, `empty_opens_none` does not apply there.
-/

namespace E8Transitions.Hole
open Function

section Signal
variable {G : Type*} [AddGroup G]

/-- A signal: where it is and the step it takes each tick. -/
abbrev Signal (G : Type*) := G × G

/-- One tick through sites. -/
def free (s : Signal G) : Signal G := (s.1 + s.2, s.2)

/-- **Through a node.** After one tick the signal is inside, and after two it is out on the other side. -/
theorem through (d : G) : free (-d, d) = (0, d) ∧ free (free (-d, d)) = (d, d) := by simp [free]

/-- **A hole shows.** Let the site `0` be missing, and let signals go straight wherever there is a site to go to. If no two
signals merge, a signal that heads into the hole is out of it after one tick: it is one step `e` away and heads away by `e`. -/
theorem shows (T : {s : Signal G // s.1 ≠ 0} → {s : Signal G // s.1 ≠ 0}) (keep : Injective T)
    (straight : ∀ s, (free s.1).1 ≠ 0 → (T s).1 = free s.1) (d : G) (hd : d ≠ 0) :
    ∃ e, e ≠ 0 ∧ (T ⟨(-d, d), neg_ne_zero.2 hd⟩).1 = (e, e) := by
  rcases h : T ⟨(-d, d), neg_ne_zero.2 hd⟩ with ⟨⟨y, e⟩, hy⟩
  have key : y = e := by
    by_contra hne
    have hs : y - e ≠ 0 := sub_ne_zero.2 hne
    have hT : T ⟨(y - e, e), hs⟩ = ⟨(y, e), hy⟩ :=
      Subtype.ext ((straight ⟨(y - e, e), hs⟩ (by simpa [free] using hy)).trans (by simp [free]))
    have := congrArg (fun s => s.1.1 + s.1.2) (keep (hT.trans h.symm))
    simp only [sub_add_cancel, neg_add_cancel] at this
    exact hy this
  exact ⟨e, key ▸ hy, Prod.ext key rfl⟩

/-- **A hole has an edge.** If steps `D` reach every site and some sites are there and some are not, then a step in `D`,
taken forward or back, leads from a site that is there to one that is not. -/
theorem has_edge {D : Set G} (reach : AddSubgroup.closure D = ⊤) (there : Set G) (some_ : there.Nonempty)
    (hole : there ≠ Set.univ) : ∃ x ∈ there, ∃ d ∈ D, x + d ∉ there ∨ x + -d ∉ there := by
  by_contra h
  push Not at h
  refine hole (Set.eq_univ_of_forall fun z => ?_)
  obtain ⟨o, ho⟩ := some_
  have all : ∀ g : G, ∀ x ∈ there, x + g ∈ there ∧ x + -g ∈ there := fun g => by
    have hg : g ∈ AddSubgroup.closure D := reach ▸ AddSubgroup.mem_top g
    induction hg using AddSubgroup.closure_induction with
    | mem d hd => exact fun x hx => h x hx d hd
    | zero => simp
    | add a b _ _ ha hb =>
      intro x hx
      rw [neg_add_rev, ← add_assoc, ← add_assoc]
      exact ⟨(hb _ (ha x hx).1).1, (ha _ (hb x hx).2).2⟩
    | neg a _ ha => intro x hx; rw [neg_neg]; exact (ha x hx).symm
  simpa using (all (-o + z) o ho).1

/-- **Empty space opens no hole.** If the update is the same at every site, then after a tick every site of an empty lattice
looks the same. So there is a hole everywhere or nowhere. -/
theorem empty_opens_none {A : Type*} (step : (G → Option A) → (G → Option A))
    (same : ∀ s w, step (fun x => s (x + w)) = fun x => step s (x + w)) (r : A) (n : ℕ) :
    (∀ x, step^[n] (fun _ => some r) x = none) ∨ (∀ x, step^[n] (fun _ => some r) x ≠ none) := by
  have all : ∀ x, step^[n] (fun _ => some r) x = step^[n] (fun _ => some r) 0 := fun x => by
    have h := congrFun (Alike.alike_stays step (fun s y => s (y + x)) (fun s => same s x)
      (s := fun _ => some r) rfl n) 0
    simpa only [zero_add] using h
  by_cases h : step^[n] (fun _ => some r) 0 = none
  · exact .inl fun x => (all x).trans h
  · exact .inr fun x => (all x).symm ▸ h

end Signal

/-- **A hole cannot be filled without a record.** If a hole becomes an empty node and an empty node stays one, two states merge. -/
theorem fill_needs_record {A : Type*} (step : Option A → Option A) (r : A) (filled : step none = some r)
    (keep : step (some r) = some r) : ¬ Function.Injective step := fun h =>
  Option.some_ne_none r (h (keep.trans filled.symm))

/-- Put a node `r` at the place `0`. Every node from there on moves up by one. -/
def add {A : Type*} (r : A) (row : ℤ → A) (k : ℤ) : A := if k < 0 then row k else if k = 0 then r else row (k - 1)

/-- **A new empty node is seen only by what lies beyond it.** The row is unchanged exactly when every node from there on was
already like the new one. -/
theorem add_seen_iff {A : Type*} (r : A) (row : ℤ → A) : add r row = row ↔ ∀ k, 0 ≤ k → row k = r := by
  constructor
  · intro h k hk
    induction k, hk using Int.leInduction with
    | base => simpa [add] using (congrFun h 0).symm
    | succ k hk ih =>
      have := congrFun h (k + 1)
      simp only [add, show ¬k + 1 < 0 by omega, show k + 1 ≠ 0 by omega, ite_false, add_sub_cancel_right] at this
      exact this.symm.trans ih
  · intro h
    funext k
    simp only [add]
    split_ifs with h1 h2
    · rfl
    · rw [h2, h 0 le_rfl]
    · rw [h (k - 1) (by omega), h k (by omega)]

end E8Transitions.Hole
