import PersistenceMechanics.Turning
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# A reversible step that adds sites

A box of a `d`-dimensional lattice with `n + 1` sites on a side. `insert r` puts one new site between each two
neighbours, in the reference state `r`.

* `old_sites_keep`: every old site keeps its state, at twice its place.
* `insert_injective`: nothing is lost. `system`: with a direction bit the step keeps PM's three requirements
  (`PersistenceMechanics.Turning`).
* `empty_grows`: empty space becomes more empty space.
* `empty_turns_iff`: an empty box can be undone exactly when its side is even. So a shrinking empty box halves until its
  side is odd. There it turns and grows ever after (`history_grows`).

**Allowed, not forced:** the reference state of a new site, and that all places insert in the same tick. Each tick
doubles the side here. Any other rule that loses nothing works as well, so this sets no rate.
-/

noncomputable section
namespace E8Transitions.Insert
open Filter

/-- A box: its side less one, and what each site holds. -/
abbrev Box (d : ℕ) (A : Type*) := Σ n : ℕ, (Fin d → Fin (n + 1)) → A

variable {d : ℕ} {A : Type*}

/-- Sites on a side. -/
def side (s : Box d A) : ℕ := s.1 + 1

/-- The old place a site came from. -/
def half {n : ℕ} (x : Fin d → Fin (2 * n + 1 + 1)) : Fin d → Fin (n + 1) := fun i => ⟨x i / 2, by omega⟩

/-- Where an old site goes. -/
def twice {n : ℕ} (x : Fin d → Fin (n + 1)) : Fin d → Fin (2 * n + 1 + 1) := fun i => ⟨2 * x i, by omega⟩

/-- One new site between each two neighbours, holding `r`. -/
def insert (r : A) (s : Box d A) : Box d A :=
  ⟨2 * s.1 + 1, fun x => if ∀ i, (x i : ℕ) % 2 = 0 then s.2 (half x) else r⟩

theorem side_insert (r : A) (s : Box d A) : side (insert r s) = 2 * side s := by simp only [side, insert]; ring

/-- **Old sites keep their state.** -/
theorem old_sites_keep (r : A) (s : Box d A) (x : Fin d → Fin (s.1 + 1)) : (insert r s).2 (twice x) = s.2 x := by
  have h : ∀ i, ((twice x i : Fin _) : ℕ) % 2 = 0 := fun i => by simp [twice]
  simp only [insert, h, implies_true, ite_true]
  exact congrArg s.2 (funext fun i => Fin.ext (by simp [half, twice]))

/-- **Nothing is lost.** -/
theorem insert_injective (r : A) : Function.Injective (insert (d := d) r) := by
  rintro ⟨n, s⟩ ⟨m, t⟩ h
  have hn : n = m := by have := congrArg Sigma.fst h; simp only [insert] at this; omega
  subst hn
  congr 1
  funext x
  have e : (insert r ⟨n, s⟩).2 = (insert r ⟨n, t⟩).2 := eq_of_heq (Sigma.mk.inj h).2
  exact (old_sites_keep r ⟨n, s⟩ x).symm.trans ((congrFun e _).trans (old_sites_keep r ⟨n, t⟩ x))

theorem box_finite [Finite A] (c : ℝ) : {s : Box d A | (side s : ℝ) ≤ c}.Finite := by
  refine (Set.finite_range fun x : Σ n : Fin (⌊c⌋₊ + 1), (Fin d → Fin (n + 1)) → A =>
    (⟨x.1, x.2⟩ : Box d A)).subset ?_
  rintro ⟨n, f⟩ h
  have : n + 1 ≤ ⌊c⌋₊ := Nat.le_floor (by simpa [side] using h)
  exact ⟨⟨⟨n, by omega⟩, f⟩, rfl⟩

/-- **The step keeps PM's requirements.** -/
def system [Finite A] (r : A) : PersistenceMechanics.Requirements.PMRequirements (Box d A × Bool) :=
  PersistenceMechanics.Turning.requirements (insert_injective r) (fun s => side s) box_finite

/-- **Every history ends up growing without bound.** -/
theorem history_grows [Finite A] (r : A) (x : Box d A × Bool) :
    Tendsto (fun n => side ((system r).step^[n] x).1) atTop atTop :=
  PersistenceMechanics.Turning.grows (insert_injective r) side
    (fun s => by rw [side_insert]; simp only [side]; omega) x

/-- An empty box of side `n + 1`. -/
def empty (d : ℕ) (r : A) (n : ℕ) : Box d A := ⟨n, fun _ => r⟩

/-- **Empty space becomes more empty space.** -/
theorem empty_grows (r : A) (n : ℕ) : insert r (empty d r n) = empty d r (2 * n + 1) := by
  simp only [insert, empty, ite_self]

/-- **An empty box turns exactly when its side is odd.** -/
theorem empty_turns_iff (r : A) (n : ℕ) : (¬ ∃ s, insert r s = empty d r n) ↔ Odd (side (empty d r n)) := by
  rw [← Nat.not_even_iff_odd, not_iff_not]
  constructor
  · rintro ⟨s, h⟩; rw [← h, side_insert]; exact even_two_mul _
  · rintro ⟨k, hk⟩
    simp only [side, empty] at hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    refine ⟨empty d r j, ?_⟩
    rw [empty_grows]
    congr 1; omega

end E8Transitions.Insert
