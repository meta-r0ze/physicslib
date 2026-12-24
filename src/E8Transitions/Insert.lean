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

/- On bare boxes, allowing only stay, this insertion and its exact
undo leaves only fixed points and swaps. The proof uses the unique
larger neighbour and descent, with no probabilistic balance assumption. -/
private theorem bare_up (r : A) (step : Equiv.Perm (Box d A))
    (edges : ∀ x, step x = x ∨ step x = insert r x ∨ insert r (step x) = x) :
    ∀ x, step x = insert r x → step (step x) = x := by
    intro x go
    induction h : side x using Nat.strong_induction_on generalizing x with
    | h n ih =>
      obtain ⟨y, hy⟩ := step.surjective x
      rcases edges y with stay | grow | shrink
      · rw [← hy, stay, stay, stay]
      · have lt : side y < n := by
          rw [← h, ← hy, grow, side_insert]
          unfold side
          omega
        have back := ih (side y) lt y grow rfl
        rw [hy] at back
        rw [back, hy]
      · rw [hy] at shrink
        rw [go, shrink, hy]

/-- Without auxiliary state the exact insert/undo graph supports only
stays and two-cycles. This restriction on edges is essential. -/
theorem bare_involutive (r : A) (step : Equiv.Perm (Box d A))
    (edges : ∀ x, step x = x ∨ step x = insert r x ∨ insert r (step x) = x) :
    Function.Involutive step := by
  intro x
  rcases edges x with stay | grow | shrink
  · rw [stay, stay]
  · exact bare_up r step edges x grow
  · have rev (y : Box d A) : step.symm y = y ∨ step.symm y = insert r y ∨
        insert r (step.symm y) = y := by
      have h := edges (step.symm y)
      rw [step.apply_symm_apply] at h
      rcases h with a | a | a
      · exact .inl a.symm
      · exact .inr (.inr a.symm)
      · exact .inr (.inl a.symm)
    have h := bare_up r step.symm rev (step x) (by rw [step.symm_apply_apply, shrink])
    rw [step.symm_apply_apply] at h
    exact (congrArg step h.symm).trans (step.apply_symm_apply x)

/-- No extra register is required in general. On empty boxes, even
side lengths descend by two, side two goes to one and odd sides ascend
by two. Direction is recoverable from size. -/
theorem bare_escape (d : ℕ) :
    ∃ step : Equiv.Perm (Box d Unit), ∀ n : ℕ,
      side (step^[n] (empty d () 0)) = 2*n+1 := by
  let f (n : ℕ) := if n % 2 = 0 then n + 2 else n - 2
  let g (n : ℕ) := if n = 0 then 1 else if n % 2 = 1 then n + 2 else n - 2
  let step : Equiv.Perm (Box d Unit) := {
    toFun := fun x => empty d () (f x.1)
    invFun := fun x => empty d () (g x.1)
    left_inv := by
      rintro ⟨n,u⟩
      have h : g (f n) = n := by
        match n with
        | 0 | 1 => norm_num [g, f]
        | n+2 => simp only [g, f, Nat.add_mod_right, Nat.add_sub_cancel]; split_ifs <;> first | contradiction | omega
      change empty d () (g (f n)) = _
      rw [h]
      exact congrArg (Sigma.mk n) (Subsingleton.elim _ _)
    right_inv := by
      rintro ⟨n,u⟩
      have h : f (g n) = n := by
        match n with
        | 0 | 1 => norm_num [g, f]
        | n+2 => simp only [f, g, Nat.add_mod_right, Nat.add_sub_cancel]; split_ifs <;> first | contradiction | omega
      change empty d () (f (g n)) = _
      rw [h]
      exact congrArg (Sigma.mk n) (Subsingleton.elim _ _) }
  refine ⟨step, fun n => ?_⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    unfold side at ih ⊢
    change f _ + 1 = _
    unfold f
    split <;> omega

end E8Transitions.Insert
