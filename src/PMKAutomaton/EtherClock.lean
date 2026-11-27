import PMKAutomaton.ClockReferenceBoundary

/-!
# Candidate ether: an observable local clock at each site

This is a candidate background, not an identification of the certified rest
vacuum. Each site holds the existing Fin 43 clock, with its existing advance.
The uniform orbit is an ether: stationary as an invariant family of patterns,
not a pointwise fixed field and not an unobservable complex global phase.
No synchronization or correction is derived. Spatial phase errors persist.
All results below are about this explicitly supplied candidate structure.
-/
namespace PMKAutomaton.EtherClock
abbrev Phase := Fin 43
abbrev Field (X : Type*) := X → Phase

def advance (X : Type*) : Equiv.Perm (Field X) where
  toFun e x := finRotate 43 (e x)
  invFun e x := (finRotate 43).symm (e x)
  left_inv e := by funext x; exact (finRotate 43).symm_apply_apply _
  right_inv e := by funext x; exact (finRotate 43).apply_symm_apply _

def uniform {X : Type*} (t : Phase) : Field X := fun _ => t

def reindex {X : Type*} (p : Equiv.Perm X) (e : Field X) : Field X := e ∘ p

def reverse {X : Type*} (e : Field X) : Field X := fun x => -e x

theorem translation_invariant {X : Type*} (p : Equiv.Perm X) (e : Field X) :
    advance X (reindex p e) = reindex p (advance X e) := rfl

theorem uniform_advance {X : Type*} (t : Phase) :
    advance X (uniform t) = uniform (finRotate 43 t) := rfl

theorem reverse_involutive {X : Type*} : Function.Involutive (reverse (X := X)) := by
  intro e; funext x; exact neg_neg _

theorem reverse_advance {X : Type*} (e : Field X) :
    advance X (reverse (advance X e)) = reverse e := by
  funext x
  change finRotate 43 (-(finRotate 43 (e x))) = -(e x)
  simp [finRotate_apply,neg_add_rev,add_comm]

theorem iterate_reading {X : Type*} (e : Field X) (n : ℕ) (x : X) :
    ((advance X)^[n] e) x = (finRotate 43)^[n] (e x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change finRotate 43 (((advance X)^[n] e) x) = _
    rw [ih,Function.iterate_succ_apply']

theorem period {X : Type*} (e : Field X) : (advance X)^[43] e = e := by
  funext x
  rw [iterate_reading]
  exact PMAction.CarrierReferenceCycle.clock_closes (e x)

theorem not_fixed {X : Type*} (e : Field X) (x : X) : advance X e ≠ e := by
  intro h
  exact ClockReferenceBoundary.advance_ne_phase (e x) (congrFun h x)

/-- The observable local phase is exactly the retained site value. -/
theorem local_zero (t : Phase) (x : X) :
    ClockedRootTrials.fire (true,false) ((uniform t : Field X) x) =
      ClockedRootTrials.fire (true,false) t := rfl

/-- Any faithful alphabet for the full local phase has at least 43 states.
This is minimal for this specified clock reader, not among all possible vacua. -/
theorem minimum_alphabet {R : Type*} [Fintype R] (encode : Phase → R) (read : R → Phase)
    (h : ∀ t, read (encode t) = t) : 43 ≤ Fintype.card R := by
  have hi : Function.Injective encode := by
    intro a b hab
    simpa only [h] using congrArg read hab
  simpa using Fintype.card_le_of_injective encode hi

/-- Offset profiles are a chart on the candidate ether, not an external schedule. -/
def profile {X : Type*} (offset : Field X) (t : Phase) : Field X := fun x => t+offset x

theorem profile_advance {X : Type*} (offset : Field X) (t : Phase) :
    advance X (profile offset t) = profile offset (finRotate 43 t) := by
  funext x
  simp [advance,profile,finRotate_apply,add_assoc,add_comm,add_left_comm]

theorem error_persists {X : Type*} (a b : Field X) (x : X) :
    advance X a x - advance X b x = a x-b x := by
  simp [advance,finRotate_apply]

end PMKAutomaton.EtherClock
