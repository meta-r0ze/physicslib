import PersistenceMechanics.PillarNecessity
import PersistenceMechanics.ReversibleEncoding

/-! ## Limits of a direct record representation

A local reversible bit flip has distinguishable readings at alternate
ticks. The regulated scalar of a moving model cannot be that bit. The
application must construct an appropriate observable of the orbit. -/
namespace PersistenceMechanics.PillarNecessity

variable {E P : Type*} [NormedAddCommGroup E]

theorem two_step_return (m : Model E P) (t : ℕ)
    (h : (m.trace (t+2)).record = (m.trace t).record) :
    (m.trace (t+1)).record = (m.trace t).record := by
  have he : (2 - m.mapGain) * ((m.trace (t+1)).record - (m.trace t).record) = 0 := by
    linear_combination m.record_step t - m.record_step (t+1) + h
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by linarith [m.mapGain_le_one]))

theorem flip_not_record (m : Model E P) (r : Bool → ℝ) (hr : Function.Injective r)
    (h : ∀ t, (m.trace t).record = r (Bool.not^[t] false)) : False := by
  have he := two_step_return m 0 (by rw [h,h]; rfl)
  rw [h,h] at he
  exact Bool.noConfusion (show true = false from hr he)

end PersistenceMechanics.PillarNecessity

namespace PersistenceMechanics.ReversibleEncoding

/-- Two alternatives at one observation need two metadata states when
both must be recoverable. A strict incremental price is a separate
hypothesis. The conclusion compares to a one-state implementation at
the same base workload. -/
theorem retained_pair_cost {M Q : Type*} [Fintype M] [DecidableEq Q]
    (q : Bool → Q) (m : Bool → M) (h : q true = q false)
    (hi : Function.Injective (encode q m)) (p : ℕ → ℝ) (hp : StrictMono p) :
    2 ≤ Fintype.card M ∧ p 1 < p (Fintype.card M) := by
  have hk : 2 ≤ Fintype.card M := by
    simpa using levels_needed q m (q false) (by intro i; cases i <;> simp [h]) hi
  exact ⟨hk, hp (by omega)⟩

end PersistenceMechanics.ReversibleEncoding
