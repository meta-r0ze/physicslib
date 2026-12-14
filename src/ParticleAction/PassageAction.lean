import ParticleAction.NodeCarrier
import E8Action.Operators

/-! Comparison work of a scheduled passage, observed passively. No assumption
that a service is a primitive or that every state change has a uniform price. -/
noncomputable section
namespace ParticleAction.PassageAction
open Matrix E8Action CommonResponse NodeCarrier DensityGrain

/-- A local comparison flag is observable on the pre-passage ray, even
though equal endpoint rays alone cannot distinguish a scalar phase. -/
theorem flag_from_ray (U : Register) (v : Fin 3 → ℂ) :
    stateFlag U v = (conjugateStep (1-U) (density v)).trace.re / 4 := by
  rw [← density_update, density_trace, Matrix.sub_mulVec, Matrix.one_mulVec]
  rfl

/-- Exact action for one prepared column over any finite horizon. Gates
come from the local program. The observed column never controls a gate. -/
theorem scheduled (p : Program) (j : Fin 3) (T : ℕ) (price : ℕ → ℝ) :
    bookedCapacity (Finset.range T) price (fun t =>
      stateFlag (gate p (t : ZMod 43)) (((tick p)^[t] (0,1)).2.col j)) =
    ∑ t ∈ Finset.range T, price t *
      ((conjugateStep (1-gate p (t : ZMod 43))
        (columnRays (passageRecord (word p t)) j)).trace.re / 4) := by
  rw [booked_capacity_eq]
  apply Finset.sum_congr rfl
  intro t _
  rw [NodeCarrier.run, flag_from_ray]
  rfl

theorem basis_flag (U : Register) (hu : U ∈ unitary _) (j : Fin 3) :
    stateFlag U (Pi.single j 1) = (1 - (U j j).re)/2 := by
  have h : nsq (Pi.single j (1 : ℂ)) = 1 := by
    simp [nsq, dotProduct, Pi.single_apply]
  rw [(NodeLaws.response U hu _ h).1, Matrix.mulVec_single_one]
  simp [dotProduct, Pi.single_apply]

/-- Escape into all other classes. The diagonal imaginary component is
precisely the deficit from the sharp real-diagonal envelope. -/
theorem escape (U : Register) (hu : U ∈ unitary _) (j : Fin 3) :
    let f := stateFlag U (Pi.single j 1)
    (∑ i ∈ Finset.univ.erase j, NodeRecord.branchWeight U i j) +
      (U j j).im^2 = 4*f*(1-f) := by
  have h := NodeLaws.born_columns U hu.1 j
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at h
  have e : NodeRecord.branchWeight U j j = (U j j).re^2 + (U j j).im^2 := by
    simp [NodeRecord.branchWeight, Complex.normSq_apply, pow_two]
  rw [e] at h
  dsimp only
  rw [basis_flag U hu]
  linarith

/-- Algebraic clock reading of the service calendar. This is constant
across programs and supplies no spatial metric variation. -/
theorem calendar :
    WeakField.g00 E8Substrate.E8Values.Delta NodeLaws.bookedLoad = -(11/43 : ℝ)^2 ∧
    WeakField.Phi E8Substrate.E8Values.Delta NodeLaws.bookedLoad = -864/1849 := by
  change -(NodeLaws.availableFraction)^2 = _ ∧
    (NodeLaws.availableFraction^2 - 1)/2 = _
  rw [NodeLaws.ledger.2.2]
  norm_num

/-- Exhaust the bilinear possibilities under the existing dimension
hypothesis. Membership does not select a coefficient or a vertex. -/
theorem bilinear (a c d : ℕ) :
    Operators.twiceDim a 2 c d ≤ 8 ↔
    (a,c,d) = (0,0,0) ∨ (a,c,d) = (0,1,0) ∨
    (a,c,d) = (0,0,1) ∨ (a,c,d) = (1,0,0) := by
  constructor
  · intro h
    have e := (Operators.allowed_monomials a 2 c d (by decide) h).2.1 rfl
    simp only [Prod.mk.injEq]
    omega
  · simp only [Prod.mk.injEq, Operators.twiceDim]
    omega

end ParticleAction.PassageAction
