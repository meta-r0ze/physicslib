import ParticleSubstrate.NodeAction

open PersistenceMechanics PersistenceMechanics.OperationalBilling

namespace NodeActionCheck

-- Nonempty positive-price witness: the generic physical-inventory hypotheses are consistent.
-- This is a one-operation toy, not an admitted physical node execution.
def toy : Cycle Unit Unit 1 where
  slot := fun _ => 0
  owner := fun _ => ()
  price := fun _ => 1
  price_nonneg := fun _ => by norm_num

example : OperationalClock.demand 1 (Fintype.card Unit) (1 / (1 : ℝ)) = 1 := by
  have h := toy.realized_action_eq_phase (Actual := Unit) (c := (1 : ℝ)) (phase := (1 : ℝ))
    (C := (0 : ℝ)) (by norm_num) (Equiv.refl Unit)
    (fun _ => (0 : Fin 1)) (fun _ => (1 : ℝ))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => (0 : ℝ))
    (by intro n t; fin_cases t; norm_num)
    (by intro n; rfl) (by intro n; norm_num)
  simpa using h

open E8Substrate.E8Values ParticleSubstrate.NodeAction

def refresh : Fin Delta → Bool := fun _ => false
def returningWord : Fin Delta → List (TickRegistration.Step Unit Bool) :=
  fun _ => [((), false)]

theorem extras_zero : Fintype.card (RegisteredOp refresh returningWord) = 0 := by
  apply returning_count_zero
  intro t s hs
  simp [returningWord] at hs
  subst s
  rfl

-- No extra registration does not make the already-paid baseline inventory vanish.
example : Fintype.card (NodeOp Unit refresh returningWord) = 1 := by
  change Fintype.card (Unit ⊕ RegisteredOp refresh returningWord) = 1
  rw [Fintype.card_sum, extras_zero]
  norm_num

end NodeActionCheck

open Lean Elab Command in
run_cmd do
  for m in (← getEnv).header.modules do
    if ([`ParticleAction, `ParticleConstants, `ParticleTransitions, `PMFlavor,
        `PMHadronConstants, `PMHadrons, `PMHadronsDecay, `PMAtoms, `PMCosmology].any
        (fun p => p.isPrefixOf m.module)) then
      throwError "NodeAction imported a forbidden later library: {m.module}"

#print axioms PersistenceMechanics.OperationalBilling.Cycle.priced_phase
#print axioms PersistenceMechanics.OperationalBilling.Cycle.realized_action_eq_phase
#print axioms PersistenceMechanics.OperationalBilling.Cycle.parent_action_eq_phase
#print axioms PersistenceMechanics.OperationalBilling.Cycle.retiming_total
#print axioms ParticleSubstrate.NodeAction.action_eq_work
#print axioms ParticleSubstrate.NodeAction.service_partition
#print axioms ParticleSubstrate.NodeAction.unit_service_not_saturated
#print axioms ParticleSubstrate.NodeAction.branch_phase_invariant
