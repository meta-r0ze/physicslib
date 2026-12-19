import HadronAction.HadronForm

namespace HadronAction.HadronForm
open HadronSubstrate Composite

/-- Count light d and its conjugate alike. A moving strange slot has the
same weak sign but a different generation. -/
def lightDown (x : Composite) : ℕ :=
  x.countP fun o => match o with
    | .inl (_, g, .inl (_, s)) => decide (g = light) && decide (s = 1)
    | _ => false

theorem lightDown_catalogue :
    lightDown pion0 = 0 ∧ lightDown pionPlus = 1 ∧
    lightDown kaon0 = 1 ∧ lightDown kaonPlus = 0 ∧
    lightDown proton = 1 ∧ lightDown neutron = 2 ∧ lightDown lambda0 = 1 := by
  decide +kernel

end HadronAction.HadronForm
