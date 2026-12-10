import PMHadrons.ClosedHold
import PMHadrons.SingletReference
import PMHadrons.NucleonInterface
import PMSubstrate.PillarValues

/-!
# The nucleon ledger by the three nested systems

A nucleon is a `PersistenceMechanics.Execution.CompositeExecution` (`NucleonInterface.nucleon`): parts, an
interface under Paper III's three nested rules, and the whole's own record. This module writes the
nucleon ledger as one term per system row and proves the sum is `CompositeMasses.proton` and `neutron`.

| System | Term | Source |
| --- | --- | --- |
| 1. Capacity Partitioning | `hold = Δ²` | `hold_eq_held` (`ClosedHold.closed_hold_card`: FC's tier-2 held area cone); 3 part lines + 11 binding lines (`MesonLines.nucleon_binding_lines`) |
| 1. Capacity Partitioning | `binding`: Toll legs and Margin, the binding's overhead | named; the muon's are the same pillars (FC `RowRecord.muonBinding_eq`) |
| 2. Reversible Encoding | `reference = −1/D`, `covering = −πD` | `reference_eq_share` (`SingletReference`), `covering_eq_pair` (FC `LightPair.pairCovering`) |
| 3. Impedance Matching | `boundary`: proton `−α(D + 1/D)`, neutron `σ/2` | named (coefficient open, PMHadrons TODO §1) |

`ledger_proton`, `ledger_neutron`: the four parts sum to the certified ledgers.
`neutron_minus_proton_systems`: n − p lives only in the boundary and binding rows; the hold, the
reference and the covering cancel.

The whole's own record (`CompositeExecution.whole`) carries no mass term: it carries persistence
(the proton's `HandoffUpdate.closed`; a whole that fails Margin decays).
-/

noncomputable section
namespace PMHadrons.NucleonLedger
open PMSubstrate.E8Values

/-- System 1, Capacity Partitioning: the closed hold, `Δ²` events. -/
def hold : ℝ := (NucleonBase.causalCone : ℝ)

/-- System 2, Reversible Encoding: the singlet reference share. -/
def reference : ℝ := HadronRest.inverseD

/-- System 2, Reversible Encoding: the `ud` pair's covering, read relative to the pair. -/
def covering : ℝ := -(Real.pi * (D : ℝ))

/-- System 3, Impedance Matching: the boundary terms (named; the coefficient is open). -/
def boundary : Nucleon → ℝ
  | .proton => -(PMConstants.Values.alpha * ((D : ℝ) + 1 / (D : ℝ)))
  | .neutron => (sigma : ℝ) / 2

/-- System 1, Capacity Partitioning: the binding's overhead, Toll legs and Margin (named), as the
muon's binding overhead is its row's Toll and Margin (FC `RowRecord.muonBinding_eq`). -/
def binding : Nucleon → ℝ
  | .proton => (sigma : ℝ) * PMSubstrate.tollTerm PMSubstrate.baseline -
      PMSubstrate.marginTerm PMSubstrate.baseline / (chi : ℝ)
  | .neutron => ((sigma : ℝ) - (chi : ℝ)) * PMSubstrate.tollTerm PMSubstrate.baseline -
      PMSubstrate.marginTerm PMSubstrate.baseline

/-- The binding row's overhead per tick. Like the muon's overhead
(`PMFermionConstants.RowRecord.muonBinding_eq`), it consists of Toll and Margin terms.
It is positive and below `1/100` per tick (`nucleonBinding_pos`, `nucleonBinding_lt`).
It is far below one line per tick. These terms do not supply the binding's eleven
lines (`MesonLines.nucleon_binding_lines`); those lines carry the cone's phase. -/
def nucleonBinding (n : Nucleon) : ℝ := binding n / (Delta : ℝ)

/-- The proton and neutron overheads per tick, expanded from their binding rows. -/
theorem nucleonBinding_eq (n : Nucleon) :
    nucleonBinding n = (match n with
      | .proton => (sigma : ℝ) * PMSubstrate.tollTerm PMSubstrate.baseline -
          PMSubstrate.marginTerm PMSubstrate.baseline / (chi : ℝ)
      | .neutron => ((sigma : ℝ) - (chi : ℝ)) * PMSubstrate.tollTerm PMSubstrate.baseline -
          PMSubstrate.marginTerm PMSubstrate.baseline) / (Delta : ℝ) := by
  cases n <;> rfl

/-- Both binding overheads are strictly positive at the exact substrate pillar values. -/
theorem nucleonBinding_pos (n : Nucleon) : 0 < nucleonBinding n := by
  cases n <;> norm_num [nucleonBinding, binding, PMSubstrate.tollTerm_val,
    PMSubstrate.marginTerm_val, sigma_eq, chi_eq, Delta_eq]

/-- The overhead is below one hundredth per tick for either nucleon. -/
theorem nucleonBinding_lt (n : Nucleon) : nucleonBinding n < 1 / 100 := by
  cases n <;> norm_num [nucleonBinding, binding, PMSubstrate.tollTerm_val,
    PMSubstrate.marginTerm_val, sigma_eq, chi_eq, Delta_eq]

/-- The nucleon ledger: one term per system row. -/
def ledger (n : Nucleon) : ℝ := hold + reference + covering + boundary n + binding n

/-- The hold is the tier-2 held region of one cycle. -/
theorem hold_eq_held (shape : PMSubstrate.PersistenceCounts.CausalCones.Shape) :
    hold = ((PMFermionConstants.Localization.held shape 2).card : ℝ) := by
  rw [hold, ClosedHold.closed_hold_card]

/-- The hold is `Δ²`. -/
theorem hold_eq_sq : hold = (Delta : ℝ) ^ 2 := by
  rw [hold, NucleonBase.causalCone_eq_sq, Nat.cast_pow]

/-- The reference is the singlet's share of one colour reference cell. -/
theorem reference_eq_share (r : PMConstants.General.ReferenceCapacity.Grid) (f : Fin D → ℝ)
    (hsym : ∀ σ : Equiv.Perm (Fin D), ∀ i, f (σ i) = f i)
    (htot : ∑ i, f i = (PMFermionConstants.Localization.unitEventCost).value
      ((Finset.univ : Finset (Fin D)).biUnion fun _ => {r}))
    (i : Fin D) : reference = -f i :=
  ((SingletReference.singlet_reference_share r f hsym htot i).2).symm

/-- The covering is the light pair's covering `2πχ`, saved. -/
theorem covering_eq_pair : covering = -PMFermionConstants.LightPair.pairCovering := by
  rw [covering, NucleonBase.base_residual_pair_covering]

theorem ledger_proton : ledger .proton = CompositeMasses.proton := by
  simp only [ledger, hold_eq_sq, reference, covering, boundary, binding, HadronRest.inverseD,
    CompositeMasses.proton, CompositeMasses.base]
  ring

theorem ledger_neutron : ledger .neutron = CompositeMasses.neutron := by
  simp only [ledger, hold_eq_sq, reference, covering, boundary, binding, HadronRest.inverseD,
    CompositeMasses.neutron, CompositeMasses.base]
  ring

/-- **n − p lives in the boundary row and the binding row only.** -/
theorem neutron_minus_proton_systems :
    ledger .neutron - ledger .proton =
      (boundary .neutron - boundary .proton) + (binding .neutron - binding .proton) := by
  simp only [ledger]; ring

end PMHadrons.NucleonLedger
