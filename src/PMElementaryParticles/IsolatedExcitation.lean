import PMKAutomaton.Interface
import PMKAutomaton.Values
import PMKAutomaton.TypedModes
import PMKAutomaton.Machine.RegisterPrograms
import PMElementaryParticles.ProtocolInventory

/-! Occupied independent banks on canonical TypedModes basis labels and
conditional reference supply. The former internal-axis vacuum modes are deleted.
Bank occupation is a basis-label construction, not a selected physical vacuum. -/

noncomputable section
namespace PMElementaryParticles.IsolatedExcitation

open PMConstants.PacketGaugeActions
open PMElementaryParticles.ProtocolInventory
open PMAction Matrix

/-! ## Vacuum and occupied input -/

abbrev PacketLabel := Channels

abbrev VacuumLabel (c : Fin 3) := PMKAutomaton.TypedModes.Mode c

abbrev OccupiedConfig (c : Fin 3) := PMAction.IndependentRegisters.Configuration (PMKAutomaton.TypedModes.Mode c) Channels

/-- The stationary two-stream background supplying the reference at every
site.  Its value is the supplied reference `r`; the family is not a
selection of a physical vacuum value. -/
theorem background_stationary {X : Type*} [DecidableEq X] (o : X)
    (e : Equiv.Perm X) (r : Fin 2 → ℂ) :
    PMAction.NativeReferenceBackground.advance o e (fun _ => (r, r)) = fun _ => (r, r) := by
  funext x
  by_cases h : x = o <;> simp [PMAction.NativeReferenceBackground.advance, h]

/-- The occupied input for a mass: one E8 reference label in the carrier
bank and one 16-slot packet label in the payload bank.  `IndependentRegisters`
proves this is exactly one occupied register in each bank. -/
def occupiedInput (c : Fin 3) (vacuum : VacuumLabel c) (packet : PacketLabel) :
    OccupiedConfig c :=
  PMAction.IndependentRegisters.encode (vacuum, packet)

theorem occupiedInput_valid (c : Fin 3) (vacuum : VacuumLabel c) (packet : PacketLabel) :
    PMAction.IndependentRegisters.Valid (occupiedInput c vacuum packet) :=
  (PMAction.IndependentRegisters.valid_iff _).mpr ⟨(vacuum, packet), rfl⟩

theorem occupiedInput_occupied (c : Fin 3) (vacuum : VacuumLabel c) (packet : PacketLabel) :
    PMAction.IndependentRegisters.occupied (occupiedInput c vacuum packet) = 2 :=
  PMAction.IndependentRegisters.occupied_encode _

theorem occupiedInput_carrier (c : Fin 3) (vacuum : VacuumLabel c) (packet : PacketLabel) :
    occupiedInput c vacuum packet (.inl vacuum) = true := by
  simp [occupiedInput, PMAction.IndependentRegisters.encode]

theorem occupiedInput_packet (c : Fin 3) (vacuum : VacuumLabel c) (packet : PacketLabel) :
    occupiedInput c vacuum packet (.inr packet) = true := by
  simp [occupiedInput, PMAction.IndependentRegisters.encode]

theorem occupiedInput_packet_unique (c : Fin 3) (vacuum : VacuumLabel c) {packet other : PacketLabel}
    (h : other ≠ packet) : occupiedInput c vacuum packet (.inr other) = false := by
  simp [occupiedInput, PMAction.IndependentRegisters.encode, h]

theorem occupiedInput_carrier_unique (c : Fin 3) {vacuum other : VacuumLabel c} (packet : PacketLabel)
    (h : other ≠ vacuum) : occupiedInput c vacuum packet (.inl other) = false := by
  simp [occupiedInput, PMAction.IndependentRegisters.encode, h]

/-- Admission uses the existing valid-configuration criterion: one occupied
register in each independent bank. -/
def Admitted {c : Fin 3} (q : OccupiedConfig c) : Prop :=
  PMAction.IndependentRegisters.Valid q

theorem occupiedInput_admitted (c : Fin 3) (vacuum : VacuumLabel c) (packet : PacketLabel) :
    Admitted (occupiedInput c vacuum packet) :=
  occupiedInput_valid c vacuum packet

/-- Reference supply: if the incoming record cells carry the packet label and
the retained orbit is open, every receiver visit reads that label.  This is
`RecordSupply.clean_supply`, exported through the KAutomaton interface. -/
theorem occupiedInput_supply {X : Type*} [DecidableEq X] (o : X)
    (e : Equiv.Perm X) (s : X → Channels × Channels) (packet : PacketLabel) (T : ℕ)
    (hclean : ∀ m, 1 ≤ m → m ≤ T → (s ((e ^ m) o)).2 = packet)
    (hopen : ∀ m, 1 ≤ m → m < T → (e ^ m) o ≠ o)
    (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) :
    (PMAction.RecordSupply.run o e t s o).1 = packet :=
  PMAction.RecordSupply.clean_supply o e s packet T hclean hopen t ht1 htT

/-- Any acceptance rule on the retained route factors through the supplied
upstream records.  This is the existing `acceptance_iff_supply`, used here
to certify that the isolated packet is the accepted input of the trace. -/
theorem occupiedInput_acceptance {V : Type*} (s : PMKAutomaton.OpenHandoff.State V)
    (accepts : V → Prop) (N : ℕ) :
    (∀ j : Fin N, accepts (PMKAutomaton.OpenHandoff.run s (j.val + 1) 0).1) ↔
      (∀ j : Fin N, accepts (s (j.val + 1 : ℤ)).2) :=
  PMKAutomaton.OpenHandoff.acceptance_iff_supply s accepts N


end PMElementaryParticles.IsolatedExcitation
