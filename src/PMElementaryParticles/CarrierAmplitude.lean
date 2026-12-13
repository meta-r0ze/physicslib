import PMElementaryParticles.CarrierSpecies
import E8Constants.Values
import E8Action.WeakVertex
import E8Action.AmplitudeTrace
import E8Constants.MatterRunning
import Mathlib.Tactic

/-! **Experimental/candidate module.**

# Carrier amplitudes from E8 couplings

A base-species amplitude slot with electromagnetic, weak and strong E8 couplings.
The assignment is a model input: electron/neutrino use the E8 electroweak
couplings; up/down additionally use the strong coupling. A charged-current event can also change the
label state; that factor (the entry of `PMFlavor.EventTransfer.J`) is applied after this folder, in
PMFlavor and later libraries.
-/

noncomputable section
namespace PMElementaryParticles.CarrierCouplings

open PMElementaryParticles.CarrierBridge

/-- Base-species amplitude slot. -/
structure CarrierAmplitude where
  em : ℝ
  weak : ℝ
  strong : ℝ

/-- Strong charge `g_s = sqrt(Values.strong)` (not `E8Constants.Partition.strongCoupling`, the
coupling formula). -/
def strongCharge : ℝ := Real.sqrt E8Constants.Values.strong

/-- E8 amplitude assignment for each base species. -/
def amplitude (species : CarrierSpecies) : CarrierAmplitude :=
  ⟨(species.charge : ℝ) * Real.sqrt E8Constants.Values.alpha, (E8Constants.Values.fermi 1),
    match species with | .up | .down => strongCharge | _ => 0⟩

theorem neutrino_em_zero : (amplitude .neutrino).em = 0 := by
  norm_num [amplitude, CarrierSpecies.charge, CarrierSpecies.baseProtocol,
    ProtocolInventory.BaseProtocol.charge, ProtocolInventory.BaseProtocol.leptonAxis,
    ProtocolInventory.BaseProtocol.positiveSign, E8Constants.Hypercharge.electric,
    E8Constants.CarrierRepresentation.blAxis, E8Constants.CarrierRepresentation.t3Sign]

/-- A two-species transition amplitude ledger. -/
structure CarrierTransition where
  source : CarrierSpecies
  target : CarrierSpecies

def CarrierTransition.em (t : CarrierTransition) : ℝ :=
  (amplitude t.source).em * (amplitude t.target).em

def CarrierTransition.weak (t : CarrierTransition) : ℝ :=
  (amplitude t.source).weak * (amplitude t.target).weak

def CarrierTransition.strong (t : CarrierTransition) : ℝ :=
  (amplitude t.source).strong * (amplitude t.target).strong

/-- Transition weight from the three E8 coupling channels. -/
def CarrierTransition.weight (t : CarrierTransition) : ℝ :=
  t.em ^ 2 + t.weak ^ 2 + t.strong ^ 2

/-- The weak carrier coupling equals the W-exchange Fermi coupling. -/
theorem weakCoupling_eq_fermi (g v : ℝ) (hg : g ≠ 0) (hv : v ≠ 0)
    (hvev : v = E8Constants.Values.vev 1) :
    (E8Constants.Values.fermi 1) = Real.sqrt 2 * (g ^ 2 / (8 * E8Constants.MatterRunning.mWsq g v)) := by
  rw [E8Constants.MatterRunning.fermi_from_reference g v hg hv]
  unfold E8Constants.Values.fermi
  rw [hvev]
  rfl

/-- Coherent transition amplitude ledger: sum of the three E8 coupling channels. -/
def CarrierTransition.amplitude (t : CarrierTransition) : ℝ :=
  t.em + t.weak + t.strong

theorem CarrierTransition.amplitude_eq (t : CarrierTransition) :
    t.amplitude = t.em + t.weak + t.strong := rfl

/-- Actual external-spinor contact matrix element from `E8Action`. -/
noncomputable def carrierMatrixElement (G : ℝ) {ιk ιp ιe ιb : Type*}
    [Fintype ιk] [Fintype ιp] [Fintype ιe] [Fintype ιb]
    (uk : ιk → Fin 4 → ℂ) (up : ιp → Fin 4 → ℂ)
    (ue : ιe → Fin 4 → ℂ) (vb : ιb → Fin 4 → ℂ)
    (x : (ιk × ιp) × (ιe × ιb)) : ℂ :=
  E8Action.AmplitudeTrace.amp G uk up ue vb x

theorem carrierMatrixElement_eq_amp (G : ℝ) {ιk ιp ιe ιb : Type*}
    [Fintype ιk] [Fintype ιp] [Fintype ιe] [Fintype ιb]
    (uk : ιk → Fin 4 → ℂ) (up : ιp → Fin 4 → ℂ)
    (ue : ιe → Fin 4 → ℂ) (vb : ιb → Fin 4 → ℂ)
    (x : (ιk × ιp) × (ιe × ιb)) :
    carrierMatrixElement G uk up ue vb x =
      E8Action.AmplitudeTrace.amp G uk up ue vb x := rfl

/-- Species-specific external spinors for one contact transition. -/
structure CarrierExternalStates where
  source : CarrierSpecies
  target : CarrierSpecies
  sourceSpinor : Fin 4 → ℂ
  targetSpinor : Fin 4 → ℂ
  electronSpinor : Fin 4 → ℂ
  neutrinoSpinor : Fin 4 → ℂ

/-- Contact matrix element from the species-specific external spinors. -/
noncomputable def CarrierExternalStates.matrixElement (G : ℝ)
    (s : CarrierExternalStates) : ℂ :=
  carrierMatrixElement G
    (fun _ : Fin 1 => s.sourceSpinor)
    (fun _ : Fin 1 => s.targetSpinor)
    (fun _ : Fin 1 => s.electronSpinor)
    (fun _ : Fin 1 => s.neutrinoSpinor)
    (((0 : Fin 1), (0 : Fin 1)), ((0 : Fin 1), (0 : Fin 1)))

/-- An on-shell carrier spinor: definite mass and energy. -/
structure CarrierSpinorState where
  species : CarrierSpecies
  energy : ℝ
  mass : ℝ
  spinor : Fin 4 → ℂ
  onShell : energy ^ 2 = mass ^ 2

/-- Four on-shell external spinors for a contact transition. -/
structure OnShellExternalStates where
  source : CarrierSpinorState
  target : CarrierSpinorState
  electron : CarrierSpinorState
  neutrino : CarrierSpinorState

/-- Contact matrix element from on-shell external spinors. -/
noncomputable def OnShellExternalStates.matrixElement (G : ℝ)
    (s : OnShellExternalStates) : ℂ :=
  carrierMatrixElement G
    (fun _ : Fin 1 => s.source.spinor)
    (fun _ : Fin 1 => s.target.spinor)
    (fun _ : Fin 1 => s.electron.spinor)
    (fun _ : Fin 1 => s.neutrino.spinor)
    (((0 : Fin 1), (0 : Fin 1)), ((0 : Fin 1), (0 : Fin 1)))

end PMElementaryParticles.CarrierCouplings
