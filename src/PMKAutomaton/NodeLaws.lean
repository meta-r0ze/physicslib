import PMAction.MainTheorem
import PMAction.Execution.VacuumCell
import PMAction.WeakField
import PMAction.ResponseLaw
import PersistenceMechanics.Execution.StationaryParts
import PMKAutomaton.NodeRecord
import PMKAutomaton.NodeBoundary
import PMKAutomaton.MaximinRefresh

/-! H-independent node laws. The reference capacity account is stationary, not a positive
mode. Three-class amplitudes and Sites-wall amplitudes are distinct spaces: a physical lift
between them is not assumed. Residual clock below is a slot-availability ratio, not a newly
derived propagation speed or primitive frequency. -/
noncomputable section
namespace PMKAutomaton.NodeLaws
open Matrix PMAction PMSubstrate PersistenceMechanics.Execution

abbrev reference := Execution.VacuumCell.model 1 0
abbrev referenceService := Execution.VacuumCell.model

theorem reference_persists : PersistenceMechanics.StationaryNecessity.Persists reference :=
  Execution.VacuumCell.reference_persists

theorem reference_service_iff (n : ℕ) (w : ℝ) :
    PersistenceMechanics.StationaryNecessity.Persists (referenceService n w) ↔
      w ≤ (n : ℝ)*Real.pi := Execution.VacuumCell.persists_iff n w

/-- Attach the reference without choosing the host generator or changing its interface. -/
def withReference {E P Q G : Type*} [NormedAddCommGroup E] {n : ℕ}
    (host : CompositeExecution E P Q n G) :
    CompositeExecution.WithStationaryParts E P Q n 1 G :=
  ⟨host, fun _ => reference⟩

theorem withReference_persists {E P Q G : Type*} [NormedAddCommGroup E]
    [PersistenceMechanics.PillarNecessity.ProtocolReading P]
    [PersistenceMechanics.PillarNecessity.ProtocolReading Q] {n : ℕ}
    (host : CompositeExecution E P Q n G) (hp : host.Persists) :
    (withReference host).Persists := ⟨hp, fun _ => reference_persists⟩

/-- Every admitted three-class unitary has the same comparison response identity. -/
theorem response (U : Matrix (Fin 3) (Fin 3) ℂ) (hu : U ∈ unitary _)
    (v : Fin 3 → ℂ) (hv : CommonResponse.nsq v = 1) :
    CommonResponse.stateFlag U v = (1 - (star v ⬝ᵥ (U *ᵥ v)).re)/2 ∧
    CommonResponse.stateFlag U v = CommonResponse.nsq (v - U *ᵥ v)/4 :=
  ⟨CommonResponse.state_flag_formula U hu v hv, rfl⟩

/-- Reference-fixing is a distinct admission, with zero displacement response. -/
theorem reference_response (U : Matrix (Fin 3) (Fin 3) ℂ) (r : Fin 3 → ℂ)
    (hr : U *ᵥ r = r) : CommonResponse.stateFlag U r = 0 := by
  simp [CommonResponse.stateFlag, hr, CommonResponse.nsq]

/-- The controlled kinetic response specializes without choosing any node H. -/
theorem hermitian_response (H : Matrix (Fin 3) (Fin 3) ℂ) (h : H.IsHermitian)
    (v : Fin 3 → ℂ) (hv : CommonResponse.nsq v = 1) (t : ℝ)
    (ht : |t| ≤ HermitianTransport.radius h) :
    |CommonResponse.nsq (v - HermitianTransport.transport h t *ᵥ v) -
      t^2 * CommonResponse.nsq (H *ᵥ v)| ≤ HermitianTransport.coefficient h v * t^4 :=
  (Main.hermitian_action_response h v hv t ht).2.2.2.2

theorem born_rows (U : Matrix (Fin 3) (Fin 3) ℂ) (hu : U * Uᴴ = 1) (g : Fin 3) :
    ∑ j, NodeRecord.branchWeight U g j = 1 := NodeRecord.branch_weights_sum U hu g

theorem born_columns (U : Matrix (Fin 3) (Fin 3) ℂ) (hu : Uᴴ * U = 1) (g : Fin 3) :
    ∑ j, NodeRecord.branchWeight U j g = 1 := by
  have h := NodeRecord.branch_weights_sum Uᴴ (by simpa using hu) g
  simpa [NodeRecord.branchWeight, Matrix.conjTranspose_apply, Complex.normSq_conj] using h

/-- A fixed reference which is a class basis vector has a probability-one Born column.
No basis alignment of the physical Sites reference is assumed. -/
theorem born_reference_column (U : Matrix (Fin 3) (Fin 3) ℂ) (k : Fin 3)
    (hr : U *ᵥ Pi.single k 1 = Pi.single k 1) (j : Fin 3) :
    NodeRecord.branchWeight U j k = if j = k then 1 else 0 := by
  have hcol : U.col k = Pi.single k 1 := by
    simpa only [Matrix.mulVec_single_one] using hr
  unfold NodeRecord.branchWeight
  change Complex.normSq (U.col k j) = _
  rw [congrFun hcol j]
  by_cases h : j = k <;> simp [Pi.single_apply, h, eq_comm]

/-- A zero-leg transfer is a path fact, not zero total response. -/
theorem zero_leg_class : NodeBoundary.legs 0 = 0 := NodeBoundary.legs_values.1

abbrev bookedLoad : ℝ := (MaximinRefresh.active.card : ℝ)
abbrev availableSlots : ℝ := WeakField.available E8Values.Delta bookedLoad
abbrev residualClock : ℝ := WeakField.clockSpeed E8Values.Delta bookedLoad

theorem ledger : bookedLoad = 32 ∧ availableSlots = 11 ∧ residualClock = 11/43 := by
  norm_num [bookedLoad, availableSlots, residualClock, WeakField.available,
    WeakField.clockSpeed, MaximinRefresh.refresh_cards, E8Values.Delta_eq]

/-- Absolute times of actual service opportunities; Nat's order supplies the lifted
causal preorder. The wrap goes to the next cycle, not backwards in time. -/
def serviceTime (cycle : ℕ) (op : Fin 32) : ℕ := E8Values.Delta*cycle + (MaximinRefresh.slot op).val

theorem service_next_cycle (cycle : ℕ) (op : Fin 32) :
    serviceTime cycle op < serviceTime (cycle+1) op := by unfold serviceTime; rw [E8Values.Delta_eq]; omega

/-- Actual consecutive active opportunities are one or two root ticks apart. -/
theorem service_gaps : ∀ i : Fin 31,
    (MaximinRefresh.slot i.succ).val - (MaximinRefresh.slot i.castSucc).val = 1 ∨
    (MaximinRefresh.slot i.succ).val - (MaximinRefresh.slot i.castSucc).val = 2 := by
  decide +kernel

/-- The actual forward service adjacency is causal in absolute root time. -/
theorem service_successor (cycle : ℕ) (i : Fin 31) :
    serviceTime cycle i.castSucc < serviceTime cycle i.succ := by
  have h := service_gaps i
  unfold serviceTime
  omega

/-- Symmetric temporal ring adjacency, not the spatial three-direction split stencil. -/
def ringAxes : Fin 3 → Equiv.Perm (Fin 43) := fun _ => finRotate 43

theorem ring_lap_const (c : ℝ) (x : Fin 43) :
    ResponseLaw.lap ringAxes (fun _ => c) x = 0 := ResponseLaw.lap_const _ _ _

theorem ring_source_neutral (f : Fin 43 → ℝ) :
    ∑ x, ResponseLaw.lap ringAxes f x = 0 := ResponseLaw.lap_sum_zero _ _
end PMKAutomaton.NodeLaws
