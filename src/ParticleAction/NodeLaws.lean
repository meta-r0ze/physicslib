import E8Action.MainTheorem
import E8Action.Execution.VacuumCell
import E8Action.WeakField
import E8Action.PersistenceSelections
import PersistenceMechanics.Execution.StationaryParts
import ParticleAction.NodeRecord
import ParticleAction.NodeBoundary
import ParticleAction.MaximinRefresh

/-! H-independent node laws. The reference capacity account is stationary, not a positive
mode. Three-class amplitudes and Sites-wall amplitudes are distinct spaces: a physical lift
between them is not assumed. Available fraction below is a slot-availability ratio, not a newly
derived propagation speed or primitive frequency. -/
noncomputable section
namespace ParticleAction.NodeLaws
open Matrix E8Action E8Substrate PersistenceMechanics.Execution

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
  by_cases h : j = k <;> simp [h]

/-- A three-class unitary with a specified stationary basis reference. This predicate does
not assert that Economy has selected the physical reference or a particular generator. -/
def OneClassNode (U : Matrix (Fin 3) (Fin 3) ℂ) (r : Fin 3) : Prop :=
  U ∈ unitary _ ∧ U *ᵥ Pi.single r 1 = Pi.single r 1

/-- The complement is enumerated in increasing class order. -/
def referenceBlock (U : Matrix (Fin 3) (Fin 3) ℂ) (r : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  U.submatrix r.succAbove r.succAbove

/-- Exact 1 ⊕ U(2) law, after moving the specified reference to the first coordinate.
No exchange-model or physical reference-selection premise is needed for this implication. -/
theorem one_class_node (U : Matrix (Fin 3) (Fin 3) ℂ) (r : Fin 3)
    (h : OneClassNode U r) :
    (∀ j, U j r = if j = r then 1 else 0) ∧
    (∀ j, U r j = if j = r then 1 else 0) ∧
    referenceBlock U r ∈ unitary _ := by
  have hunit : Uᴴ * U = 1 := h.1.1
  have hc : ∀ j, U j r = if j = r then 1 else 0 := by
    intro j
    have he := h.2
    rw [Matrix.mulVec_single_one] at he
    have hj := congrFun he j
    simpa [Pi.single_apply, eq_comm] using hj
  have hs : Uᴴ *ᵥ Pi.single r 1 = Pi.single r 1 := by
    calc
      Uᴴ *ᵥ Pi.single r 1 = Uᴴ *ᵥ (U *ᵥ Pi.single r 1) := by rw [h.2]
      _ = Pi.single r 1 := by rw [Matrix.mulVec_mulVec, hunit, Matrix.one_mulVec]
  have hr : ∀ j, U r j = if j = r then 1 else 0 := by
    rw [Matrix.mulVec_single_one] at hs
    intro j
    have hj := congrArg star (congrFun hs j)
    simpa [Matrix.conjTranspose_apply, Pi.single_apply, eq_comm] using hj
  refine ⟨hc, hr, ?_⟩
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j
  have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ =>
    M (r.succAbove i) (r.succAbove j)) hunit
  have hr0 := hr 0
  have hr1 := hr 1
  have hr2 := hr 2
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    simp_all [referenceBlock, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Fin.sum_univ_three, Fin.succAbove]

/-- Any class matrix has an algebraic diagonal/exchange split. This does not make the
finite update's diagonal a phase, or identify its exchange with the native generator. -/
theorem class_exchange_split (A : Matrix (Fin 3) (Fin 3) ℂ) :
    A = Matrix.diagonal (fun i => A i i) + (A - Matrix.diagonal (fun i => A i i)) ∧
    (∀ i, (A - Matrix.diagonal (fun i => A i i)) i i = 0) := by
  constructor
  · abel
  · intro i; simp

/-- Exact finite-update bridge: robust stationarity is the canonical robust_iff applied
 to U-1. It needs no generator or Sites-to-class lift. U-1 need not be off-diagonal. -/
theorem robust_fixed_iff (U : Matrix (Fin 3) (Fin 3) ℂ) (u : Fin 3 → ℂ) :
    (∀ φ : Fin 3 → ℂ, (∀ c, ‖φ c‖ = 1) →
      U *ᵥ (fun c => φ c * u c) = (fun c => φ c * u c)) ↔
    ∀ b c, u c ≠ 0 → U b c = if b = c then 1 else 0 := by
  simpa only [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero,
    Matrix.sub_apply, Matrix.one_apply] using
    (PersistenceSelections.robust_iff (U - 1) u)

/-- The Margin implication is already on Fin 3. Applying it requires identifying the
node's exchange and its independent-phase disturbance contract, not a change of dimension. -/
theorem robust_exchange (X : Matrix (Fin 3) (Fin 3) ℂ) (u : Fin 3 → ℂ) :
    (∀ φ : Fin 3 → ℂ, (∀ c, ‖φ c‖ = 1) → X *ᵥ (fun c => φ c * u c) = 0) ↔
      ∀ b c, u c ≠ 0 → X b c = 0 := PersistenceSelections.robust_iff X u

/-- A zero-leg transfer is a path fact, not zero total response. -/
theorem zero_leg_class : NodeBoundary.legs 0 = 0 := NodeBoundary.legs_values.1

abbrev bookedLoad : ℝ := (MaximinRefresh.active.card : ℝ)
abbrev availableSlots : ℝ := WeakField.available E8Values.Delta bookedLoad
abbrev availableFraction : ℝ := WeakField.clockSpeed E8Values.Delta bookedLoad

theorem ledger : bookedLoad = 32 ∧ availableSlots = 11 ∧ availableFraction = 11/43 := by
  norm_num [bookedLoad, availableSlots, availableFraction, WeakField.available,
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

open PersistenceMechanics.ImpedanceMatching

/-- A reference attachment leaves the incident drive unspecified.
Hold the parts, binding, whole, labels and costs fixed. Even fixing the
same positive impedances at transmission α, both zero drive and unit
drive are possible in the PM interface ledger with the same reserve.
These are interface witnesses, not realizations of a neutral update. -/
theorem reference_drive_free {E P Q G : Type*} [NormedAddCommGroup E]
    [PersistenceMechanics.PillarNecessity.ProtocolReading P]
    [PersistenceMechanics.PillarNecessity.ProtocolReading Q] {n : ℕ}
    (host : CompositeExecution E P Q n G) (hp : host.Persists) :
    ∃ s l : ℝ, 0 < s ∧ 0 < l ∧ transmission s l = causalCoupling ∧
      ∀ d ∈ Set.Icc (0 : ℝ) 1,
        let c := { host with interface := { host.interface with
          incident := d, reserve := 1 - causalCoupling, source := s, load := l } }
        (withReference c).Persists ∧ transmitted d s l = d * causalCoupling := by
  obtain ⟨ha, hb⟩ := causalCoupling_bounds
  let t := Real.sqrt (1 - causalCoupling)
  have ht : t ^ 2 = 1 - causalCoupling := Real.sq_sqrt (by linarith)
  have he : transmission (1-t) (1+t) = causalCoupling := by
    rw [transmission, realize, ht]
    ring
  refine ⟨1-t, 1+t, by nlinarith [sq_nonneg (t-1)], by nlinarith [sq_nonneg (t+1)],
    he, ?_⟩
  intro d hd c
  refine ⟨withReference_persists c ⟨hp.1, hp.2.1, hp.2.2.1, ?_, hp.2.2.2.2⟩, ?_⟩
  · change d * reflection (1-t) (1+t) ^ 2 ≤ 1 - causalCoupling
    rw [realize, ht]
    exact mul_le_of_le_one_left (by linarith) hd.2
  · rw [transmitted, he]

end ParticleAction.NodeLaws
