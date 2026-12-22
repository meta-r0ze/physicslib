import PersistenceMechanics.UncorrectedWander
import ParticleSubstrate.SectorPillars
import E8Constants.ReferenceAxis
import E8Action.ColourRegister
import E8Action.FlatPersistence
import E8Constants.ReferenceEconomy

/-!
# Physical record Map and the limit of the colour argument

Gauge Map (`SectorPillars.Map`) is a finite observability screen. Physical
Map below is `PillarNecessity.Map` for an admitted drifting record. Its repair
is obtained only from the supplied reference-relative readout. No physical
record or disturbance is selected by this interface.

`axis_stabilizer` concerns generators fixing the reference axis; it does not
restrict all measurements to the reference axis. `stabilizer_not_readout_blind`
exhibits a traceless Hermitian colour generator fixing that axis but reading
two colour states differently. `readout_colour_free` applies to A tensor 1,
and becomes independent of colour only at fixed colour norm.

GaugeFluctuation.hess and CommonResponse.stateFlag provide fluctuations and
transport comparisons, not an admitted recurring drift of a typed record.
FlatPersistence.flag_zero_iff even detects a moved carrier. The construction
`drifting` admits a lifted angle with periodic viability. The disturbance
contract supplies recurrence by an irrational step and an excluded open arc.
For correction through the reference alone,
the vacuum's reference has no colour response (`vacuum_reference_not_persistent`).
-/
noncomputable section
namespace ParticleSubstrate.ColourMap
open Matrix
open scoped Kronecker
open PersistenceMechanics

variable {E : Type*} [NormedAddCommGroup E] {P : Type*} [PillarNecessity.ProtocolReading P]

/-- A candidate's admitted record model and reference-relative repair channel.
The interface does not assert that a gauge fluctuation realizes this model. -/
structure ReferenceRecord (E Signal P : Type*) [NormedAddCommGroup E] where
 model : SectorPillars.Candidate → PillarNecessity.Model E P
 readout : SectorPillars.Candidate → ℕ → Signal
 referenceSignal : Signal
 correction : Signal → ℝ
 correction_zero : correction referenceSignal = 0
 correction_eq : ∀ p t, (model p).mapGain *
   (((model p).trace t).record - (model p).reference) = correction (readout p t)

/-- Every family of record models gives a `ReferenceRecord`: read the correction itself. So the
interface can be met, and by persisting records when the family persists. -/
def ReferenceRecord.ofModel (model : SectorPillars.Candidate → PillarNecessity.Model E P) :
    ReferenceRecord E ℝ P where
  model := model
  readout p t := (model p).mapGain * (((model p).trace t).record - (model p).reference)
  referenceSignal := 0
  correction := id
  correction_zero := rfl
  correction_eq _ _ := rfl

/-- The same record with its correction switched off: it drifts away from the reference. -/
def uncorrected (m : PillarNecessity.Model E P) : PillarNecessity.Model E P :=
  { m with
    trace := fun t => { m.trace t with record := m.reference + t * m.drift }
    mapGain := 0
    mapGain_nonneg := le_rfl
    mapGain_le_one := zero_le_one
    record_step := by intro t; push_cast; ring }

/-- Physical Map is positive corrective gain in the admitted drifting record,
separate from SectorPillars.Map's gauge-label screen. -/
def PhysicalMap {Signal : Type*} (r : ReferenceRecord E Signal P)
    (p : SectorPillars.Candidate) : Prop := PillarNecessity.Map (r.model p)

theorem physical_map_necessary {Signal : Type*} (r : ReferenceRecord E Signal P)
    (p : SectorPillars.Candidate) (hp : PillarNecessity.Persists (r.model p)) :
    PhysicalMap r p := PillarNecessity.map_necessary _ hp

/-- A genuinely drifting record with no correction signal cannot persist.
Applying this to colour requires the missing admitted record evolution. -/
theorem no_signal_not_persistent {Signal : Type*} (r : ReferenceRecord E Signal P)
    (p : SectorPillars.Candidate)
    (hs : ∀ t, r.readout p t = r.referenceSignal) :
    ¬ PillarNecessity.Persists (r.model p) := by
 intro hp
 have hc (t : ℕ) : (r.model p).mapGain *
     (((r.model p).trace t).record - (r.model p).reference) = 0 := by
  rw [r.correction_eq, hs, r.correction_zero]
 obtain ⟨t, ht⟩ := Pillars.dissolution
   (x := fun t => ((r.model p).trace t).record) (r.model p).drift_pos
   (fun t => by rw [(r.model p).record_step, hc]; ring)
   ((r.model p).reference + (r.model p).recordBound)
 have hb := (abs_le.mp (PillarNecessity.viable_at _ hp t).2.2.1).2
 linarith

/-- The colour-free tensor readout has equal values for equal-norm colours.
This is a theorem about the stated readout, not all admissible readouts. -/
theorem equal_norm_readouts {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℂ) (ψ : m → ℂ) (χ η : n → ℂ)
    (h : star χ ⬝ᵥ χ = star η ⬝ᵥ η) :
    star (fun p : m × n => ψ p.1 * χ p.2) ⬝ᵥ
      ((A ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ fun p => ψ p.1 * χ p.2) =
    star (fun p : m × n => ψ p.1 * η p.2) ⬝ᵥ
      ((A ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ fun p => ψ p.1 * η p.2) := by
 rw [E8Action.ColourRegister.readout_colour_free,
   E8Action.ColourRegister.readout_colour_free, h]

/-- Fixing the reference axis does not make every colour readout constant.
The witness lies in the traceless Hermitian stabilizer algebra. -/
theorem stabilizer_not_readout_blind :
    ∃ B : Matrix (Fin 4) (Fin 4) ℂ,
      Bᴴ = B ∧ B.trace = 0 ∧ E8Constants.ReferenceAxis.FixesAxis B ∧
      B 1 1 ≠ B 2 2 := by
 refine ⟨E8Constants.ReferenceAxis.ext (Matrix.diagonal ![1,-1,0]), ?_, ?_, ?_, ?_⟩
 · apply E8Constants.ReferenceAxis.ext_hermitian
   ext i j
   fin_cases i <;> fin_cases j <;> norm_num [Matrix.conjTranspose_apply, Matrix.diagonal]
 · rw [E8Constants.ReferenceAxis.ext_trace]
   norm_num [Matrix.trace, Fin.sum_univ_three, Matrix.diagonal]
 · intro i
   fin_cases i <;> rfl
 · change (1 : ℂ) ≠ -1
   norm_num

/-- Existing transport readouts can detect colour motion; the colour-free
flavor readout is not a universal no-readout theorem. -/
theorem transport_detects_moved {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (χ : ι → ℂ) (hm : U *ᵥ χ ≠ χ) :
    E8Action.CommonResponse.stateFlag U χ ≠ 0 := by
 intro h
 exact hm ((E8Action.FlatPersistence.flag_zero_iff U χ).mp h)

/-! ## An isolated colour record has no reference to read

Map corrects a drifting record toward a retained reference, through a readout. The reference an
isolated object can read is the vacuum's reserved one, and Economy with unbroken colour makes it
the lepton doublet `L` (`E8Constants.ReferenceEconomy.economy_selects_lepton`), whose colour
response is zero (`colour_unbroken_iff`). A colour record read through that reference reads
`response * deviation = 0`: the reference signal at every tick. So a drifting colour record of an
isolated object has no correction signal and does not persist (`no_signal_not_persistent`).

`ColourReadout`: the record's readout reads the colour deviation only through the reference's
colour response. `colour_blind_reference_not_persistent`: with zero response, no persistence.
`vacuum_reference_not_persistent`: the vacuum's reference `L` has zero response.

What this gives `Catalogue.IsolatedColour` (proved in ParticleAction `ColourConfinement.isolated_colour_records`): two readings, (a) a non-singlet's colour
record drifts (it has a `ReferenceRecord` model), and (b) its readout reads colour only through its
reference. A singlet has no colour record to drift; in a bound state the partners can supply the
colour reference (`PersistenceMechanics.Execution.CompositeExecution`, the binding). A coloured payload reference would
itself be an isolated non-singlet. -/

/-- The record's readout reads the colour deviation only through the reference's colour response. -/
structure ColourReadout {Signal : Type*} (r : ReferenceRecord E Signal P)
    (p : SectorPillars.Candidate) where
  response : ℝ
  deviation : ℕ → ℝ
  read : ℝ → Signal
  read_zero : read 0 = r.referenceSignal
  readout_eq : ∀ t, r.readout p t = read (response * deviation t)

/-- A readout with full colour response. -/
def ColourReadout.ofModel (model : SectorPillars.Candidate → PillarNecessity.Model E P)
    (p : SectorPillars.Candidate) : ColourReadout (ReferenceRecord.ofModel model) p where
  response := 1
  deviation t := (model p).mapGain * (((model p).trace t).record - (model p).reference)
  read := id
  read_zero := rfl
  readout_eq _ := (one_mul _).symm

/-- A readout with no colour response, on the uncorrected record. So the hypotheses of
`colour_blind_reference_not_persistent` can be met. -/
def ColourReadout.blind (m : PillarNecessity.Model E P) (p : SectorPillars.Candidate) :
    ColourReadout (ReferenceRecord.ofModel fun _ => uncorrected m) p where
  response := 0
  deviation _ := 0
  read := id
  read_zero := rfl
  readout_eq _ := by simp [ReferenceRecord.ofModel, uncorrected]

/-- **A colour-blind reference leaves a drifting colour record without a signal.** -/
theorem colour_blind_reference_not_persistent {Signal : Type*} (r : ReferenceRecord E Signal P)
    (p : SectorPillars.Candidate) (c : ColourReadout r p) (h0 : c.response = 0) :
    ¬ PillarNecessity.Persists (r.model p) :=
  no_signal_not_persistent r p fun t => by rw [c.readout_eq, h0, zero_mul, c.read_zero]

/-- **Read through the vacuum's reference `L`, an isolated colour record does not persist.** -/
theorem vacuum_reference_not_persistent {Signal : Type*} (r : ReferenceRecord E Signal P)
    (p : SectorPillars.Candidate) (c : ColourReadout r p)
    (hc : c.response = E8Constants.GaugeReadoutWeights.colourIndex
      (E8Constants.ReferenceCharge.ref .L)) :
    ¬ PillarNecessity.Persists (r.model p) :=
  colour_blind_reference_not_persistent r p c
    (hc.trans ((E8Constants.ReferenceEconomy.colour_unbroken_iff .L).mpr (Or.inl rfl)))

/-! ## Margin: a held colour has no room

The substrate's gauge fluctuations rotate colour by arbitrarily small angles, and with no colour
reference every orientation costs the same. An isolated record that holds one colour orientation
(viable set `{c}` in the colour angle) is left by every such rotation: it has no Margin and does
not persist (`held_colour_not_persists`, `PillarNecessity.point_viable_not_persists`). This uses no
drift. `symmetric_move_free`: under an update that commutes with colour, a colour rotation keeps
the energy, so every orientation costs the same; a singlet is the state every colour generator fixes
(`E8Constants.ReferenceStabilizer.Fixes`), a non-singlet is moved. Its reading: a non-singlet's
record is its colour orientation. Without that reading: an uncorrected colour angle with an
irrational step per tick leaves any set of angles that misses an arc
(`PersistenceMechanics.UncorrectedWander.uncorrected_angle_not_persists`); so either the record's
viable set contains every orientation (its identity reads no colour) or it does not persist. -/

/-- **An isolated record holding one colour orientation does not persist.** -/
theorem held_colour_not_persists (m : PillarNecessity.Model ℝ P) (c : ℝ) (hv : m.viable = {c})
    (h0 : (m.trace 0).position = c) : ¬ PillarNecessity.Persists m :=
  PillarNecessity.point_viable_not_persists m c hv h0

/-- **A symmetry move costs nothing**: for an update symmetric under a unitary `U` (colour is
unbroken), the rotated state has the same energy. So with no colour reference every colour
orientation of a record costs the same. -/
theorem symmetric_move_free {ι : Type*} [Fintype ι] [DecidableEq ι] (H U : Matrix ι ι ℂ)
    (hu : U ∈ unitary (Matrix ι ι ℂ)) (hc : H * U = U * H) (φ : ι → ℂ) :
    star (U *ᵥ φ) ⬝ᵥ (H *ᵥ (U *ᵥ φ)) = star φ ⬝ᵥ (H *ᵥ φ) := by
  have h : Uᴴ * U = 1 := hu.1
  rw [mulVec_mulVec, hc, ← mulVec_mulVec, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h,
    one_mulVec]

/-! ## A lone colour vector has no invariant readout; a pair does

Gauge invariance (E8Action `GaugeInvariance`: the action and its survival weight are invariant
under a unitary at every site) leaves only invariant readouts. A linear readout `w . phi` of a lone
colour vector that is unchanged by the colour rotations `diag(-1, -1, 1)` and `diag(1, -1, -1)` (both
in `SU(3)`) is zero (`lone_colour_no_readout`). A partner gives one: `psi^dagger phi` is unchanged
when the same unitary acts on both (`pair_readout_invariant`). So the colour of an isolated
non-singlet is unreadable, and a colour reference must be a partner. -/

/-- **A linear readout of a lone colour vector unchanged by two colour sign flips is zero.** -/
theorem lone_colour_no_readout (w : Fin 3 → ℂ)
    (h1 : ∀ φ : Fin 3 → ℂ, w ⬝ᵥ (Matrix.diagonal ![-1, -1, 1] *ᵥ φ) = w ⬝ᵥ φ)
    (h2 : ∀ φ : Fin 3 → ℂ, w ⬝ᵥ (Matrix.diagonal ![1, -1, -1] *ᵥ φ) = w ⬝ᵥ φ) : w = 0 := by
  have a0 := h1 (Pi.single 0 1)
  have a1 := h1 (Pi.single 1 1)
  have a2 := h2 (Pi.single 2 1)
  simp [dotProduct, Matrix.mulVec, Matrix.diagonal, Pi.single_apply] at a0 a1 a2
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply] <;>
    first
    | assumption
    | linear_combination (-1 / 2 : ℂ) * a0
    | linear_combination (1 / 2 : ℂ) * a0
    | linear_combination (-1 / 2 : ℂ) * a1
    | linear_combination (1 / 2 : ℂ) * a1
    | linear_combination (-1 / 2 : ℂ) * a2

/-- **A pair readout is invariant** under any unitary acting on both. -/
theorem pair_readout_invariant {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hu : U ∈ unitary (Matrix n n ℂ)) (ψ φ : n → ℂ) :
    star (U *ᵥ ψ) ⬝ᵥ (U *ᵥ φ) = star ψ ⬝ᵥ φ := by
  have h : Uᴴ * U = 1 := hu.1
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]

/-- **A lone colour record has no Map.** If an isolated record's readout is linear in its own
colour vector (`w ⬝ φ t`, read through `read` with `read 0` the reference signal) and gauge
invariance holds for the two colour sign flips, the readout is the reference signal at every tick
(`lone_colour_no_readout`), so the drifting record has no correction and does not persist
(`no_signal_not_persistent`). This joins the two readings of `vacuum_reference_not_persistent`:
with no partner there is no colour readout at all. -/
theorem lone_colour_not_persistent {Signal : Type*} (r : ReferenceRecord E Signal P)
    (p : SectorPillars.Candidate) (read : ℂ → Signal) (hread : read 0 = r.referenceSignal)
    (w : Fin 3 → ℂ) (φ : ℕ → Fin 3 → ℂ) (hout : ∀ t, r.readout p t = read (w ⬝ᵥ φ t))
    (h1 : ∀ ψ : Fin 3 → ℂ, w ⬝ᵥ (Matrix.diagonal ![-1, -1, 1] *ᵥ ψ) = w ⬝ᵥ ψ)
    (h2 : ∀ ψ : Fin 3 → ℂ, w ⬝ᵥ (Matrix.diagonal ![1, -1, -1] *ᵥ ψ) = w ⬝ᵥ ψ) :
    ¬ PillarNecessity.Persists (r.model p) := by
  have hw := lone_colour_no_readout w h1 h2
  exact no_signal_not_persistent r p fun t => by rw [hout, hw, zero_dotProduct, hread]


/-- A relative orientation in the first two colours. The second
component fixes a phase reference inside the vector. -/
def orientedColour (θ : ℝ) : Fin 3 → ℂ :=
  ![Complex.exp ((θ : ℂ) * (2 * Real.pi * Complex.I)), 1, 0]

/-- A local diagonal colour rotation with opposite first and third
phases increments the lifted angle. -/
theorem colour_step (θ ξ : ℝ) :
    let u := (orientedColour ξ) 0
    diagonal ![u,1,star u] *ᵥ orientedColour θ = orientedColour (θ+ξ) ∧
    (diagonal ![u,1,star u]).det = 1 := by
  constructor
  · funext i
    fin_cases i <;> simp [mulVec_diagonal, orientedColour, add_mul, Complex.exp_add, mul_comm]
  · have h : (orientedColour ξ) 0 * star ((orientedColour ξ) 0) = 1 := by
      change Complex.exp _ * star (Complex.exp _) = 1
      rw [Complex.star_def, Complex.mul_conj]
      simp [Complex.normSq_eq_norm_sq, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    simpa [Fin.prod_univ_three] using h


/-- **Colour events cannot make the step.** Colour's own events are colour root reflections
(E8Action `RootMaintenance.event_is_root`, `FactorRepair`), so a word of them permutes the colours,
and the abelian phase riding on events is one scalar `c`. If the step `diag(u, 1, ū)` of
`colour_step` were such a scalar times a permutation, then `u = 1`: no turn at all, rational or
irrational. A recurring colour disturbance from E8 events is therefore a finite-order permutation
(ParticleSubstrate TODO, "Colour record"). -/
theorem colour_step_not_permutation (u c : ℂ) (hu : u ≠ 0) (σ : Equiv.Perm (Fin 3))
    (h : ∀ i j, diagonal ![u, 1, star u] i j = c * (if σ i = j then 1 else 0)) : u = 1 := by
  have h11 := h 1 1
  have h00 := h 0 0
  by_cases h1 : σ 1 = 1 <;> by_cases h0 : σ 0 = 0 <;>
    simp [diagonal_apply_eq, h1, h0] at h11 h00 <;> simp_all

/-- A spin or shift pulse acting as A ⊗ 1 cannot implement the
irrational colour step, even through a faithful encoding of the colour
vector on the spectator register. Hold the output spin amplitude fixed
on both sides. This applies to a silent pulse and to any relative
product of such pulses. -/
theorem spectator_excludes_drift {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (A : Matrix X X ℂ) (ψ : X → ℂ) (live : A *ᵥ ψ ≠ 0)
    (encode : (Fin 3 → ℂ) → (Y → ℂ)) (faithful : Function.Injective encode)
    (θ ξ : ℝ) (hi : Irrational ξ) :
    (A ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ TypedModes.tensor ψ (encode (orientedColour θ)) ≠
      TypedModes.tensor (A *ᵥ ψ) (encode (orientedColour (θ+ξ))) := by
  rw [TypedModes.tensor_action,one_mulVec]
  intro he
  obtain ⟨i,hi'⟩ := Function.ne_iff.mp live
  have eq : orientedColour θ = orientedColour (θ+ξ) := by
    apply faithful
    funext j
    exact mul_left_cancel₀ hi' (congrFun he (i,j))
  have h := congrFun eq 0
  simp only [orientedColour,Matrix.cons_val_zero,Complex.ofReal_add,add_mul,
    Complex.exp_add] at h
  have h1 := mul_left_cancel₀ (Complex.exp_ne_zero _) ((mul_one _).trans h)
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h1.symm
  have hp : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  apply hi.ne_int k
  exact_mod_cast mul_right_cancel₀ hp hk

/-- Extend any reserve, clock and Protocol by a drifting colour angle.
The unwrapped record and position track the same angle. A linear probe
invariant under the two colour sign flips supplies no repair. -/
def drifting (base : SectorPillars.Candidate → PillarNecessity.Model ℝ P)
    (θ ξ : ℝ) (hξ : 0 < ξ) (w : Fin 3 → ℂ)
    (blind : w = 0) : ReferenceRecord ℝ ℂ P where
  model p := { base p with
    trace := fun n => { (base p).trace n with position := θ + n * ξ, record := θ + n * ξ }
    mapGain := 0
    mapGain_nonneg := le_rfl
    mapGain_le_one := zero_le_one
    drift := ξ
    drift_pos := hξ
    record_step := by intro n; simp; ring
    reserve_step := (base p).reserve_step
    feedback_initial := (base p).feedback_initial
    feedback_step := (base p).feedback_step }
  readout _ n := w ⬝ᵥ orientedColour (θ + n * ξ)
  referenceSignal := 0
  correction := Complex.re
  correction_zero := rfl
  correction_eq := by intros; simp [blind]

/-- Even a periodic viability test fails on the actual orbit. The
irrational step is a disturbance contract, not a consequence of blindness. -/
theorem drift_fails (base : SectorPillars.Candidate → PillarNecessity.Model ℝ P)
    (p : SectorPillars.Candidate) (θ ξ : ℝ) (hξ : 0 < ξ) (hi : Irrational ξ)
    (w : Fin 3 → ℂ) (blind : w = 0)
    (periodic : ∀ y (k : ℤ), y ∈ (base p).viable ↔ y + k ∈ (base p).viable)
    (x ε : ℝ) (he : 0 < ε) (gap : ∀ y, |y-x| < ε → y ∉ (base p).viable) :
    ¬ PillarNecessity.Persists ((drifting base θ ξ hξ w blind).model p) :=
  UncorrectedWander.uncorrected_angle_not_persists _ ξ hi θ (fun _ => rfl)
    periodic x ε he gap

end ParticleSubstrate.ColourMap
