import PMConstants.CarrierDirectionRegister
import PMElementaryParticles.LeptonMasses
import PMKAutomaton.RestWorkload
import PMKAutomaton.WallRestPhase
import PMKAutomaton.LineCount
import PMKAutomaton.SectorPillarsCPG
import PMKAutomaton.SectorToll
import PMAction.CarrierStatistics
import PMSubstrate.NetCost

/-!
# F2 muon ledger: term-by-term test, without a derived footprint

The legacy muon ledger is the target, not a sector premise. The full
sigma-direction register is canonical upstream, but its physical occupation
and independent-line realization are not selected. Conditional one-radian
PER-TICK lines would contribute sigma*Delta events. The sharp width-one
classical workload has Delta turns, while its quantum wall fundamental mode
has pi*Delta phase events. Turning classical saturation into Delta phase
events therefore needs a new currency/occupied-mode identification.

A full U(1) phase winding distributed over a refresh contributes 2*pi events.
A full SPATIAL spin-half turn instead contributes pi under the uniform tick
reading (CarrierStatistics.two_pi_rotation=-1). Neither statistics nor the
register selects one turn per refresh. Protocol's negative sign is valid for
an actual suppressed transition set, not for an unpriced spin angle alone.

The Map term fails the provisioning sign test: any nonnegative Map count
contributes nonnegatively, while the legacy anchor is -chi. The footprint's
map=-1 is a declared credit. A boundary orientation count is not an event
removal mechanism for this carrier. No such removal is supplied here.
LedgerSigns permits baseline-relative sharing and removal credits; this theorem
only excludes nonnegative provisioning, not every possible Map saving.

The feedback fixed point is unique. Alpha is the calibrated node-through
price per admitted leg at unit toll. The sum of chi boundary labels and
sigma direction labels has chi+sigma elements; identifying those labels
with distinct mandatory leak events and supplying recursive returns are readings.
Sigma already includes boundary directions; the label sum does not establish
physical non-overlap or explain why these leaks are additive.
No feedback schedule or carrier rate is inferred from that cardinality.

Assembly stops at these failures. No derived muon footprint replaces the
legacy ledger. A point register has one label, not a one-event phase theorem:
extending the same per-line tick sweep to it costs Delta, whereas one event
costs one by the separate unit definition. Its physical execution is missing.
-/
noncomputable section
namespace PMElementaryParticles.MuonPillars
open Matrix PMAction PMKAutomaton PMSubstrate PMSubstrate.E8Values
open PMConstants.CarrierDirectionRegister

/-- Naming the full-register occupation reading does not assert a muon mode. -/
def FullLineRegister (occupied : Finset Direction) : Prop := occupied=directionRegister true

theorem occupied_register_count (occupied : Finset Direction) (h : FullLineRegister occupied) :
    occupied.card=sigma := by rw [h]; exact line_register_card

/-- Conditional phase currency, independent of any legacy footprint: one
radian per tick on each independent occupied direction line. -/
theorem capacity_if_unit_tick_phase (phase : Direction → ℝ) (hphase : ∀ d, phase d=1) :
    (∑ d, OccupancyCost.massEvents (phase d))=(sigma:ℝ)*(Delta:ℝ) := by
 simp [hphase,OccupancyCost.massEvents_eq,directions]

/-- The sharp classical width-one orbit counts turns, not phase events. -/
theorem width_one_classical :
    ClassicalLimit.average
      (ClassicalLimit.nativeReversals (ClassicalLimit.explicitRule 0 false)
        (RestWorkload.arcState 1 (RestWorkload.arcMarkers 1) 0) 2) 2=43 := by
 have h := RestWorkload.arc_average 1 (RestWorkload.arcMarkers 1) false (by norm_num)
   (RestWorkload.arc_markers_word 1 (by norm_num) (by norm_num))
 simpa using h

/-- The corresponding quantum phase has the existing pi conversion. -/
theorem width_one_phase :
    WallRestPhase.periodPhase 1=Real.pi*43 ∧ WallRestPhase.periodPhase 1≠43 := by
 have h := WallRestPhase.fundamental_phase_width 1 (by norm_num)
 have he : WallRestPhase.periodPhase 1=Real.pi*43 := by simpa using h
 refine ⟨he,?_⟩
 rw [he]
 have hp := Real.pi_gt_three
 nlinarith

/-- Width-one quantum fundamental phase in the canonical event currency. -/
theorem width_one_phase_events :
    OccupancyCost.massEvents (TwoStreamDispersion.restPhase (WallRestPhase.gap 1))=
      Real.pi*(Delta:ℝ) := by
 rw [WallRestPhase.gap_eq 1 (by norm_num)]
 simp only [Nat.cast_one,div_one]
 rw [TwoStreamDispersion.rest_phase_eq _ Real.pi_pos.le le_rfl,OccupancyCost.massEvents_eq]
 ring

/-- If all sigma occupied lines use that quantum mode, their phase budget
is sigma*pi*Delta, not the requested sigma*Delta sweep. This still requires
independent lines and selection of that mode on each of them. -/
theorem width_one_register_events :
    (∑ _ : Direction, OccupancyCost.massEvents
      (TwoStreamDispersion.restPhase (WallRestPhase.gap 1)))=
      (sigma:ℝ)*Real.pi*(Delta:ℝ) := by
 simp only [width_one_phase_events,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
 ring

/-- A full phase winding, IF performed uniformly over one refresh. -/
theorem full_phase_turn_events :
    OccupancyCost.massEvents (TwoStreamDispersion.restPhase (2*Real.pi/43))=2*Real.pi := by
 rw [TwoStreamDispersion.rest_phase_eq _ (by positivity) (by have := Real.pi_pos; linarith),
   OccupancyCost.massEvents_eq]
 norm_num [Delta_eq]
 ring

/-- A spatial spin-half full turn has half that phase under the same cadence. -/
theorem spatial_spin_turn_events :
    OccupancyCost.massEvents (TwoStreamDispersion.restPhase (Real.pi/43))=Real.pi := by
 rw [TwoStreamDispersion.rest_phase_eq _ (by positivity) (by have := Real.pi_pos; linarith),
   OccupancyCost.massEvents_eq]
 norm_num [Delta_eq]
 ring

theorem spin_full_turn (S : ConcreteFermion.Spin) :
    CarrierStatistics.spinRotation S (2*Real.pi)=-1 := CarrierStatistics.two_pi_rotation S

theorem spatial_turn_is_not_two_pi_events :
    OccupancyCost.massEvents (TwoStreamDispersion.restPhase (Real.pi/43))≠2*Real.pi := by
 rw [spatial_spin_turn_events]
 have hp := Real.pi_pos
 linarith

/-- A negative Protocol contribution is justified only for actual removal
from a baseline transition event set under the existing event model. -/
theorem regulator_sign {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (removed baselineEvents : Finset Ω) (h : removed⊆baselineEvents) :
    NetCost.prob (baselineEvents \ removed)-NetCost.prob baselineEvents = -NetCost.prob removed := by
 rw [NetCost.removal_subtracts removed baselineEvents h]
 ring

/-- Nonnegative provisioning cannot equal the legacy negative Map anchor. -/
theorem map_provision_conflict (count : ℕ) :
    (count:ℝ)*mapTerm baseline ≠ -(chi:ℝ) := by
 have hn : (0:ℝ)≤count := Nat.cast_nonneg _
 norm_num [mapTerm,baseline,chi_eq]
 nlinarith

theorem legacy_map_is_credit : LeptonMasses.muonFootprint.map = -1 := rfl

/-- Replacing the credit by positive provisioning changes the target by
2*chi. This is a sign diagnostic, not a proposed replacement mass. -/
theorem positive_map_shift :
    ((Delta:ℝ)*(sigma:ℝ)+(chi:ℝ)-2*Real.pi+LeptonMasses.muonFeedback)-
      LeptonMasses.muon = 2*(chi:ℝ) := by
 rw [LeptonMasses.muon_ledger]
 unfold LeptonMasses.muonFeedback
 ring

/-- The supplied recursive feedback law has exactly the legacy fixed point.
The leak count and return rule are not derived by this algebra. -/
theorem feedback_fixed_iff (x : ℝ) :
    x=((chi+sigma:ℕ):ℝ)*causalCoupling+causalCoupling*x ↔ x=LeptonMasses.muonFeedback := by
 have ha := causalCoupling_bounds.2
 have hn : 1-causalCoupling≠0 := ne_of_gt (sub_pos.mpr ha)
 constructor
 · intro h
   unfold LeptonMasses.muonFeedback
   apply (eq_div_iff hn).mpr
   linear_combination h
 · rintro rfl
   exact LeptonMasses.muonFeedback_fixpoint (ne_of_lt ha)

/-- Geometrical labels only; assigning one mandatory leak to each is a
physical execution reading. No new leak law is defined here. -/
theorem boundary_direction_labels :
    Fintype.card (Fin chi ⊕ Direction)=chi+sigma := by decide +kernel

/-- SectorToll supplies alpha per calibrated through-leg service. -/
theorem calibrated_feedback_seed (w : ℝ)
    (hc : ∀ nL nR, PMConstants.HandoffAdmittance.leftOutflow w nL nR-nL=
      causalCoupling*(nR-nL)) :
    CommonResponse.responseCost 1 (chi+sigma) w=((chi+sigma:ℕ):ℝ)*causalCoupling := by
 rw [(SectorToll.calibrated_leg_price w hc).1]
 simp [CommonResponse.responseCost]

theorem point_register_count : (directionRegister false).card=1 := by
 rw [directionRegister_card]
 simp

/-- Extending the same sweep duty to a point label would give Delta, not one. -/
theorem point_sweep_not_one :
    ((directionRegister false).card:ℝ)*(Delta:ℝ)=43 ∧
    ((directionRegister false).card:ℝ)*(Delta:ℝ)≠1 := by
 rw [point_register_count]
 norm_num [Delta_eq]

/-- The one-event price is still exactly the declared currency unit. -/
theorem point_unit_definition : OccupancyCost.cost {events := 1}=1 :=
 OccupancyCost.cost_oneEvent

end PMElementaryParticles.MuonPillars
