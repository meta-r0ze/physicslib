import PMFermionConstants.CorrectionsIIMargin

/-!
# Ratios, open Map credit and the correction scoreboard

The tier-zero raw account is 1+Margin(1): no active hop labels and no supported
Protocol candidate. Predictions normalize the complete admitted raw total by
that electron total. This is consistent with cost_oneEvent only through a
NAMED common raw-to-electron exchange, not an identity in the original event
account. All prices, floors, phase calibrations and dimensionful rate inputs
must use the same exchange. Keeping an unscaled raw floor after this change
can fail even for a positive correction (explicit theorem below).

Map remains open. Applying a universal chi credit to the point account makes
it negative; credit restricted to regulated boundary labels gives zero at tier
one. Neither policy is derived. The nonzero candidate phase/Map sizes exceed
active Toll, which exceeds the conditional Margin bound; a candidate can also
be absent, so this is not an unconditional ordering of physical corrections.
-/
noncomputable section
namespace PMFermionConstants.CorrectionsII
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values SectorCurrency PersistenceMechanics SupportDimension

def electronTotal : ℝ := 1+margin 1

theorem electron_total_positive : 0<electronTotal := by
 have hm := margin_positive (by norm_num : (0:ℝ)<1)
 unfold electronTotal
 linarith

def prediction (rawTotal : ℝ) : ℝ := rawTotal/electronTotal

/-- [Named common unit calibration] Required before treating these ratios
as physical event masses. Not a change to OccupancyCost's definition. -/
def ElectronCalibration (rawToEvents : ℝ) : Prop :=
 rawToEvents*electronTotal=OccupancyCost.cost {events := 1}

theorem ratio_unit (raw : ℝ) : prediction electronTotal=OccupancyCost.cost {events := 1} ∧
 ElectronCalibration (1/electronTotal) ∧ prediction raw=(1/electronTotal)*raw := by
 rw [OccupancyCost.cost_oneEvent]
 refine ⟨by simp [prediction,electron_total_positive.ne'],?_,?_⟩
 · unfold ElectronCalibration
   rw [OccupancyCost.cost_oneEvent]
   exact one_div_mul_cancel electron_total_positive.ne'
 · simp [prediction,div_eq_mul_inv,mul_comm]

theorem raw_unit_still_differs : electronTotal≠OccupancyCost.cost {events := 1} := by
 rw [OccupancyCost.cost_oneEvent]
 have hm := margin_positive (by norm_num : (0:ℝ)<1)
 unfold electronTotal
 linarith

theorem normalized_floor {raw floor : ℝ} (h : floor≤raw) :
 floor/electronTotal≤prediction raw := div_le_div_of_nonneg_right h electron_total_positive.le

/-- A positive raw correction does not preserve an UNSCALED raw floor after
normalization. No physical two-event particle is asserted. -/
theorem unscaled_floor_counterexample : prediction (2+margin 2)<2 := by
 have hc := margin_constant
 have h2 : margin 2=margin 1/2 := by simp only [margin_formula]; ring
 rw [prediction]
 apply (div_lt_iff₀ electron_total_positive).2
 unfold electronTotal
 rw [h2,hc]
 norm_num

theorem universal_chi_credit_negative : electronTotal-(chi:ℝ)<0 := by
 have hb := margin_bound (by norm_num : (1:ℝ)≤1)
 norm_num [chi_eq,electronTotal] at *
 linarith

def regulatedBoundary (n : ℕ) : Finset Coordinate := restored n∩boundaries

theorem boundary_credit_tier_one : (regulatedBoundary 1).card=0 := by decide +kernel

theorem boundary_credit_tier_two : (regulatedBoundary 2).card=chi := by decide +kernel

theorem margin_vs_active_toll {P : ℝ} (hP : 1≤P) :
 margin P<toll sigma causalCoupling ∧ toll sigma causalCoupling<(0.037:ℝ) ∧
 toll (sigma+chi) causalCoupling<(0.052:ℝ) ∧ toll (sigma+chi) causalCoupling<(chi:ℝ) ∧
 toll (sigma+chi) causalCoupling<Real.pi := by
 have ha := PMConstants.CertifiedConstants.alpha_bounds
 have hp : 0<1-causalCoupling := sub_pos.2 causalCoupling_bounds.2
 have hl : (0.036:ℝ)<toll sigma causalCoupling := by
   rw [toll_formula]; apply (lt_div_iff₀ hp).2; norm_num [sigma_eq]; linarith
 have hu : toll sigma causalCoupling<(0.037:ℝ) := by
   rw [toll_formula]; apply (div_lt_iff₀ hp).2; norm_num [sigma_eq]; linarith
 have h7 : toll (sigma+chi) causalCoupling<(0.052:ℝ) := by
   rw [toll_formula]; apply (div_lt_iff₀ hp).2; norm_num [sigma_eq,chi_eq]; linarith
 have hm := margin_bound hP
 exact ⟨(hm.2.1.trans_lt hm.2.2).trans ((show (0.00013:ℝ)<0.036 by norm_num).trans hl),hu,h7,
   h7.trans (by norm_num [chi_eq]),h7.trans (by linarith [Real.pi_gt_three])⟩

theorem point_margin_exceeds_toll :
 toll (restoredLegs 0).card causalCoupling<margin 1 := by
 rw [restored_leg_counts.1,toll_zero]
 exact margin_positive (by norm_num)

/-- Fill one admitted Protocol owner only; the candidate, readout, support,
frequency and baseline funding remain named application inputs. -/
def fillProtocol (owner : Subsystem) (saving : ℝ) (hs : 0≤saving)
 (other : Subsystem → Pillar → SourcedEntry) : Subsystem → Pillar → SourcedEntry :=
 fun s p => if s=owner ∧ p=.protocol then protocolCredit saving hs else other s p

theorem filled_protocol (owner : Subsystem) (saving : ℝ) (hs : 0≤saving)
 (other : Subsystem → Pillar → SourcedEntry) :
 (fillProtocol owner saving hs other owner .protocol).events.net= -saving := by
 simpa [fillProtocol] using protocol_credit saving hs

/-- Reuse the canonical eighteen-slot status function; no conditional
physical identification is promoted to an unconditional mechanism. -/
theorem correction_scoreboard :
 LeadingSlots.slotStatus .C .toll=.derivedUnderNamedInput ∧
 LeadingSlots.slotStatus .C .protocol=.derivedUnderNamedInput ∧
 LeadingSlots.slotStatus .A .margin=.derivedUnderNamedInput ∧
 Fintype.card (Subsystem × Pillar)=18 := by decide +kernel

end PMFermionConstants.CorrectionsII
