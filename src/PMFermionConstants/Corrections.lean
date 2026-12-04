import PMFermionConstants.LocalizationFloor
import PMFermionConstants.CorrectionsWeak

/-!
# Corrections I: retention is a weight, not a zero-reserve cutoff

NaturalRefresh names the natural-unit phase law: unitMass * refreshTime = 1
radian. Together with OccupancyCost's event convention it fixes the duration
as 1/unitMass; the convention alone supplies no clock in seconds.
RefreshRetention names exponential survival over that duration, with Gamma
already expressed in event units. It is a rate-law identification, not a
consequence of a ledger count.

ReserveMarginIdentification is the existing retained correction allocation.
Under nonnegative correction cost and interface admissibility, exponentially
small retention bounds the mass deficit. Finite widths never give w=0, so
zero_retention_saturation is not applied to a finite weak width. The bound
on a width at B is a conditional self-consistency test, not an existence or
uniqueness theorem for an occupied mass.
-/
noncomputable section
namespace PMFermionConstants.Corrections
open PMElementaryParticles
open PMSubstrate PMSubstrate.E8Values SectorCurrency PersistenceMechanics

/-- [Named natural-unit phase identification] Unit mass accumulates one
radian over this refresh. No physical duration is derived from lattice data. -/
def NaturalRefresh (unitMass duration : ℝ) : Prop := unitMass*duration=1

theorem refresh_duration {unitMass duration : ℝ} (hu : 0<unitMass)
 (h : NaturalRefresh unitMass duration) : duration=1/unitMass := by
 apply (eq_div_iff hu.ne').2
 simpa [NaturalRefresh,mul_comm] using h

theorem refresh_unit_phase {u t : ℝ} (h : NaturalRefresh u t) :
 OccupancyCost.massEvents (u*t/(Delta:ℝ))=OccupancyCost.cost {events := 1} := by
 rw [OccupancyCost.massEvents_eq,OccupancyCost.cost_oneEvent]
 change u*t=1 at h
 rw [h,Delta_eq]
 norm_num

/-- [Named survival rate law] Width Gamma is in event units, so physical
width Gamma*unitMass times refresh duration is Gamma. -/
def RefreshRetention (w Gamma : ℝ) : Prop := w=Real.exp (-Gamma)

theorem natural_survival {u t Gamma : ℝ} (h : NaturalRefresh u t) :
 Rates.survive (Gamma*u) t=Real.exp (-Gamma) := by
 rw [Rates.survive_eq]
 change u*t=1 at h
 congr 1
 calc
  -(Gamma*u)*t= -Gamma*(u*t) := by ring
  _ = -Gamma := by rw [h,mul_one]

theorem retention_bounds {w Gamma : ℝ} (h : RefreshRetention w Gamma) (hG : 0≤Gamma) :
 0<w ∧ w≤1 := by
 rw [h]
 exact ⟨Real.exp_pos _,Real.exp_le_one_iff.2 (by linarith)⟩

theorem retention_upper {w Gamma c : ℝ} (h : RefreshRetention w Gamma) (hc : c≤Gamma) :
 w≤Real.exp (-c) := by
 rw [h]
 exact Real.exp_le_exp.2 (by linarith)

theorem weak_only_retention {w Gamma eps : ℝ} (h : RefreshRetention w Gamma) (hg : Gamma≤eps) :
 Real.exp (-eps)≤w := by
 rw [h]
 exact Real.exp_le_exp.2 (by linarith)

/-- The reserve fraction need not be less than one for this conservative
bound: b>=1 makes B-M<=B*b immediate. No hidden small-reserve hypothesis. -/
theorem approximate_saturation {reserve w tau price W R P y s l M B Gamma c : ℝ}
 (hP : 0<P) (hB : 0≤B) (hs : 0<s) (hl : 0<l)
 (hy : MassInterface.CouplingReadout y s l) (hm : MassConsistency M y B)
 (ha : ImpedanceMatching.Admissible P reserve s l)
 (hi : LeadingSlots.ReserveMarginIdentification reserve w tau price W R)
 (hcost : 0≤SectorMargin.refreshCost tau price W R)
 (hw : RefreshRetention w Gamma) (hc : c≤Gamma) :
 reserve≤Real.exp (-c)*SectorMargin.refreshCost tau price W R ∧
 reserve/P≤Real.exp (-c)*SectorMargin.refreshCost tau price W R/P ∧
 Real.sqrt (1-reserve/P)≤y ∧
 0≤B-M ∧ B-M≤B*(reserve/P) ∧
 B-M≤B*(Real.exp (-c)*SectorMargin.refreshCost tau price W R/P) := by
 have hwu := retention_upper hw hc
 have hwp : 0<w := by rw [hw]; exact Real.exp_pos _
 change reserve=w*SectorMargin.refreshCost tau price W R at hi
 have hr : 0≤reserve := by rw [hi]; positivity
 have hb : 0≤reserve/P := div_nonneg hr hP.le
 have hbound : reserve≤Real.exp (-c)*SectorMargin.refreshCost tau price W R := by
  rw [hi]; exact mul_le_mul_of_nonneg_right hwu hcost
 have hfrac := div_le_div_of_nonneg_right hbound hP.le
 have hlow := (MassInterface.admissible_coupling hP hs hl hy).1 ha
 have hyb := MassInterface.coupling_bounds hs hl hy
 have hpow : 1-reserve/P≤y^2 := by
  change y=MassInterface.amplitude s l at hy
  have ht := (ImpedanceMatching.admissible_iff_transmission hP s l).1 ha
  simpa [←MassInterface.amplitude_sq hs hl,←hy] using ht
 have hlinear : 1-reserve/P≤y := by nlinarith [hyb.1,hyb.2.1]
 change M=y*B at hm
 have hdef : 0≤B-M := by rw [hm]; nlinarith
 have hdefb : B-M≤B*(reserve/P) := by rw [hm]; nlinarith
 exact ⟨hbound,hfrac,hlow,hdef,hdefb,hdefb.trans (mul_le_mul_of_nonneg_left hfrac hB)⟩

theorem budget_retention {Gamma : ℝ → ℝ} {w : ℝ}
 (law : TwoBodyWeakWidth Gamma) (hw : RefreshRetention w (Gamma linkBudget)) :
 0<w ∧ w≤Real.exp (-3000) := by
 refine ⟨?_,retention_upper hw (rate_at_budget law)⟩
 rw [hw]
 exact Real.exp_pos _

theorem threshold_retention {Gamma : ℝ → ℝ} {m w : ℝ}
 (law : TwoBodyWeakWidth Gamma) (hw : RefreshRetention w (Gamma m))
 (hm : vectorMass+20000≤m) : w≤Real.exp (-50) :=
 retention_upper hw (rate_above_threshold law hm)

/-- Conditional budget-point test only: the rate is evaluated at B. A
self-consistent mass below B requires its OWN width or the threshold theorem;
no continuity/existence assertion for the coupled mass equation is hidden. -/
theorem budget_saturation_error {Gamma : ℝ → ℝ} {reserve w tau price W R P y s l M : ℝ}
 (law : TwoBodyWeakWidth Gamma) (hw : RefreshRetention w (Gamma linkBudget))
 (hP : 0<P) (hs : 0<s) (hl : 0<l) (hy : MassInterface.CouplingReadout y s l)
 (hm : MassConsistency M y linkBudget) (ha : ImpedanceMatching.Admissible P reserve s l)
 (hi : LeadingSlots.ReserveMarginIdentification reserve w tau price W R)
 (hcost : 0≤SectorMargin.refreshCost tau price W R) :
 (3000:ℝ)≤Gamma linkBudget ∧
 0≤linkBudget-M ∧ linkBudget-M≤linkBudget*
   (Real.exp (-3000)*SectorMargin.refreshCost tau price W R/P) := by
 have hb : 0≤linkBudget := by linarith [link_budget_bounds.1]
 have he := approximate_saturation hP hb hs hl hy hm ha hi hcost hw (rate_at_budget law)
 exact ⟨rate_at_budget law,he.2.2.2.1,he.2.2.2.2.2⟩

end PMFermionConstants.Corrections
