import PMFermionConstants.BoundaryCertificates

/-!
# v2: existence accounting and the electron Margin floor

This supersedes no v1 declaration. ConfigurationImpliesExistence is a NAMED
pricing admission: a restored configuration already certifies existence,
and its separate existence bill is zero. The finite Unit factor carries no
additional state distinction; repeat_lowers_margin penalizes duplicate bills,
but neither result identifies the physical bill without this admission.
Topological labels alone need not restore any configuration coordinate.

ElectronIsMarginFloor is PM-3 section 3's spectral/unit identification, not a
consequence of metadata counting. It includes the floor in the unit. It does
not select the other records' W/R or change their correction law. In v2 the
muon keeps v1's held-radius argument lowerRecord (216); removing a separate
bill does not prove a new physical viable radius of 215.
-/
noncomputable section
namespace PMFermionConstants.UnitSubsumption
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values SupportDimension CorrectionsII BoundaryCredits

/-- [Named accounting identification] Coordinates suffice for existence;
zero configuration keeps the unit as its sole coordinate. -/
def ConfigurationImpliesExistence (unitBill : ℕ → ℝ) : Prop :=
 unitBill 0=1 ∧ ∀ count,0<count → unitBill count=0

def unitBillV2 (count : ℕ) : ℝ := if count=0 then 1 else 0

theorem unit_bill_contract : ConfigurationImpliesExistence unitBillV2 := by
 refine ⟨by simp [unitBillV2],?_⟩
 intro n hn
 simp [unitBillV2,show n≠0 by omega]

theorem configured_has_no_separate_unit {bill : ℕ → ℝ}
 (h : ConfigurationImpliesExistence bill) {n : ℕ} (hn : 0<n) : bill n=0 := h.2 n hn

theorem v1_separate_unit : lowerRecord-(sigma:ℝ)*Delta=1 ∧
 upperRecord-((sigma:ℝ)*Delta+(chi:ℝ)*Delta^2)=1 ∧
 colourProvision 1-(D:ℝ)*Delta=0 := by
 unfold lowerRecord upperRecord
 refine ⟨by ring,by ring,?_⟩
 rw [colour_provisions.2.1]
 ring

theorem configured_rows_unit_bill {bill : ℕ → ℝ} (h : ConfigurationImpliesExistence bill) :
 bill sigma=0 ∧ bill D=0 ∧ bill 0=1 :=
 ⟨h.2 _ (by norm_num [sigma_eq]),h.2 _ (by norm_num [D_eq]),h.1⟩

/-- An added Unit factor adds no distinct state. Its physical readout is named. -/
theorem existence_factor_no_states (X : Type*) [Fintype X] :
 Fintype.card (X × Unit)=Fintype.card X := by simp

theorem duplicate_bill_costs_margin {B spent : ℝ} (h : spent<B) {N : ℕ} (hn : 0<N) :
 (B-spent)/(N+1)<(B-spent)/N := PMConstants.PersistenceClosures.repeat_lowers_margin h N hn

theorem topology_not_configuration : boundaries.Nonempty ∧
 boundaries∩configurations=∅ ∧ unitBillV2 (boundaries∩configurations).card=1 := by
 have h : boundaries∩configurations=∅ := by decide +kernel
 refine ⟨by decide +kernel,h,?_⟩
 simp [h,unitBillV2]

/-- [Named unit/spectral identification] The unit already contains the floor;
no second correction is billed on this same electron record. -/
def ElectronIsMarginFloor (unit extra : ℝ) : Prop := unit=1 ∧ extra=0

def electronTotal_v2 : ℝ := 1

theorem electron_floor_total {unit extra : ℝ} (h : ElectronIsMarginFloor unit extra) :
 unit+extra=electronTotal_v2 := by simp [h.1,h.2,electronTotal_v2]

theorem extra_margin_double_bills : 1+margin 1≠electronTotal_v2 := by
 have hm := margin_positive (by norm_num : (0:ℝ)<1)
 unfold electronTotal_v2
 linarith

/-- A uniform relative bound, valid for all admitted non-electron rows whose
mass is at least 131 events. The physical radius law is still named. -/
theorem margin_relative {P M : ℝ} (hP : 1≤P) (hM : 131≤M) :
 0<margin P ∧ margin P<(0.000001:ℝ)*M := by
 have h := margin_bound hP
 refine ⟨h.1,?_⟩
 have hm : margin P<(0.00013:ℝ) := h.2.1.trans_lt h.2.2
 have hc : (0.00013:ℝ)<(0.000001:ℝ)*M := by norm_num at *; linarith
 exact hm.trans hc

end PMFermionConstants.UnitSubsumption
