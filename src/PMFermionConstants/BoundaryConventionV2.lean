import PMFermionConstants.TierTwoGap

/-!
# v2 convention, superseding v1 without altering it

The unit is the admitted electron Margin floor. Configuration existence is
not billed a second time. Owned-boundary Toll and holonomy belong to C from
configuration restoration, independent of a held spacetime cone's dimension.
The v2 boundary Protocol includes P1 only under BoundaryHolonomyOwnsPath;
scalar holonomy and System-5 ownership alone do not prove that overlap.

Muon Margin retains v1's held-radius argument 216. The floor interpretation
alone does not choose a new W/R or radius. Colour and budget formulas are
exactly v1's RAW formulas; only the common normalization changes. No boundary
term is added to colour. This v2 convention gives no tau value: the old tier-two layer was the
reassigned defect-boundary family. The tau row is built from C's carried
subsystem instead (`MassHop.tau_leading_count`, `Localization.carried_suppression`).
The correction's provenance includes knowledge of the v1 comparison; no claim
of blind discovery is made. No measured input is used here.
-/
noncomputable section
namespace PMFermionConstants.BoundaryConventionV2
open PMElementaryParticles
open PMSubstrate PMSubstrate.E8Values CorrectionsII BoundaryCredits BoundaryClosures
open UnitSubsumption

abbrev Row := IncludedRow

def muon : ℝ := (sigma:ℝ)*Delta-(chi:ℝ)-Real.pi*(chi:ℝ)+
 toll (sigma+chi) causalCoupling+margin lowerRecord

def scale (q : ℚ) : ℚ := q*7999/7998

theorem prediction_cancel (x : ℝ) : prediction x*BoundaryConvention.normalizer=x := by
 change x/electronTotal*electronTotal=x
 exact div_mul_cancel₀ _ electron_total_positive.ne'

theorem scale_cast (q : ℚ) : ((scale q):ℝ)=(q:ℝ)*BoundaryConvention.normalizer := by
 rw [BoundaryConvention.normalizer_exact]
 unfold scale
 push_cast
 ring

def modelBounds : Row → Option (ℝ × ℝ)
 | .e => some (electronTotal_v2,electronTotal_v2)
 | .mu => some (muon,muon)
 | .tau => none
 | .strange => some (BoundaryConvention.strangeLo*BoundaryConvention.normalizer,
     BoundaryConvention.strangeHi*BoundaryConvention.normalizer)
 | .bottom => some (BoundaryConvention.bottomLo*BoundaryConvention.normalizer,
     BoundaryConvention.bottomHi*BoundaryConvention.normalizer)
 | .top => some (BoundaryConvention.topLo*BoundaryConvention.normalizer,
     BoundaryConvention.topHi*BoundaryConvention.normalizer)

theorem raw_colour (n : Fin 3) (g : ℝ) :
 BoundaryConvention.colourEndpoint n g*BoundaryConvention.normalizer=
 colourProvision n/overhead+colourToll-g+margin (colourProvision n) :=
 prediction_cancel _

theorem raw_top :
 BoundaryConvention.topLo*BoundaryConvention.normalizer=Corrections.linkBudget-(topLoss:ℝ) ∧
 BoundaryConvention.topHi*BoundaryConvention.normalizer=Corrections.linkBudget :=
 ⟨prediction_cancel _,prediction_cancel _⟩

theorem muon_change_from_raw_v1 :
 muon-BoundaryConvention.muon*BoundaryConvention.normalizer=
 -1-(Real.pi*(chi:ℝ)-Real.pi)+
 (toll (sigma+chi) causalCoupling-toll sigma causalCoupling) := by
 rw [show BoundaryConvention.muon*BoundaryConvention.normalizer=muTotal from prediction_cancel _]
 unfold muon muTotal lowerRecord
 norm_num [chi_eq]
 ring

theorem muon_interface_account : muon=(sigma:ℝ)*Delta-
 BoundaryInterface.boundaryMap true 1-BoundaryInterface.boundaryProtocol true 1+
 toll (BoundaryInterface.interfaceSupport true 1).card causalCoupling+margin lowerRecord := by
 rw [(BoundaryInterface.boundary_once (by norm_num : 1≤(1:ℕ))).1,
   (BoundaryInterface.boundary_once (by norm_num : 1≤(1:ℕ))).2,
   (BoundaryInterface.interface_leg_count (by norm_num : 1≤(1:ℕ))).2.1]
 rfl

theorem tau_excluded : modelBounds .tau=none := rfl

end PMFermionConstants.BoundaryConventionV2
