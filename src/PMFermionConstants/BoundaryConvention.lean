import PMFermionConstants.BoundaryTop

/-!
# Locked conditional Tier Ladder convention

No measured input or declared fermion ledger appears here. Every formula is
fixed before the official comparison. The physical admissions are listed in
BoundaryClosures/BoundaryRates/BoundaryTop, plus the earlier localization,
reference sharing, structural Protocol, Margin and common unit calibration.
Same-payer execution uses U, not U+L. Governor is zero only for the identified
minimal paid-service restriction, not arbitrary feedback expenditure.

Colour reference payload is the eta endpoint with a certified finite survival
error. Its ONLY open structural phase choice is [0,pi]; wire-map/complete
activation gives three legs. These are conditional rates/support admissions,
not an observable free-quark construction. d/u kernels and charm are excluded.
The top is a total budget readout with loss <1e-100, under the actual-mass
bootstrap theorem. No second copy of its corrections is added.
-/
noncomputable section
namespace PMFermionConstants.BoundaryConvention
open PMElementaryParticles
open PMSubstrate PMSubstrate.E8Values SectorCurrency CorrectionsII BoundaryCredits BoundaryClosures

def normalizer : ℝ := electronTotal

theorem normalizer_exact : normalizer=(7999:ℝ)/7998 := by
 rw [normalizer,electronTotal,margin_constant]
 norm_num

def muon : ℝ := prediction muTotal

def tau : ℝ := prediction (tauTotal .samePayer)

def colourEndpoint (n : Fin 3) (protocol : ℝ) : ℝ :=
 prediction (colourProvision n/PMSubstrate.E8Values.overhead+colourToll-protocol+margin (colourProvision n))

def strangeLo : ℝ := colourEndpoint 1 Real.pi-prediction (retentionError (colourProvision 1))
def strangeHi : ℝ := colourEndpoint 1 0

def bottomLo : ℝ := colourEndpoint 2 Real.pi-prediction (retentionError (colourProvision 2))
def bottomHi : ℝ := colourEndpoint 2 0

def topLo : ℝ := prediction (Corrections.linkBudget-(BoundaryClosures.topLoss:ℝ))
def topHi : ℝ := prediction Corrections.linkBudget

/-- Coverage of the finite survival error, without setting w=1 exactly. -/
theorem colour_account_bounds (n : Fin 3) {w g : ℝ} (hw : 0≤w) (hw1 : w≤1)
 (he : 1-w≤(0.0000004:ℝ)) (hg : 0≤g) (hgpi : g≤Real.pi) :
 colourEndpoint n Real.pi-prediction (retentionError (colourProvision n))≤
 prediction (colourProvision n/retainedPayload w+colourToll-g+margin (colourProvision n)) ∧
 prediction (colourProvision n/retainedPayload w+colourToll-g+margin (colourProvision n))≤colourEndpoint n 0 := by
 have hp := (colour_provision_positive n).le
 have h := payload_error hp hw hw1 he
 have hl : colourProvision n/PMSubstrate.E8Values.overhead+colourToll-Real.pi+margin (colourProvision n)-retentionError (colourProvision n)≤
   colourProvision n/retainedPayload w+colourToll-g+margin (colourProvision n) := by linarith [h.1]
 have hh : colourProvision n/retainedPayload w+colourToll-g+margin (colourProvision n)≤
   colourProvision n/PMSubstrate.E8Values.overhead+colourToll-0+margin (colourProvision n) := by linarith [h.2]
 constructor
 · simpa only [colourEndpoint,prediction,sub_div] using div_le_div_of_nonneg_right hl electron_total_positive.le
 · exact div_le_div_of_nonneg_right hh electron_total_positive.le

/-- The upper bound uses retention<=1 and Protocol>=0 only, so the weak-rate
mass range can be checked without assuming the small-width result first. -/
theorem colour_account_upper (n : Fin 3) {w g : ℝ} (hw : 0≤w) (hw1 : w≤1) (hg : 0≤g) :
 prediction (colourProvision n/retainedPayload w+colourToll-g+margin (colourProvision n))≤colourEndpoint n 0 := by
 have h := retained_cost_monotone (colour_provision_positive n).le hw hw1 (show (1:ℝ)≤1 by norm_num)
 rw [retained_payload_full] at h
 apply div_le_div_of_nonneg_right _ electron_total_positive.le
 change colourProvision n/retainedPayload w+colourToll-g+margin (colourProvision n)≤
   colourProvision n/PMSubstrate.E8Values.overhead+colourToll-0+margin (colourProvision n)
 linarith

/-- Exact rows, apart from certified numerical enclosure and the explicitly
bounded finite-retention/top-loss effects. No additional interval is fitted. -/
def lower : IncludedRow → ℝ
 | .e => 1 | .mu => muon | .tau => tau
 | .strange => strangeLo | .bottom => bottomLo | .top => topLo

def upper : IncludedRow → ℝ
 | .e => 1 | .mu => muon | .tau => tau
 | .strange => strangeHi | .bottom => bottomHi | .top => topHi

end PMFermionConstants.BoundaryConvention
