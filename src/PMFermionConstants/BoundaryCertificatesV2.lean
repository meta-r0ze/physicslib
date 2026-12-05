import PMFermionConstants.BoundaryConventionV2

/-!
# v2 certified bounds and row-specific admissions

New exports only; v1 values, modules and premises remain permanent. Rescaling
colour/budget certificates is exact rational arithmetic, not a new fit or
mass law. The muon certificate is proved from PM alpha/pi bounds. Tau is None,
never a numerical placeholder. New premises supplement the still-named
physical scope, family/unit, ownership, Margin and colour/top rate contracts.
-/
noncomputable section
namespace PMFermionConstants.BoundaryConventionV2
open PMElementaryParticles
open PMSubstrate PMSubstrate.E8Values CorrectionsII BoundaryCredits BoundaryClosures

def tierLadderBoundsV2 : Row → Option (ℚ × ℚ)
 | .e => some (1,1)
 | .mu => some (206.76827223,206.76827224)
 | .tau => none
 | r => some (scale (BoundaryConvention.tierLadderBounds r).1,
              scale (BoundaryConvention.tierLadderBounds r).2)

theorem locked_muon : (206.76827223:ℝ)≤muon ∧ muon≤(206.76827224:ℝ) := by
 have ht := BoundaryConvention.toll_cert 7
 have hp := BoundaryConvention.pi_cert
 norm_num [toll_formula] at ht
 norm_num [muon,BoundaryConvention.margin_exact,lowerRecord,toll_formula,sigma_eq,chi_eq,Delta_eq] at *
 constructor <;> linarith [ht.1,ht.2,hp.1,hp.2]

theorem rescaled_enclosure (r : Row) :
 ((scale (BoundaryConvention.tierLadderBounds r).1):ℝ)≤
 BoundaryConvention.lower r*BoundaryConvention.normalizer ∧
 BoundaryConvention.upper r*BoundaryConvention.normalizer≤
 ((scale (BoundaryConvention.tierLadderBounds r).2):ℝ) := by
 have h := BoundaryConvention.locked_enclosure r
 have hn : 0≤BoundaryConvention.normalizer := by rw [BoundaryConvention.normalizer_exact]; positivity
 rw [scale_cast,scale_cast]
 exact ⟨mul_le_mul_of_nonneg_right h.1 hn,mul_le_mul_of_nonneg_right h.2 hn⟩

theorem locked_enclosure (r : Row) :
 match tierLadderBoundsV2 r,modelBounds r with
 | none,none => True
 | some q,some m => (q.1:ℝ)≤m.1 ∧ m.2≤(q.2:ℝ)
 | _,_ => False := by
 cases r
 · norm_num [tierLadderBoundsV2,modelBounds,UnitSubsumption.electronTotal_v2]
 · exact locked_muon
 · trivial
 · exact rescaled_enclosure .strange
 · exact rescaled_enclosure .bottom
 · exact rescaled_enclosure .top

theorem non_electron_margin_small {P M : ℝ} (hP : 1≤P) (hM : 131≤M) :
 margin P<(0.000001:ℝ)*M := (UnitSubsumption.margin_relative hP hM).2

theorem included_mass_floor (r : Row) (he : r≠.e) (ht : r≠.tau) :
 match modelBounds r with | none => False | some m => (131:ℝ)≤m.1 := by
 cases r
 · contradiction
 · change (131:ℝ)≤muon
   linarith [locked_muon.1]
 · contradiction
 · have h := (rescaled_enclosure .strange).1
   norm_num [BoundaryConvention.tierLadderBounds,BoundaryConvention.lower,scale] at h
   change (131:ℝ)≤BoundaryConvention.strangeLo*BoundaryConvention.normalizer
   linarith
 · have h := (rescaled_enclosure .bottom).1
   norm_num [BoundaryConvention.tierLadderBounds,BoundaryConvention.lower,scale] at h
   change (131:ℝ)≤BoundaryConvention.bottomLo*BoundaryConvention.normalizer
   linarith
 · have h := (rescaled_enclosure .top).1
   norm_num [BoundaryConvention.tierLadderBounds,BoundaryConvention.lower,scale] at h
   change (131:ℝ)≤BoundaryConvention.topLo*BoundaryConvention.normalizer
   linarith

/-- Physical admissions, not globally asserted or inferred from a comparison. -/
def tierLadderPremisesV2 (r : Row) : List String :=
 ["v2: physical family/unit and six-role minimal-service price reading",
  "ConfigurationImpliesExistence; ElectronIsMarginFloor",
  "old non-electron Margin law, radius and refresh/currency contracts unchanged"] ++
 match r with
 | .e => ["unit is the complete floor; no extra Margin or boundary execution"]
 | .mu => ["TierLadder held line; occupied sigma regulation; isolation and spherical boundary",
   "BoundaryStabilizedByInterface; complete interface leg activation",
   "GaussBonnet; degree-one configuration-boundary cover; SpinHalfHolonomy per refresh",
   "DynamicalPricing/baseline; BoundaryHolonomyOwnsPath (overlap not derived)",
   "BoundaryReferenceShared once; node leg price and disjoint C ownership",
   "held-radius argument lowerRecord retained; radius = held provision (CorrectionsII.margin_radius_selected)"]
 | .tau => ["EXCLUDED: no derived A-side tier-two leading provision"]
 | .strange | .bottom => ["v1 colour execution/rate/wire/payload and Protocol contracts retained",
   "no owned-boundary contribution; three position-wire legs; Protocol in [0,pi]",
   "ThreeBodyWeakBound and survival error; raw mass below 7500"]
 | .top => ["v1 actual-mass rate/reserve/load bootstrap; saturated total; separate Toll funding"]

def tierLadderChangesV2 (r : Row) : String := match r with
 | .e => "Margin floor already in unit; v2 normalization is 1"
 | .mu => "separate unit removed; C boundary Toll 7 and holonomy pi*chi from tier 1"
 | .tau => "v2 excluded: leading term underived after boundary reassignment"
 | .strange | .bottom => "same raw colour formula, retention/Protocol interval; normalization only"
 | .top => "same total budget and tiny loss; normalization only"

end PMFermionConstants.BoundaryConventionV2
