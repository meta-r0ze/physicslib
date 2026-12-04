import PMFermionConstants.BoundaryConvention

/-!
# Locked exact-rational enclosures before the official comparison

Endpoint grids are fixed outward rational rounding: 1e-8 for the low rows,
1e-4 for the budget row (limited by the existing VEV/sqrt certificates).
They are certificate precision, not physical uncertainty or fitted intervals.
Only colour Protocol remains a structural choice; finite survival and top
loss have the explicitly bounded errors proved in BoundaryRates/BoundaryTop.
-/
noncomputable section
namespace PMFermionConstants.BoundaryConvention
open PMElementaryParticles
open PMSubstrate PMSubstrate.E8Values SectorCurrency CorrectionsII BoundaryCredits BoundaryClosures

theorem prediction_factor (x : ℝ) : prediction x=x*((7998:ℝ)/7999) := by
 unfold prediction
 change x/normalizer=_
 rw [normalizer_exact]
 ring

theorem margin_exact (P : ℝ) : margin P=(1:ℝ)/(7998*P) := by
 have hc := margin_constant
 simp only [margin_formula,div_one] at hc
 rw [margin_formula,hc,div_div]

theorem toll_monotone {a b : ℝ} (_ha : 0≤a) (hab : a≤b) (hb : b<1) (L : ℕ) :
 toll L a≤toll L b := by
 have hda : 0<1-a := by linarith
 have hdb : 0<1-b := by linarith
 rw [toll_formula,toll_formula]
 apply (div_le_div_iff₀ hda hdb).2
 nlinarith [mul_nonneg (Nat.cast_nonneg L) (sub_nonneg.2 hab)]

theorem toll_cert (L : ℕ) :
 toll L (0.007297352562:ℝ)≤toll L causalCoupling ∧
 toll L causalCoupling≤toll L (0.007297352563:ℝ) := by
 have ha := PMConstants.CertifiedConstants.alpha_bounds
 exact ⟨toll_monotone (by norm_num) ha.1.le causalCoupling_bounds.2 L,
   toll_monotone causalCoupling_bounds.1.le ha.2.le (by norm_num) L⟩

/-- The ONLY new numeric values exported through EP.Values. -/
def tierLadderBounds : IncludedRow → ℚ × ℚ
 | .e => (1.00000000, 1.00000000)
 | .mu => (210.86879771, 210.86879772)
 | .tau => (3902.13878971, 3902.13878972)
 | .strange => (169.86507016, 173.00627048)
 | .bottom => (7435.20227224, 7438.34348955)
 | .top => (340669.6039, 340669.6040)

lemma pi_cert : (3.14159265358979323846:ℝ)<Real.pi ∧ Real.pi<(3.14159265358979323847:ℝ) :=
 ⟨Real.pi_gt_d20,Real.pi_lt_d20⟩

theorem locked_muon : ((tierLadderBounds .mu).1:ℝ)≤muon ∧ muon≤((tierLadderBounds .mu).2:ℝ) := by
 have ht := toll_cert 5
 have hp := pi_cert
 norm_num [toll_formula] at ht
 norm_num [tierLadderBounds,muon,prediction_factor,muTotal,lowerRecord,margin_exact,toll_formula,sigma_eq,Delta_eq] at *
 constructor <;> linarith [ht.1,ht.2,hp.1,hp.2]

theorem locked_tau : ((tierLadderBounds .tau).1:ℝ)≤tau ∧ tau≤((tierLadderBounds .tau).2:ℝ) := by
 have ht := toll_cert 7
 have hp := pi_cert
 norm_num [toll_formula] at ht
 norm_num [tierLadderBounds,tau,prediction_factor,tauTotal,tauCapacity,keptPath,isolatedProtocol,
   upperRecord,margin_exact,toll_formula,sigma_eq,chi_eq,Delta_eq] at *
 constructor <;> linarith [ht.1,ht.2,hp.1,hp.2]

lemma colour_formula_one (g : ℝ) : colourEndpoint 1 g=
 ((172:ℝ)/(171/172)+toll 3 causalCoupling-g+1/(7998*172))*(7998/7999) := by
 norm_num [colourEndpoint,prediction_factor,colourProvision,colourToll,sigma_eq,chi_eq,D_eq,Delta_eq,margin_exact]

lemma colour_formula_two (g : ℝ) : colourEndpoint 2 g=
 ((7396:ℝ)/(171/172)+toll 3 causalCoupling-g+1/(7998*7396))*(7998/7999) := by
 norm_num [colourEndpoint,prediction_factor,colourProvision,colourToll,sigma_eq,chi_eq,D_eq,Delta_eq,margin_exact]

theorem locked_strange : ((tierLadderBounds .strange).1:ℝ)≤strangeLo ∧ strangeHi≤((tierLadderBounds .strange).2:ℝ) := by
 have ht := toll_cert 3
 have hp := pi_cert
 norm_num [toll_formula] at ht
 norm_num [tierLadderBounds,strangeLo,strangeHi,colour_formula_one,prediction_factor,
   retentionError,colourProvision,toll_formula,D_eq,Delta_eq,RM_eq,overhead_eq] at *
 constructor <;> linarith [ht.1,ht.2,hp.1,hp.2]

theorem locked_bottom : ((tierLadderBounds .bottom).1:ℝ)≤bottomLo ∧ bottomHi≤((tierLadderBounds .bottom).2:ℝ) := by
 have ht := toll_cert 3
 have hp := pi_cert
 norm_num [toll_formula] at ht
 norm_num [tierLadderBounds,bottomLo,bottomHi,colour_formula_two,prediction_factor,
   retentionError,colourProvision,toll_formula,D_eq,Delta_eq,RM_eq,overhead_eq] at *
 constructor <;> linarith [ht.1,ht.2,hp.1,hp.2]

theorem locked_top : ((tierLadderBounds .top).1:ℝ)≤topLo ∧ topHi≤((tierLadderBounds .top).2:ℝ) := by
 have hv := PMConstants.JointConstants.vev_ratio_bounds
 have hs := PMConstants.JointConstants.sqrt_two_bounds
 have hsp : 0<Real.sqrt (2:ℝ) := by positivity
 have hbL : (481839.81165:ℝ)/1.4142135624<Corrections.linkBudget := by
   apply (lt_div_iff₀ hsp).2
   nlinarith [hv.1,hs.2]
 have hbU : Corrections.linkBudget<(481839.81166:ℝ)/1.4142135623 := by
   apply (div_lt_iff₀ hsp).2
   nlinarith [hv.2,hs.1]
 have ht := BoundaryClosures.top_loss_tiny
 constructor
 · norm_num [tierLadderBounds,topLo,prediction_factor]
   nlinarith [hbL,ht]
 · norm_num [tierLadderBounds,topHi,prediction_factor]
   nlinarith [hbU]

theorem locked_enclosure (r : IncludedRow) :
 ((tierLadderBounds r).1:ℝ)≤lower r ∧ upper r≤((tierLadderBounds r).2:ℝ) := by
 cases r
 · norm_num [tierLadderBounds,lower,upper]
 · exact locked_muon
 · exact locked_tau
 · exact locked_strange
 · exact locked_bottom
 · exact locked_top

theorem colour_mass_range : strangeHi<7500 ∧ bottomHi<7500 := by
 have hs := locked_strange.2
 have hb := locked_bottom.2
 norm_num [tierLadderBounds] at hs hb
 exact ⟨hs.trans_lt (by norm_num),hb.trans_lt (by norm_num)⟩

/-- Per-row physical admissions are locked metadata, not new numerical inputs. -/
def tierLadderPremises (r : IncludedRow) : List String :=
 ["TierLadder/localization; family map; event/electron calibration",
  "SingleExecution and NoNestedFunder; minimal paid-service Governor reading",
  "BoundaryReferenceShared; structural Protocol pricing and ownership",
  "MarginQuantum/MarginRadius; refresh clock and vacuum correction price",
  "six-role execution scope, disjoint ownership and separate Toll funding"] ++
 match r with
 | .e | .mu | .tau => ["isolated spherical boundary; CompleteLegActivation"]
 | .strange | .bottom => ["WireLabelsAreConfiguration; complete position-wire activation",
     "ThreeBodyWeakBound, Gamma>=0, m<=7500; RefreshRetention",
     "colour Protocol in [0,pi]; no P3; payload/currency identification"]
 | .top => ["unit incident load; retained-Margin reserve; admissible interface and MassConsistency",
     "TwoBodyWeakWidth at ACTUAL mass; Gamma>=0; reference refresh/currency",
     "saturated total booking; all corrections already allocated inside the total"]

end PMFermionConstants.BoundaryConvention
