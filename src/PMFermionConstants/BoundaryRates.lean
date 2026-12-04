import PMFermionConstants.BoundaryClosures
import PMElementaryParticles.MuonRate

/-!
# Named weak-width closure and a certified full-payload error

ThreeBodyWeakBound is a rate-law admission: at most nine contact weak channels,
with the existing MuonRate normalization and PM event-unit Fermi coefficient.
It does not assert that a coloured carrier is an asymptotic observable state.
All scalar inputs are PM-derived. No reference mass or lifetime is imported.
Full eta payload is used only with the proved finite-retention error, not an
exact equality w=1 for a positive rate.
-/
noncomputable section
namespace PMFermionConstants.BoundaryClosures
open PMElementaryParticles
open PMSubstrate PMSubstrate.E8Values SectorCurrency CorrectionsII
open PMConstants PMConstants.ElectroweakE8

def weakFermi : ℝ := fermi causalCoupling 1

def threeBodyBound (m : ℝ) : ℝ := 9*weakFermi^2*m^5/(192*Real.pi^3)

/-- [Named rate law] Nine-channel upper bound in event units, contact weak
form, for the stated low-mass record. No rates are assigned by its name alone. -/
def ThreeBodyWeakBound (Gamma m : ℝ) : Prop := 0≤Gamma ∧ Gamma≤threeBodyBound m

theorem fermi_upper : 0<weakFermi ∧ weakFermi<(0.0000000000031:ℝ) := by
 have hv := PMConstants.JointConstants.vev_ratio_bounds
 have hs := PMConstants.JointConstants.sqrt_two_bounds
 have hsp : 0<Real.sqrt (2:ℝ) := by positivity
 have hvp := ratio_pos causalCoupling_bounds.1
 constructor
 · unfold weakFermi fermi vev; positivity
 · unfold weakFermi fermi vev
   simp only [mul_one]
   apply (div_lt_iff₀ (mul_pos hsp (sq_pos_of_pos hvp))).2
   have hv2 : (481839:ℝ)^2<(vevRatio causalCoupling)^2 := by nlinarith
   have hprod := PMConstants.JointConstants.product_bounds (by norm_num : (0:ℝ)<1.4142)
     (by norm_num : (0:ℝ)<481839^2)
     (show (1.4142:ℝ)<Real.sqrt 2 ∧ Real.sqrt 2<1.4143 by constructor <;> linarith [hs.1,hs.2])
     (show (481839:ℝ)^2<(vevRatio causalCoupling)^2 ∧ (vevRatio causalCoupling)^2<481840^2 by constructor <;> nlinarith)
   nlinarith [hprod.1]

theorem weak_width_small {m Gamma : ℝ} (hm : 0≤m) (hm7 : m≤7500)
 (law : ThreeBodyWeakBound Gamma m) : Gamma≤(0.0000004:ℝ) := by
 have hp : (0:ℝ)<Real.pi := Real.pi_pos
 have hg := fermi_upper
 have hnum : 9*weakFermi^2*m^5≤9*(0.0000000000031:ℝ)^2*7500^5 := by
   gcongr <;> nlinarith [hg.1,hg.2]
 have hden : (192:ℝ)*3^3≤192*Real.pi^3 :=
   mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) Real.pi_gt_three.le 3) (by norm_num)
 have hb : threeBodyBound m≤9*(0.0000000000031:ℝ)^2*7500^5/(192*3^3) := by
   unfold threeBodyBound
   exact div_le_div₀ (by positivity) hnum (by norm_num) hden
 have hn : 9*(0.0000000000031:ℝ)^2*7500^5/(192*3^3)≤(0.0000004:ℝ) := by norm_num
 exact law.2.trans (hb.trans hn)

theorem weak_retention_error {m Gamma w : ℝ} (hm : 0≤m) (hm7 : m≤7500)
 (law : ThreeBodyWeakBound Gamma m) (hw : Corrections.RefreshRetention w Gamma) :
 0<w ∧ w≤1 ∧ Real.exp (-(0.0000004:ℝ))≤w ∧ 1-w≤(0.0000004:ℝ) := by
 have hs := Corrections.retention_bounds hw law.1
 have hb := Corrections.weak_only_retention hw (weak_width_small hm hm7 law)
 have he := Real.add_one_le_exp (-(0.0000004:ℝ))
 exact ⟨hs.1,hs.2,hb,by linarith⟩

def retentionError (P : ℝ) : ℝ := P*(0.0000004:ℝ)/((RM:ℝ)*PMSubstrate.E8Values.overhead^2)

theorem payload_error {P w : ℝ} (hP : 0≤P) (hw : 0≤w) (hw1 : w≤1)
 (hsmall : 1-w≤(0.0000004:ℝ)) :
 P/PMSubstrate.E8Values.overhead-retentionError P≤P/retainedPayload w ∧
 P/retainedPayload w≤P/PMSubstrate.E8Values.overhead := by
 have hf := retained_payload_bounds hw hw1
 have he : (0:ℝ)<PMSubstrate.E8Values.overhead := by norm_num [overhead_eq]
 have hRM : (0:ℝ)<RM := by norm_num [RM_eq]
 have hfw : PMSubstrate.E8Values.overhead≤retainedPayload w := by
   have h := retained_payload_antitone hw1
   rw [retained_payload_full] at h
   exact h
 have hhi := retained_cost_monotone hP hw hw1 (show (1:ℝ)≤1 by norm_num)
 rw [retained_payload_full] at hhi
 have hid : P/PMSubstrate.E8Values.overhead-P/retainedPayload w=
   P*(1-w)/((RM:ℝ)*PMSubstrate.E8Values.overhead*retainedPayload w) := by
   norm_num [retainedPayload,overhead_eq,RM_eq] at *
   field_simp
   field_simp [show (172:ℝ)-w≠0 by linarith]
   ring
 have hn : 0≤P*(1-w) := mul_nonneg hP (by linarith)
 have hd : (RM:ℝ)*PMSubstrate.E8Values.overhead^2≤
   (RM:ℝ)*PMSubstrate.E8Values.overhead*retainedPayload w := by nlinarith [mul_le_mul_of_nonneg_left hfw (mul_pos hRM he).le]
 have hq := div_le_div_of_nonneg_left hn (by positivity : (0:ℝ)<(RM:ℝ)*PMSubstrate.E8Values.overhead^2) hd
 have hnum := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall hP)
   (by positivity : (0:ℝ)≤(RM:ℝ)*PMSubstrate.E8Values.overhead^2)
 have hb : P/PMSubstrate.E8Values.overhead-P/retainedPayload w≤retentionError P := by
   rw [hid]
   exact hq.trans hnum
 exact ⟨by linarith,hhi⟩

end PMFermionConstants.BoundaryClosures
