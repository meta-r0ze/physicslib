import PMConstants.GaugeSpectrum
import PMConstants.JointConstants
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Named two-body weak width in the event currency

TwoBodyWeakWidth is a supplied tree-level rate law for a fermion decaying to
a MASSLESS daughter fermion and a vector of mass M. Vertex normalization,
channel multiplicity, radiative corrections and physical state admission
are not inferred. Inputs are only the existing PM allocation formulas at
unit mass: fermi(alpha,1), wMassSquared(alpha,1), vevRatio(alpha)/sqrt(2).

All decimal certificate endpoints are rational PM bounds, not measured data.
The massless-daughter bounds below are kernel proofs. As a diagnostic only,
using the usual massive-daughter Kallen factor with daughter D*Delta^2/eta
would reduce the budget width by about 0.1674%, below 0.2%. That comparison
requires a DIFFERENT named massive-daughter rate law and is not proved by
TwoBodyWeakWidth; it is not used in any retention theorem.
-/
noncomputable section
namespace PMFermionConstants.Corrections
open PMSubstrate PMConstants PMConstants.ElectroweakE8

abbrev alpha : ℝ := causalCoupling
abbrev vectorMass : ℝ := Real.sqrt (GaugeSpectrum.wMassSquared alpha 1)
/-- Canonical unsuppressed-link budget in event units, for any coupling. -/
abbrev linkScale (a : ℝ) : ℝ := vevRatio a/Real.sqrt 2
abbrev linkBudget : ℝ := linkScale alpha

def weakWidth (m : ℝ) : ℝ :=
 fermi alpha 1*m^3/(8*Real.pi*Real.sqrt 2)*
 (1-vectorMass^2/m^2)^2*(1+2*vectorMass^2/m^2)

/-- [Named rate law] One admitted massless-daughter weak channel above its
vector threshold. No rate is assigned below threshold by this contract. -/
def TwoBodyWeakWidth (Gamma : ℝ → ℝ) : Prop :=
 ∀ m,vectorMass<m → Gamma m=weakWidth m

/-- [Additional named rate law, diagnostic only] Massive-daughter Kallen
phase space with the same single-channel normalization. Not used below. -/
def MassiveDaughterWeakWidth (rate : ℝ → ℝ → ℝ) : Prop :=
 ∀ m d,0≤d → vectorMass+d<m →
 let r := vectorMass^2/m^2
 let z := d^2/m^2
 rate m d=fermi alpha 1*m^3/(8*Real.pi*Real.sqrt 2)*
   Real.sqrt ((1-r-z)^2-4*r*z)*((1-z)^2+(1+z)*r-2*r^2)

def widthProfile (M m : ℝ) : ℝ := m^3-3*M^4/m+2*M^6/m^3

theorem profile_derivative {M m : ℝ} (hm : m≠0) :
 HasDerivAt (widthProfile M) (3*(m^6+M^4*m^2-2*M^6)/m^4) m := by
 have h := ((hasDerivAt_pow 3 m).sub
   ((hasDerivAt_const m (3*M^4)).div (hasDerivAt_id m) hm)).add
   ((hasDerivAt_const m (2*M^6)).div (hasDerivAt_pow 3 m) (pow_ne_zero 3 hm))
 change HasDerivAt (widthProfile M) _ m at h
 convert h using 1
 simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub]
 field_simp [hm]
 ring

theorem profile_derivative_pos {M m : ℝ} (hM : 0≤M) (hm : M<m) :
 0<3*(m^6+M^4*m^2-2*M^6)/m^4 := by
 have hp : 0<m := hM.trans_lt hm
 have hs : 0<m^2-M^2 := by nlinarith
 have he : m^6+M^4*m^2-2*M^6=(m^2-M^2)*(m^4+m^2*M^2+2*M^4) := by ring
 rw [he]
 positivity

theorem profile_strictMono {M : ℝ} (hM : 0≤M) : StrictMonoOn (widthProfile M) (Set.Ioi M) := by
 apply strictMonoOn_of_deriv_pos (convex_Ioi M)
 · intro x hx
   exact (profile_derivative (ne_of_gt (hM.trans_lt hx))).continuousAt.continuousWithinAt
 · intro x hx
   have hx' : M<x := by simpa using hx
   rw [(profile_derivative (ne_of_gt (hM.trans_lt hx'))).deriv]
   exact profile_derivative_pos hM hx'

lemma width_coefficient : fermi alpha 1/(8*Real.pi*Real.sqrt 2)=1/(16*Real.pi*(vevRatio alpha)^2) := by
 have hv := ratio_pos causalCoupling_bounds.1
 have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
 have hsp : Real.sqrt (2:ℝ)≠0 := by positivity
 unfold fermi vev
 simp only [mul_one]
 field_simp
 nlinarith

theorem width_profile {m : ℝ} (hm : m≠0) :
 weakWidth m=(1/(16*Real.pi*(vevRatio alpha)^2))*widthProfile vectorMass m := by
 have hc := width_coefficient
 unfold weakWidth
 rw [mul_div_assoc,show fermi alpha 1*(m^3/(8*Real.pi*Real.sqrt 2))=
   (fermi alpha 1/(8*Real.pi*Real.sqrt 2))*m^3 by ring,hc]
 unfold widthProfile
 field_simp
 ring

theorem width_strictMono : StrictMonoOn weakWidth (Set.Ioi vectorMass) := by
 intro x hx y hy hxy
 rw [width_profile (ne_of_gt ((Real.sqrt_nonneg _).trans_lt hx)),
   width_profile (ne_of_gt ((Real.sqrt_nonneg _).trans_lt hy))]
 exact mul_lt_mul_of_pos_left (profile_strictMono (Real.sqrt_nonneg _) hx hy hxy) (by
   have hv := ratio_pos causalCoupling_bounds.1
   positivity)

lemma vector_mass_square : vectorMass^2=GaugeSpectrum.wMassSquared alpha 1 := by
 apply Real.sq_sqrt
 rcases constants_positive causalCoupling_bounds.1 (by norm_num : (0:ℝ)<1) with ⟨_,hv,_,_,hw,_,_⟩
 unfold GaugeSpectrum.wMassSquared
 positivity

/-- Broad certified event-unit enclosure, sufficient for the width thresholds. -/
theorem vector_mass_bounds : (154520:ℝ)<vectorMass ∧ vectorMass<154530 := by
 have hv := JointConstants.vev_ratio_bounds
 have ha := CertifiedConstants.alpha_bounds
 have hp : (3.14159:ℝ)<Real.pi ∧ Real.pi<3.14160 := by
   constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]
 have hv2 : (481839:ℝ)^2<(vevRatio alpha)^2 ∧ (vevRatio alpha)^2<481840^2 := by
   constructor <;> nlinarith [sq_nonneg (vevRatio alpha-481839),sq_nonneg (481840-vevRatio alpha)]
 have hpa := JointConstants.product_bounds (by norm_num) (by norm_num) hp ha
 have hprod := JointConstants.product_bounds (by norm_num) (by norm_num) hpa hv2
 have he := GaugeSpectrum.w_mass_law alpha 1
 rw [←vector_mass_square] at he
 simp only [vev,mul_one] at he
 rw [PMConstants.exact_partition_values.2.2.1] at he
 have hm := Real.sqrt_nonneg (GaugeSpectrum.wMassSquared alpha 1)
 constructor <;> nlinarith [hprod.1,hprod.2]

theorem link_budget_bounds : (340710:ℝ)<linkBudget ∧ linkBudget<340715 := by
 have hv := JointConstants.vev_ratio_bounds
 have hs := JointConstants.sqrt_two_bounds
 have hp : 0<Real.sqrt (2:ℝ) := by positivity
 constructor
 · apply (lt_div_iff₀ hp).2; nlinarith [hv.1,hs.2]
 · apply (div_lt_iff₀ hp).2; nlinarith [hv.2,hs.1]

lemma coefficient_lower :
 1/(16*(3.14160:ℝ)*481840^2)≤1/(16*Real.pi*(vevRatio alpha)^2) := by
 have hv := JointConstants.vev_ratio_bounds
 have hp := Real.pi_pos
 have hvp := ratio_pos causalCoupling_bounds.1
 apply one_div_le_one_div_of_le (by positivity)
 have hprod := JointConstants.product_bounds (by norm_num : (0:ℝ)<3)
   (by norm_num : (0:ℝ)<481839^2)
   (show (3:ℝ)<Real.pi ∧ Real.pi<3.14160 by constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20])
   (show (481839:ℝ)^2<(vevRatio alpha)^2 ∧ (vevRatio alpha)^2<481840^2 by constructor <;> nlinarith)
 linarith [hprod.2]

lemma width_lower {m lo qlo qhi : ℝ} (hm : 0<m) (hlo : 0≤lo) (hlm : lo≤m)
 (hq0 : 0≤qlo) (hq1 : qhi≤1)
 (hql : qlo≤vectorMass^2/m^2) (hqu : vectorMass^2/m^2≤qhi) :
 (1/(16*(3.14160:ℝ)*481840^2))*lo^3*(1-qhi)^2*(1+2*qlo)≤weakWidth m := by
 unfold weakWidth
 rw [show fermi alpha 1*m^3/(8*Real.pi*Real.sqrt 2)=
   (fermi alpha 1/(8*Real.pi*Real.sqrt 2))*m^3 by ring,width_coefficient]
 have hq : 0≤vectorMass^2/m^2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
 have hqhi : vectorMass^2/m^2≤1 := hqu.trans hq1
 have h1 : (1/(16*(3.14160:ℝ)*481840^2))*lo^3≤
   (1/(16*Real.pi*(vevRatio alpha)^2))*m^3 := by
   apply mul_le_mul coefficient_lower _ (by positivity) (by positivity)
   exact pow_le_pow_left₀ hlo hlm 3
 have h2 : (1-qhi)^2≤(1-vectorMass^2/m^2)^2 := by nlinarith
 have h3 : 1+2*qlo≤1+2*vectorMass^2/m^2 := by
   simpa only [mul_div_assoc,add_comm] using add_le_add_left (mul_le_mul_of_nonneg_left hql (by norm_num : (0:ℝ)≤2)) 1
 have hv := ratio_pos causalCoupling_bounds.1
 apply mul_le_mul _ h3 (by positivity) (by positivity)
 exact mul_le_mul h1 h2 (by positivity) (by positivity)

theorem threshold_width : (50:ℝ)≤weakWidth (vectorMass+20000) := by
 have hM := vector_mass_bounds
 have hm : 0<vectorMass+20000 := by linarith
 have hsq : 0<(vectorMass+20000)^2 := sq_pos_of_pos hm
 have hl : (0.78:ℝ)≤vectorMass^2/(vectorMass+20000)^2 := by
   apply (le_div_iff₀ hsq).2; nlinarith [sq_nonneg (vectorMass-154520)]
 have hu : vectorMass^2/(vectorMass+20000)^2≤(0.79:ℝ) := by
   apply (div_le_iff₀ hsq).2; nlinarith [sq_nonneg (154530-vectorMass)]
 have h := width_lower hm (by norm_num : (0:ℝ)≤174520) (by linarith) (by norm_num) (by norm_num) hl hu
 norm_num at h
 linarith

theorem budget_width : (3000:ℝ)≤weakWidth linkBudget := by
 have hM := vector_mass_bounds
 have hB := link_budget_bounds
 have hm : 0<linkBudget := by linarith
 have hs : 0<linkBudget^2 := sq_pos_of_pos hm
 have hl : (0.205:ℝ)≤vectorMass^2/linkBudget^2 := by
   apply (le_div_iff₀ hs).2; nlinarith [sq_nonneg (vectorMass-154520),sq_nonneg (340715-linkBudget)]
 have hu : vectorMass^2/linkBudget^2≤(0.206:ℝ) := by
   apply (div_le_iff₀ hs).2; nlinarith [sq_nonneg (154530-vectorMass),sq_nonneg (linkBudget-340710)]
 have h := width_lower hm (by norm_num : (0:ℝ)≤340710) (by linarith) (by norm_num) (by norm_num) hl hu
 norm_num at h
 linarith

theorem rate_above_threshold {Gamma : ℝ → ℝ} (law : TwoBodyWeakWidth Gamma)
 {m : ℝ} (hm : vectorMass+20000≤m) : (50:ℝ)≤Gamma m := by
 have ht : vectorMass<m := by linarith
 rw [law m ht]
 exact threshold_width.trans (width_strictMono.monotoneOn (show vectorMass<vectorMass+20000 by linarith) ht hm)

theorem rate_at_budget {Gamma : ℝ → ℝ} (law : TwoBodyWeakWidth Gamma) :
 (3000:ℝ)≤Gamma linkBudget := by
 have ht : vectorMass<linkBudget := by linarith [vector_mass_bounds.2,link_budget_bounds.1]
 rw [law _ ht]
 exact budget_width

end PMFermionConstants.Corrections
