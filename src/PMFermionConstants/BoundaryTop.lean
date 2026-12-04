import PMFermionConstants.BoundaryRates

/-!
# Self-consistent near-budget weak-width bound

The top record needs the named unit incident load and retained-Margin reserve
identification, admissible interface and common mode/currency reading. These
are the previous physical admissions, not measurements. Starting from Gamma>=0,
the small correction reserve already forces the actual mass above threshold.
The rate at that ACTUAL mass then gives the stronger bootstrap; Gamma(B) alone
would not. Toll is not also drawn from this tiny correction reserve: its
separate funding/ownership remains explicit, as earlier conflicts require.
-/
noncomputable section
namespace PMFermionConstants.BoundaryClosures
open PMElementaryParticles
set_option exponentiation.threshold 1024
open PMSubstrate PMSubstrate.E8Values SectorCurrency CorrectionsII Corrections

theorem exp_negative_bound (n : ℕ) : Real.exp (-(n:ℝ))≤1/(2:ℝ)^n := by
 have he : (2:ℝ)≤Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
 have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) he n
 rw [←Real.exp_nat_mul] at hp
 simp only [mul_one] at hp
 rw [Real.exp_neg]
 simpa only [one_div] using one_div_le_one_div_of_le (by positivity : (0:ℝ)<2^n) hp

theorem budget_minus_one_width : (3000:ℝ)≤weakWidth (linkBudget-1) := by
 have hM := vector_mass_bounds
 have hB := link_budget_bounds
 have hm : 0<linkBudget-1 := by linarith
 have hs := sq_pos_of_pos hm
 have hl : (0.205:ℝ)≤vectorMass^2/(linkBudget-1)^2 := by
   apply (le_div_iff₀ hs).2
   nlinarith [sq_nonneg (vectorMass-154520),sq_nonneg (340714-(linkBudget-1))]
 have hu : vectorMass^2/(linkBudget-1)^2≤(0.206:ℝ) := by
   apply (div_le_iff₀ hs).2
   nlinarith [sq_nonneg (154530-vectorMass),sq_nonneg ((linkBudget-1)-340709)]
 have h := width_lower hm (by norm_num : (0:ℝ)≤340709) (by linarith) (by norm_num) (by norm_num) hl hu
 norm_num at h
 linarith

def topLoss : ℚ := 50/(2:ℚ)^400

theorem top_loss_eq : (topLoss:ℝ)=50/(2:ℝ)^400 := by
 unfold topLoss
 push_cast
 rfl

theorem top_loss_tiny : (topLoss:ℝ)<(1:ℝ)/10^100 := by rw [top_loss_eq]; norm_num

/-- All hypotheses are recorded: no physical top rate or incident load is
silently inferred from a label or from evaluating the width at B. -/
theorem top_self_consistent {Gamma : ℝ → ℝ} {M reserve w R y s l : ℝ}
 (law : TwoBodyWeakWidth Gamma) (hG : 0≤Gamma M) (hw : RefreshRetention w (Gamma M))
 (hR : 1≤R) (hs : 0<s) (hl : 0<l) (hy : MassInterface.CouplingReadout y s l)
 (hm : MassConsistency M y linkBudget) (ha : PersistenceMechanics.ImpedanceMatching.Admissible 1 reserve s l)
 (hr : LeadingSlots.ReserveMarginIdentification reserve w (Delta:ℝ) (marginTerm baseline) 1 R) :
 0≤linkBudget-M ∧ linkBudget-M≤(topLoss:ℝ) ∧ (3000:ℝ)≤Gamma M := by
 have hB := link_budget_bounds
 have hM := vector_mass_bounds
 have hBP : 0≤linkBudget := by linarith
 have hc := margin_bound hR
 have hcostSmall : margin R<(0.00013:ℝ) := hc.2.1.trans_lt hc.2.2
 have hprod : linkBudget*margin R<50 := by
   have hh1 := mul_lt_mul_of_pos_left hcostSmall (by linarith [hB.1] : 0<linkBudget)
   have hh2 := mul_lt_mul_of_pos_right hB.2 (by norm_num : (0:ℝ)<0.00013)
   have hh := hh1.trans hh2
   nlinarith
 have step (c : ℝ) (hg : c≤Gamma M) : 0≤linkBudget-M ∧ linkBudget-M≤linkBudget*Real.exp (-c)*margin R := by
   have h := approximate_saturation (by norm_num : (0:ℝ)<1) hBP hs hl hy hm ha hr hc.1.le hw hg
   refine ⟨h.2.2.2.1,?_⟩
   simpa only [div_one,margin,mul_assoc] using h.2.2.2.2.2
 have h0 := step 0 hG
 simp only [neg_zero,Real.exp_zero,mul_one] at h0
 have hthr : vectorMass+20000≤M := by nlinarith [h0.2,hprod]
 have h50 := step 50 (rate_above_threshold law hthr)
 have he50 := exp_negative_bound 50
 have hsmall : linkBudget-M<1 := by
   have hmule := mul_le_mul_of_nonneg_left he50 (mul_nonneg hBP hc.1.le)
   have hscale : linkBudget*Real.exp (-50)*margin R≤(linkBudget*margin R)/(2:ℝ)^50 := by nlinarith [hmule]
   have hd : (linkBudget*margin R)/(2:ℝ)^50<1 := by
     apply (div_lt_one (by positivity : (0:ℝ)<2^50)).2
     exact hprod.trans (by norm_num)
   exact h50.2.trans_lt (hscale.trans_lt hd)
 have hGamma : (3000:ℝ)≤Gamma M := by
   rw [law M (by linarith [hthr])]
   exact budget_minus_one_width.trans (width_strictMono.monotoneOn
     (show vectorMass<linkBudget-1 by linarith [hM.2,hB.1])
     (show vectorMass<M by linarith [hthr]) (show linkBudget-1≤M by linarith [hsmall]))
 have h3000 := step 3000 hGamma
 have he : Real.exp (-(3000:ℝ))≤1/(2:ℝ)^400 :=
   (Real.exp_le_exp.2 (by norm_num : -(3000:ℝ)≤ -400)).trans (exp_negative_bound 400)
 have hh := mul_le_mul_of_nonneg_left he (mul_nonneg hBP hc.1.le)
 have hd : (linkBudget*margin R)/(2:ℝ)^400≤50/(2:ℝ)^400 :=
   div_le_div_of_nonneg_right hprod.le (by positivity)
 refine ⟨h3000.1,?_,hGamma⟩
 rw [top_loss_eq]
 calc
  linkBudget-M≤linkBudget*Real.exp (-3000)*margin R := h3000.2
  _ = (linkBudget*margin R)*Real.exp (-3000) := by ring
  _ ≤ (linkBudget*margin R)*(1/(2:ℝ)^400) := hh
  _ = (linkBudget*margin R)/(2:ℝ)^400 := by ring
  _ ≤ 50/(2:ℝ)^400 := hd

end PMFermionConstants.BoundaryClosures
