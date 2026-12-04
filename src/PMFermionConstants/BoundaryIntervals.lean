import PMFermionConstants.BoundaryProtocol

/-!
# Finite envelopes require a named interval convention

These are conditional ACCOUNT envelopes, not unconditional physical masses.
The tau hull includes full-record separate/credited/same-payer accounts and
the additional wire-only plus/minus convention. Their widths differ; none is silently
identified with the uncompensated generation-cone floor. Protocol retention
is correlated with lower-work ownership. Margin radius stays the held record,
not the signed net bill. Colour retention ranges over [0,1]; eta is the full
payload endpoint, not an automatically selected lifetime policy.

An unspecified extra symmetry credit or Governor price is unbounded. A finite
protocol cap and residual-price bounds therefore remain named inputs. The
budget loss is likewise supplied: Corrections bounds it only after its rate,
price/load and reserve premises hold. No tiny number or zero Governor charge
is invented. Point-account closure and saturated TOTAL booking are separate
admissions: neither gets a second copy of costs already in its total.
-/
noncomputable section
namespace PMFermionConstants.BoundaryCredits
open PMElementaryParticles
open PMSubstrate PMSubstrate.E8Values SectorCurrency CorrectionsII

inductive Row | e | mu | tau | d | s | b | t deriving DecidableEq, Repr
inductive NestedCase | wireKeep | wireCredit | fullSeparate | fullCredit | samePayer deriving DecidableEq

structure IntervalConvention where
 colourProtocolCap : ℝ
 protocol_nonneg : 0≤ colourProtocolCap
 topLoss : ℝ
 loss_nonneg : 0≤ topLoss
 extraLo : Row → ℝ
 extraHi : Row → ℝ
 extra_order : ∀ r,extraLo r≤ extraHi r

def tauCapacity : NestedCase → ℝ
 | .wireKeep => areaBase+wireLower
 | .wireCredit => areaBase-wireLower
 | .fullSeparate => upperRecord+lowerRecord
 | .fullCredit => upperRecord-lowerRecord
 | .samePayer => upperRecord

def keptPath : NestedCase → Bool
 | .wireCredit | .fullCredit => false
 | _ => true

def tauTotal (c : NestedCase) : ℝ :=
 tauCapacity c-2-isolatedProtocol 2 (keptPath c)+toll (sigma+chi) causalCoupling+margin upperRecord

def tauLo : ℝ := areaBase-wireLower-2-(Real.pi+Real.pi*(chi:ℝ))+
 toll (sigma+chi) causalCoupling+margin upperRecord

def tauHi : ℝ := upperRecord+lowerRecord-2-Real.pi*(chi:ℝ)+
 toll (sigma+chi) causalCoupling+margin upperRecord

theorem tau_capacity_bounds (c : NestedCase) :
 areaBase-wireLower≤ tauCapacity c ∧ tauCapacity c≤ upperRecord+lowerRecord := by
 cases c <;> norm_num [tauCapacity,areaBase,wireLower,upperRecord,lowerRecord,sigma_eq,chi_eq,Delta_eq]

theorem tau_bounds (c : NestedCase) : tauLo≤ tauTotal c ∧ tauTotal c≤ tauHi := by
 have h := tau_capacity_bounds c
 have hp : Real.pi*(chi:ℝ)≤ isolatedProtocol 2 (keptPath c) ∧
   isolatedProtocol 2 (keptPath c)≤ Real.pi+Real.pi*(chi:ℝ) := by
   cases c <;> simp [keptPath,isolatedProtocol] <;> linarith [Real.pi_pos]
 unfold tauLo tauTotal tauHi
 constructor <;> linarith [h.1,h.2,hp.1,hp.2]

theorem tau_hull_width : tauHi-tauLo=1+3*(sigma:ℝ)*Delta+Real.pi := by
 unfold tauHi tauLo upperRecord lowerRecord areaBase wireLower
 ring

/-- Adapter for the three counts already certified by Localization.colour_row
and cone_counts; no hypothetical tier-three cone is used. -/
def colourProvision (n : Fin 3) : ℝ :=
 (D:ℝ)*(if n.val=0 then 1 else if n.val=1 then (Delta:ℝ) else Delta^2)

theorem colour_provisions : colourProvision 0=D ∧ colourProvision 1=(D:ℝ)*Delta ∧
 colourProvision 2=(D:ℝ)*Delta^2 := by norm_num [colourProvision]

theorem colour_provision_positive (n : Fin 3) : 0<colourProvision n := by
 fin_cases n <;> norm_num [colourProvision,D_eq,Delta_eq]

def colourTotal (n : Fin 3) (retention : ℝ) (legs : ℕ) (protocol : ℝ) : ℝ :=
 colourProvision n/retainedPayload retention+toll legs causalCoupling-protocol+margin (colourProvision n)

def colourLo (cap : ℝ) (n : Fin 3) : ℝ := colourProvision n-cap+margin (colourProvision n)
def colourHi (n : Fin 3) : ℝ := colourProvision n/PMSubstrate.E8Values.overhead+
 toll D causalCoupling+margin (colourProvision n)

theorem colour_bounds (n : Fin 3) {w g cap : ℝ} {legs : ℕ}
 (hw : 0≤ w) (hw1 : w≤1) (hl : legs≤ D) (hg : 0≤ g) (hcap : g≤ cap) :
 colourLo cap n≤ colourTotal n w legs g ∧ colourTotal n w legs g≤ colourHi n := by
 have hp := (colour_provision_positive n).le
 have hlow := retained_cost_monotone hp (show (0:ℝ)≤0 by norm_num) hw hw1
 have hhigh := retained_cost_monotone hp hw hw1 (show (1:ℝ)≤1 by norm_num)
 rw [show retainedPayload 0=1 by simp [retainedPayload],div_one] at hlow
 rw [retained_payload_full] at hhigh
 have ha := causalCoupling_bounds
 have hden : 0<1-causalCoupling := sub_pos.2 ha.2
 have ht0 : 0≤ toll legs causalCoupling := by
   rw [toll_formula]
   exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) ha.1.le) hden.le
 have ht1 : toll legs causalCoupling≤ toll D causalCoupling := by
   rw [toll_formula,toll_formula]
   apply div_le_div_of_nonneg_right _ (sub_pos.2 causalCoupling_bounds.2).le
   exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) causalCoupling_bounds.1.le
 unfold colourLo colourHi colourTotal
 constructor <;> linarith

def muTotal : ℝ := lowerRecord-2-Real.pi+toll sigma causalCoupling+margin lowerRecord

def rawLo (c : IntervalConvention) : Row → ℝ
 | .e => electronTotal
 | .mu => muTotal+c.extraLo .mu
 | .tau => tauLo+c.extraLo .tau
 | .d => colourLo c.colourProtocolCap 0+c.extraLo .d
 | .s => colourLo c.colourProtocolCap 1+c.extraLo .s
 | .b => colourLo c.colourProtocolCap 2+c.extraLo .b
 | .t => max 0 (Corrections.linkBudget-c.topLoss)

def rawHi (c : IntervalConvention) : Row → ℝ
 | .e => electronTotal
 | .mu => muTotal+c.extraHi .mu
 | .tau => tauHi+c.extraHi .tau
 | .d => colourHi 0+c.extraHi .d
 | .s => colourHi 1+c.extraHi .s
 | .b => colourHi 2+c.extraHi .b
 | .t => Corrections.linkBudget

/-- Canonical new Values exports are ONLY these two endpoint functions.
Their convention parameters are not silently supplied by a diagnostic. -/
def boundaryIntervalLo (c : IntervalConvention) (r : Row) : ℝ := prediction (rawLo c r)
def boundaryIntervalHi (c : IntervalConvention) (r : Row) : ℝ := prediction (rawHi c r)

theorem raw_endpoint_order (c : IntervalConvention) (r : Row) : rawLo c r≤ rawHi c r := by
 have hc (n : Fin 3) : colourLo c.colourProtocolCap n≤ colourHi n := by
   have h := colour_bounds n (show (0:ℝ)≤0 by norm_num) (show (0:ℝ)≤1 by norm_num)
     (show (0:ℕ)≤ D by omega) (show (0:ℝ)≤0 by norm_num) c.protocol_nonneg
   exact h.1.trans h.2
 cases r
 · exact le_rfl
 · exact add_le_add le_rfl (c.extra_order .mu)
 · exact add_le_add ((tau_bounds .samePayer).1.trans (tau_bounds .samePayer).2) (c.extra_order .tau)
 · exact add_le_add (hc 0) (c.extra_order .d)
 · exact add_le_add (hc 1) (c.extra_order .s)
 · exact add_le_add (hc 2) (c.extra_order .b)
 · change max 0 (Corrections.linkBudget-c.topLoss)≤ Corrections.linkBudget
   exact max_le (by linarith [Corrections.link_budget_bounds.1]) (sub_le_self _ c.loss_nonneg)

theorem endpoint_order (c : IntervalConvention) (r : Row) : boundaryIntervalLo c r≤ boundaryIntervalHi c r :=
 div_le_div_of_nonneg_right (raw_endpoint_order c r) electron_total_positive.le

theorem normalize_every_term {a b : ℝ} (c : IntervalConvention) (r : Row)
 (h : rawLo c r≤ a+b ∧ a+b≤ rawHi c r) :
 boundaryIntervalLo c r≤ prediction a+prediction b ∧ prediction a+prediction b≤ boundaryIntervalHi c r := by
 unfold boundaryIntervalLo boundaryIntervalHi prediction
 rw [←add_div]
 exact ⟨div_le_div_of_nonneg_right h.1 electron_total_positive.le,
   div_le_div_of_nonneg_right h.2 electron_total_positive.le⟩

end PMFermionConstants.BoundaryCredits
