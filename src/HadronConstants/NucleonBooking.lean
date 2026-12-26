import HadronAction.NucleonGross
import HadronConstants.Content
import ParticleConstants.CorrectionsII
import ParticleConstants.CorrectionsIIMargin
import E8Substrate.PillarValues

/-! # Operational tests for the two closed light rows -/
noncomputable section
namespace HadronConstants.CompositeTemplate
open HadronSubstrate Composite HadronAction.HadronForm HadronAction.NucleonInventory
open E8Substrate E8Substrate.E8Values PersistenceMechanics.OperationalBilling

/-- The existing rows require zero net electric increment before the
outlet load in p, and σ/2 in n. This isolates what must be explained
independently of the common cone and credits. -/
theorem boundary_requirements :
    boundary proton (proposed proton) =
      (proposed proton).chargeLoad * E8Constants.Values.alpha ∧
    boundary neutron (proposed neutron) = (sigma : ℝ)/2 := by
  constructor
  · simp only [boundary, charged_switches.1, ↓reduceIte,
      nucleon_content.2, chargedReturns_proton, zero_add]
  · simp [boundary, proposed, neutron_closes, charged_switches.2.1]

/-- On the calibrated stationary realization the actual owner accounts
pay exactly the gross hold. The credit hypotheses in row_from_operations
are stronger: they require separately identifiable suboperations. -/
theorem gross_hold {n : Nucleon} (g : Gross n) :
    (∑ a, g.book.accountWork a) = hold n.toComposite := by
  rw [g.refresh.2]
  have hc : Closes n.toComposite := by cases n; exact proton_closes; exact neutron_closes
  have hl : lineParts n.toComposite = 0 := by
    cases n
    · exact lineParts_proton
    · exact lineParts_neutron
  unfold hold
  rw [ite_eq_left hc, lineCost_of_zero hl, add_zero]

/-- Conditional booking against one gross refresh. The independent
traversals and the shared visit must be distinct actual work in that
baseline. The tagged sum alone proves no such occurrence. The remaining
interface prices stay explicit in binding and boundary. -/
theorem row_from_operations (n : Nucleon) {X : Type} [Fintype X]
    (B : Cycle X Owner 43) (t : Fin 43) (s : Bool × Bool → Fin 43)
    (f : Fin D → ℝ) (i : Fin D)
    (hs : ∀ σ : Equiv.Perm (Fin D), ∀ j, f (σ j) = f j)
    (ht : ∑ j, f j = ∑ r, (referenceVisit t).workAt r)
    (gross : ∑ r, ((B.append (referenceVisit t)).append (independentCover s)).workAt r =
      hold n.toComposite) :
    row n.toComposite =
      (∑ r, (B.append (referenceVisit t)).workAt r) - f i +
        binding (proposed n.toComposite) + boundary n.toComposite (proposed n.toComposite) := by
  have hc : Closes n.toComposite := by cases n; exact proton_closes; exact neutron_closes
  have hr := (reference_funding t f hs).mp ht i
  have h := covering_removed (B.append (referenceVisit t)) s
  rw [gross] at h
  simp only [row, template, rest, reference, covering, hc, ↓reduceIte, ← hr]
  linarith

/-- At the same positive leg count the one-event reflection series
strictly exceeds the cell Toll. Equality would need a different incident
load or an explicit conversion between the two events. -/
theorem reflection_exceeds_cell (l : ℕ) (hl : 0 < l) :
    (l : ℝ) * tollTerm baseline <
      ParticleConstants.CorrectionsII.toll l causalCoupling := by
  rw [ParticleConstants.CorrectionsII.toll_formula, tollTerm_val, mul_div_assoc]
  apply mul_lt_mul_of_pos_left _ (by exact_mod_cast hl)
  have ha : 1 / (140 : ℝ) < causalCoupling := by
    unfold causalCoupling
    exact one_div_lt_one_div_of_lt (by linarith [geometricIndex_gt_one])
      (by linarith [geometricIndex_bounds.2])
  rw [lt_div_iff₀ (by linarith [causalCoupling_bounds.2] : 0 < 1 - causalCoupling)]
  linarith

/-- Even ignoring the opposite ledger signs, a particle Margin can
match a cell share only at one provision for each positive divisor. -/
theorem margin_currency_iff (P j : ℝ) (hp : 0 < P) (hj : 0 < j) :
    ParticleConstants.CorrectionsII.margin P = marginTerm baseline / j ↔
      P = (Delta : ℝ) * j := by
  rw [ParticleConstants.CorrectionsII.margin_formula, marginTerm_val, Delta_eq,
    div_eq_div_iff hp.ne' hj.ne']
  norm_num
  constructor <;> intro h <;> linarith

end HadronConstants.CompositeTemplate
