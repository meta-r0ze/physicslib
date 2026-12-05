import PMFermionConstants.LocalizationEconomy
import PMElementaryParticles.GenerationIndexBridge
import PMConstants.JointConstants
import PMFermionConstants.CorrectionsWeak

/-!
# Generation-cone floor and the saturated budget

GenerationSharesCone is a named LOWER BOUND, not an equality or a physical
ordering derived from GenerationIndexBridge. The latter certifies index and
charge tables; its occupied-mode/generation-to-family assignment stays open.
The map to tiers 0/1/2 below is a supplied physical interpretation.

The PM VEV-ratio and sqrt bounds give 46 < B/(D*Delta^2) < 47 for the canonical
causalCoupling and named event-budget calibration. No measured scale, particle
mass or declared ledger is used. Zero reserve plus the existing coupling and
mass readouts fixes M=B, hence a third mapped colour generation is strictly
above its cone floor. Positive reserve alone does not fix its coupling.
-/
noncomputable section
namespace PMFermionConstants.Localization
open PMElementaryParticles
open Finset PersistenceMechanics PMSubstrate PMSubstrate.E8Values
open PMSubstrate.ImpedanceTerms PersistencePremises.CausalCones SectorCurrency

/-- [Named generation-to-cone FLOOR] Requires the open occupied-sector and
family ordering map. A reference/key bijection alone does not supply it. -/
def GenerationSharesCone {R : Type*} (generation : R → PMSubstrate.Generation)
 (generationTier : PMSubstrate.Generation → Tier) (mass : R → ℝ) (regulationProvision : R → Tier → ℝ) : Prop :=
 ∀ r,regulationProvision r (generationTier (generation r))≤mass r

theorem equality_incompatible_with_zero_reserve {P reserve y s l M B floor : ℝ}
 (hP : 0<P) (hs : 0<s) (hl : 0<l) (hy : MassInterface.CouplingReadout y s l)
 (hz : MassInterface.ZeroReserveIdentification reserve) (ha : ImpedanceMatching.Admissible P reserve s l)
 (hm : MassConsistency M y B) (hb : floor<B) (heq : M=floor) : False := by
 have hsatur := LeadingSlots.zero_reserve_mass hP hs hl hy hz ha hm
 linarith

theorem pm_budget_ratio :
 46<Corrections.linkBudget/((D:ℝ)*Delta^2) ∧
 Corrections.linkBudget/((D:ℝ)*Delta^2)<47 := by
 rw [show Corrections.linkBudget=PMConstants.ElectroweakE8.vevRatio causalCoupling/Real.sqrt 2 from rfl]
 have hv := PMConstants.JointConstants.vev_ratio_bounds
 have hs := PMConstants.JointConstants.sqrt_two_bounds
 have hc : (D:ℝ)*Delta^2=(7396:ℝ) := by norm_num [D_eq,Delta_eq]
 rw [hc]
 have hd : 0<Real.sqrt 2*7396 := by positivity
 constructor
 · rw [div_div]
   apply (lt_div_iff₀ hd).2
   nlinarith [hv.1,hs.2]
 · rw [div_div]
   apply (div_lt_iff₀ hd).2
   nlinarith [hv.2,hs.1]

theorem pm_budget_above_area : (D:ℝ)*Delta^2<Corrections.linkBudget := by
 have hc : 0<(D:ℝ)*Delta^2 := by norm_num [D_eq,Delta_eq]
 have h := (lt_div_iff₀ hc).1 pm_budget_ratio.1
 nlinarith

/-- **The budget lies between the volume and the four-volume of one refresh.**
A record that would hold a full four-dimensional standing wave (Delta^4 events) cannot
fit the link budget; a volume (Delta^3) fits. PM-5 (Protocol Resonance Tiers) states this
capacity ceiling; here it follows from the PM budget bounds. -/
theorem budget_between_volume_and_four :
 (Delta:ℝ)^3<Corrections.linkBudget ∧ Corrections.linkBudget<(Delta:ℝ)^4 := by
 have h := pm_budget_ratio
 have hc : (0:ℝ)<(D:ℝ)*Delta^2 := by norm_num [D_eq,Delta_eq]
 have h1 := (lt_div_iff₀ hc).1 h.1
 have h2 := (div_lt_iff₀ hc).1 h.2
 have hd : (D:ℝ)*Delta^2=7396 := by norm_num [D_eq,Delta_eq]
 rw [hd] at h1 h2
 have h3 : (Delta:ℝ)^3=79507 := by norm_num [Delta_eq]
 have h4 : (Delta:ℝ)^4=3418801 := by norm_num [Delta_eq]
 rw [h3,h4]
 constructor <;> linarith

theorem calibrated_budget_ratio {B : ℝ} (h : LinkEventBudget B causalCoupling) :
 46<B/((D:ℝ)*Delta^2) ∧ B/((D:ℝ)*Delta^2)<47 := by
 change B=Corrections.linkBudget at h
 rw [h]
 exact pm_budget_ratio

theorem calibrated_budget_above_area {B : ℝ} (h : LinkEventBudget B causalCoupling) : (D:ℝ)*Delta^2<B := by
 change B=Corrections.linkBudget at h
 rw [h]
 exact pm_budget_above_area

/-- No comparison with a particle mass: this concerns ANY colour record
mapped to the third generation's area cone, conditional on saturation. -/
theorem saturated_third_colour_above_floor {R : Type*} {shape : Shape}
 (generation : R → PMSubstrate.Generation) (generationTier : PMSubstrate.Generation → Tier)
 (mass : R → ℝ) (reg : R → Fin D → Tier → Finset Event)
 (hLocal : ∀ r,LocalizationByBoundary shape none (fun _ => 0) (reg r))
 (hFloor : GenerationSharesCone generation generationTier mass (fun r n => (provision univ (reg r) n:ℝ)))
 (r : R) (hTier : generationTier (generation r)=2) {B : ℝ}
 (hB : LinkEventBudget B causalCoupling) (hSat : LeadingSlots.BudgetLevel (mass r) B) :
 (provision univ (reg r) (generationTier (generation r)):ℝ)≤mass r ∧
 (provision univ (reg r) (generationTier (generation r)):ℝ)<mass r := by
 refine ⟨hFloor r,?_⟩
 have hc := (colour_row (hLocal r)).2.2
 rw [hTier,hc,Nat.cast_mul,Nat.cast_pow]
 change mass r=B at hSat
 rw [hSat]
 exact calibrated_budget_above_area hB

/-- Direct interface corollary: a zero-reserve mass is strictly above the
third colour cone under the named event-budget calibration. -/
theorem zero_reserve_above_colour_area {P reserve y s l M B : ℝ}
 (hP : 0<P) (hs : 0<s) (hl : 0<l) (hy : MassInterface.CouplingReadout y s l)
 (hz : MassInterface.ZeroReserveIdentification reserve) (ha : ImpedanceMatching.Admissible P reserve s l)
 (hm : MassConsistency M y B) (hB : LinkEventBudget B causalCoupling) : (D:ℝ)*Delta^2<M := by
 rw [LeadingSlots.zero_reserve_mass hP hs hl hy hz ha hm]
 exact calibrated_budget_above_area hB

/-- Nonzero reserve permits, but does not force, a non-matched interface.
No smaller coupling or charm-mode assignment is derived from reserve alone. -/
theorem positive_reserve_can_match :
 (0:ℝ)<1 ∧ ImpedanceMatching.Admissible 1 1 1 1 ∧ MassInterface.CouplingReadout 1 1 1 := by
 norm_num [ImpedanceMatching.Admissible,ImpedanceMatching.reflected,ImpedanceMatching.reflection,
   MassInterface.CouplingReadout,MassInterface.amplitude]

end PMFermionConstants.Localization
