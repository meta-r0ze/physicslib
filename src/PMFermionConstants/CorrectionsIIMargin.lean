import PMFermionConstants.CorrectionsIIProtocol
/-!
# A conditional record Margin in the common refresh account

MarginQuantum identifies the admitted disturbance W with one priced event: PM-1
defines Margin as the resolution floor, one configuration. MarginRadius sets the
viable radius to the held provision; `margin_radius_selected` shows it is the
least-cost radius within the provision, so the Selection Principle picks it.
Neither follows from a finite record cardinality. Together with the existing
refresh-tick and vacuum-price identifications, MinimumMargin gives the
optimal correction cost Delta*marginTerm/provision. This is a provision,
not a negative topological saving. Allocation to A/B/C needs an actual record
owner; the same correction is not copied into three slots.
-/
noncomputable section
namespace PMFermionConstants.CorrectionsII
open PMElementaryParticles
open PMSubstrate PMSubstrate.E8Values SectorCurrency PersistenceMechanics

/-- [Named disturbance identification] One unit event, not a derived noise floor. -/
def MarginQuantum (W : ℝ) : Prop := W=OccupancyCost.cost {events := 1}

/-- Held provision is the viable radius. Record size alone does not give it;
`margin_radius_selected` selects it among radii within the provision. -/
def MarginRadius (R provision : ℝ) : Prop := R=provision

def margin (provision : ℝ) : ℝ :=
 SectorMargin.refreshCost (Delta:ℝ) (marginTerm baseline) 1 provision

theorem margin_reading {tau price W R provision : ℝ}
 (ht : SectorMargin.RefreshTickIdentification tau) (hp : SectorMargin.VacuumMarginPriceIdentification price)
 (hW : MarginQuantum W) (hR : MarginRadius R provision) :
 SectorMargin.refreshCost tau price W R=margin provision := by
 rw [ht,hp,hW,OccupancyCost.cost_oneEvent,hR]
 rfl

theorem margin_formula (P : ℝ) : margin P=(Delta:ℝ)*marginTerm baseline/P := by
 rw [margin,SectorMargin.refresh_cost_eq,mul_one]

theorem margin_constant : margin 1=(1:ℝ)/7998 := by
 norm_num [margin_formula,marginTerm,baseline,Parameters.embeddingLoad,Parameters.intrinsicLoad,Delta_eq]

theorem margin_antitone {P Q : ℝ} (hP : 0<P) (hPQ : P≤Q) : margin Q≤margin P := by
 rw [margin_formula,margin_formula]
 exact div_le_div_of_nonneg_left (by
   have hp := SectorMargin.vacuum_price_positive (show SectorMargin.VacuumMarginPriceIdentification (marginTerm baseline) from rfl)
   positivity) hP hPQ

theorem margin_strict {P Q : ℝ} (hP : 0<P) (hPQ : P<Q) : margin Q<margin P :=
 SectorMargin.cost_decreases_radius (by norm_num [Delta_eq])
   (SectorMargin.vacuum_price_positive rfl) (by norm_num) hP hPQ

/-- **Persistence selects the held provision as the radius.** Among radii within
the held provision, the correction cost is least exactly at the provision. With
the Selection Principle (positive extra cost lowers survival) this gives
`MarginRadius`, given only that a record cannot tolerate more than it holds. -/
theorem margin_radius_selected {R P : ℝ} (hR : 0<R) (hRP : R≤P) :
 margin P≤margin R ∧ (margin R=margin P ↔ R=P) := by
 refine ⟨margin_antitone hR hRP,⟨fun h => ?_,fun h => by rw [h]⟩⟩
 by_contra hne
 have hs := margin_strict hR (lt_of_le_of_ne hRP hne)
 linarith

end PMFermionConstants.CorrectionsII
