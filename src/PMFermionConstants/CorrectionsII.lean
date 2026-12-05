import PMFermionConstants.CorrectionsUnit

/-!
# Active legs follow restored support, not a tier-zero exemption

LegActivation states the requested ONLY-IF law. It gives upper bounds, not a
positive number of reflections. CompleteLegActivation names the additional
converse (every restored coupling coordinate is an activated reflection leg).
The two must not be conflated. Under that converse the same support contract
at all tiers gives 0, sigma, sigma+chi for isolated records. The held unit is
not a hop coordinate; channels are parent-fixed in the earlier forcing model.

Colour's admitted boundary-free D-axis frame is a different type from the
hop template. Its restored axes are all D at every tier; possible active
subsets include empty and full. No axis-to-coupling-leg map is in the tree.
The full D count is conditional, not selected in place of the seven template
labels. The earlier all-tier seven-leg contract is a full-support audit and
is incompatible with the new tier-zero activation rule on the same execution.
-/
noncomputable section
namespace PMFermionConstants.CorrectionsII
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values SectorCurrency SupportDimension
open PMConstants.RegulatoryLabels

/-- Current support, including retained coordinates. This is not fresh(n). -/
def restored (n : ℕ) : Finset Coordinate :=
 RegulationForcing.eligible geometricDimension id n\channels

/-- Only scalar-hop wire/boundary coordinates, excluding the held unit. -/
def restoredLegs (n : ℕ) : Finset Coordinate := restored n∩(configurations∪boundaries)

/-- [Named only-if law] A reflecting leg must restore this coordinate. -/
def LegActivation {C : Type*} (support active : ℕ → Finset C) : Prop :=
 ∀ n,active n⊆support n

/-- Exact counts require all restored legs to activate. Not a consequence of the
only-if law alone; `complete_of_persistence` derives it with persistence. -/
def CompleteLegActivation {C : Type*} (support active : ℕ → Finset C) : Prop :=
 ∀ n,active n=support n

theorem complete_implies_activation {C : Type*} {support active : ℕ → Finset C}
 (h : CompleteLegActivation support active) : LegActivation support active := by
 intro n; rw [h n]

/-- [Named interface identification] At the C interface a restored coordinate is
restored by a reflecting leg. Reading of PM-3 System 5 (the interface stabilizes the
boundary) with Rule 3 (the interface handles load only by transmission or reflection). -/
def RestorationByLeg {C : Type*} (restoredBy active : ℕ → Finset C) : Prop :=
 ∀ n,restoredBy n⊆active n

/-- **Persistence forces complete activation.** The only-if law, the persistence
requirement that every support coordinate is restored (`TierPersistence`), and
restoration by reflection give the converse. A missing leg is a missing restoration. -/
theorem complete_of_persistence {C : Type*} {support restoredBy active : ℕ → Finset C}
 (hl : LegActivation support active) (hp : ∀ n,support n⊆restoredBy n)
 (hr : RestorationByLeg restoredBy active) : CompleteLegActivation support active :=
 fun n => Finset.Subset.antisymm (hl n) ((hp n).trans (hr n))

theorem restored_leg_counts :
 (restoredLegs 0).card=0 ∧ (restoredLegs 1).card=sigma ∧ (restoredLegs 2).card=sigma+chi := by
 decide +kernel

theorem active_leg_bounds {active : ℕ → Finset Coordinate} (h : LegActivation restoredLegs active) :
 (active 0).card=0 ∧ (active 1).card≤sigma ∧ (active 2).card≤sigma+chi := by
 have h0 := card_le_card (h 0)
 have h1 := card_le_card (h 1)
 have h2 := card_le_card (h 2)
 rw [restored_leg_counts.1] at h0
 rw [restored_leg_counts.2.1] at h1
 rw [restored_leg_counts.2.2] at h2
 exact ⟨by omega,h1,h2⟩

theorem complete_leg_counts {active : ℕ → Finset Coordinate} (h : CompleteLegActivation restoredLegs active) :
 (active 0).card=0 ∧ (active 1).card=sigma ∧ (active 2).card=sigma+chi := by
 rw [h 0,h 1,h 2]
 exact restored_leg_counts

theorem only_if_not_exact :
 LegActivation restoredLegs (fun _ => ∅) ∧ LegActivation restoredLegs restoredLegs ∧
 (∅ : Finset Coordinate).card≠(restoredLegs 1).card := by
 refine ⟨fun _ => empty_subset _,fun _ => subset_rfl,?_⟩
 rw [restored_leg_counts.2.1]
 norm_num [sigma_eq]

/-- Independent boundary-free D-axis frame from RegulationForcing/Localization;
its coupling interpretation is open. No boundary coordinate is invented. -/
def colourRestored (_n : ℕ) : Finset (Fin D) := univ

theorem colour_activation_options :
 LegActivation colourRestored (fun _ => ∅) ∧
 CompleteLegActivation colourRestored colourRestored ∧
 ∀ n,(colourRestored n).card=D := by
 exact ⟨fun _ => empty_subset _,fun _ => rfl,fun _ => by simp only [colourRestored,Finset.card_univ,Fintype.card_fin]⟩

theorem colour_leg_bound {active : ℕ → Finset (Fin D)} (h : LegActivation colourRestored active) (n : ℕ) :
 (active n).card≤D := by simpa only [colourRestored,Finset.card_univ,Fintype.card_fin] using card_le_card (h n)

/-- Same canonical reflected-load conversion, now with active leg count. -/
def toll (legs : ℕ) (a : ℝ) : ℝ := (reflectedCost ⟨1⟩ ⟨a⟩ legs).amount

theorem toll_formula (legs : ℕ) (a : ℝ) : toll legs a=(legs:ℝ)*a/(1-a) := by
 simp [toll,reflectedCost]

theorem toll_zero (a : ℝ) : toll 0 a=0 := by simp [toll_formula]

theorem isolated_tolls :
 toll (restoredLegs 0).card causalCoupling=0 ∧
 toll (restoredLegs 1).card causalCoupling=(sigma:ℝ)*causalCoupling/(1-causalCoupling) ∧
 toll (restoredLegs 2).card causalCoupling=(sigma+chi:ℕ)*causalCoupling/(1-causalCoupling) := by
 rw [restored_leg_counts.1,restored_leg_counts.2.1,restored_leg_counts.2.2,toll_zero,toll_formula,toll_formula]
 exact ⟨rfl,rfl,rfl⟩

theorem electron_toll_zero {active : ℕ → Finset Coordinate} (h : LegActivation restoredLegs active) (a : ℝ) :
 toll (active 0).card a=0 := by rw [(active_leg_bounds h).1,toll_zero]

theorem full_support_toll (a : ℝ) : toll (restoredLegs 2).card a=Corrections.couplingToll 1 a := by
 rw [restored_leg_counts.2.2,toll_formula,Corrections.toll_value]
 ring

/-- Currency source for any admitted active set; unit carried load. -/
def activeTollEntry (legs : ℕ) (a : ℝ) (ha : 0≤a) (ha1 : a<1) : SourcedEntry :=
 ⟨.reflection ⟨1⟩ ⟨a⟩ legs ha ha1,.native ⟨0⟩,reflected_provision (by norm_num) ha ha1 _,le_rfl⟩

theorem active_toll_entry (legs : ℕ) (a : ℝ) (ha : 0≤a) (ha1 : a<1) :
 (activeTollEntry legs a ha ha1).events.net=toll legs a := by
 simp [activeTollEntry,SourcedEntry.events,Entry.net,EventSource.events,toll]

def fillActiveToll (legs : ℕ) (other : Subsystem → Pillar → SourcedEntry) : Subsystem → Pillar → SourcedEntry :=
 fun s p => if s=.C ∧ p=.toll then
   activeTollEntry legs causalCoupling causalCoupling_bounds.1.le causalCoupling_bounds.2 else other s p

theorem filled_toll (legs : ℕ) (other : Subsystem → Pillar → SourcedEntry) :
 (fillActiveToll legs other .C .toll).events.net=toll legs causalCoupling := by
 simpa [fillActiveToll] using active_toll_entry legs causalCoupling causalCoupling_bounds.1.le causalCoupling_bounds.2

theorem old_all_tiers_not_active {active : ℕ → Finset Coordinate}
 (h : LegActivation restoredLegs active) : ¬(∀ n,(active n).card=7) := by
 intro he
 have hz := (active_leg_bounds h).1
 have := he 0
 omega

end PMFermionConstants.CorrectionsII
