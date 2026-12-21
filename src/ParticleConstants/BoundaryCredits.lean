import ParticleConstants.CorrectionsIIMargin
import PersistenceMechanics.ReversibleEncoding
/-!
# Subsystem C: the boundary reference credit

The configuration chart has five wires: three position wires and two boundary wires
(`configuration_split`, `coordinate_split_counts`). The two boundary references are held by the
vacuum parent (`BoundaryReferenceShared`), so a record that restores them is credited `chi`
(`shared_credit`, `parent_price`, `credit_is_parent_metadata`). The credit does not depend on which
coordinates carry the references (`credit_independent_of_chart`). A colour record restores no
boundary reference (`colour_requires_nothing`). `mapEntry`, `fillMap`: the credit as a C Map entry.
-/
noncomputable section
namespace ParticleConstants.BoundaryCredits
open ParticleAction
open Finset E8Substrate E8Substrate.E8Values SectorCurrency SupportDimension
open CorrectionsII PersistenceMechanics
abbrev Reference := Fin 2

theorem configuration_split {q : Fin 5} (h : Derived.SignaturePostulate q) :
 Derived.configDim D q.val=(D-q.val)+2 ∧ q.val=1 ∧ (D-q.val)+2=sigma := by
 refine ⟨rfl,Derived.one_time h,?_⟩
 rw [Derived.one_time h]
 norm_num [D_eq,sigma_eq]

/-- A coordinate split witness, not a physical selection of boundary points. -/
def positionWires : Finset (Fin 5) := univ.filter fun i => i.val<3

def boundaryWires : Finset (Fin 5) := univ\positionWires

theorem coordinate_split_counts :
 positionWires.card=D-1 ∧ boundaryWires.card=2 ∧ Disjoint positionWires boundaryWires ∧
 positionWires∪boundaryWires=univ := by decide +kernel

/-- [Named reference-sharing identification] Attach the two reference data
to regulated configuration coordinates. Their physical map/price is input. -/
structure BoundaryReferenceShared (owned : Bool) (attach : Reference → Coordinate)
 (required : ℕ → Finset Reference) (parent : Finset Reference) : Prop where
 distinct : Function.Injective attach
 configuration : ∀ i,attach i∈configurations
 parent_all : parent=univ
 requirement : ∀ n,required n=if owned=true then univ.filter (fun i => attach i∈restored n) else ∅

/-- Finite chart witness only; no physical pair of boundary data is chosen. -/
def attachment (i : Reference) : Coordinate :=
 .inr (.inr (.inl ⟨3+i.val,by have hi := i.isLt; omega⟩))

/-- **The reference-sharing contract can be met**, with or without an owned boundary: attach the two
references by `attachment`, let the parent hold both, and require each one exactly when its
coordinate is restored. The credit theorems below take the owned case, `colour_requires_nothing` the
unowned one. -/
theorem boundaryReferenceShared_attachment (owned : Bool) :
    BoundaryReferenceShared owned attachment
      (fun n => if owned = true then univ.filter (fun i => attachment i ∈ restored n) else ∅)
      univ where
  distinct := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [attachment]
  configuration := by
    intro i
    fin_cases i <;> decide +kernel
  parent_all := rfl
  requirement _ := rfl

def referenceCost : SectorMap.ReferenceCost Reference := Localization.unitEventCost

def credit (required parent : Finset Reference) : ℝ := referenceCost.value (required∩parent)

theorem restored_monotone {i j : ℕ} (h : i≤ j) : restored i⊆restored j := by
 intro c hc
 simp only [restored,RegulationForcing.eligible,id_eq,mem_sdiff,mem_filter,mem_univ,true_and] at *
 exact ⟨hc.1.trans h,hc.2⟩

theorem configuration_restored {n : ℕ} (hn : 1≤ n) : configurations⊆restored n :=
 (show configurations⊆restored 1 by decide +kernel).trans (restored_monotone hn)

theorem shared_requirements {attach : Reference → Coordinate} {required : ℕ → Finset Reference}
 {parent : Finset Reference} (h : BoundaryReferenceShared true attach required parent) :
 required 0=∅ ∧ ∀ n,1≤ n → required n=univ := by
 constructor
 · rw [h.requirement]
   simp only [ite_true]
   apply filter_eq_empty_iff.2
   intro i _ hi
   have hd : Disjoint configurations (restored 0) := by decide +kernel
   exact disjoint_left.1 hd (h.configuration i) hi
 · intro n hn
   rw [h.requirement]
   simp only [ite_true]
   apply filter_eq_self.2
   intro i _
   exact configuration_restored hn (h.configuration i)

theorem parent_price : referenceCost.value (univ : Finset Reference)=mapTerm baseline := by
 norm_num [referenceCost,Localization.unitEventCost,mapTerm,baseline]

theorem shared_credit {attach : Reference → Coordinate} {required : ℕ → Finset Reference}
 {parent : Finset Reference} (h : BoundaryReferenceShared true attach required parent) :
 credit (required 0) parent=0 ∧ ∀ n,1≤ n → credit (required n) parent=2 := by
 constructor
 · rw [(shared_requirements h).1]; simp [credit,referenceCost,Localization.unitEventCost]
 · intro n hn
   rw [(shared_requirements h).2 n hn,h.parent_all]
   norm_num [credit,referenceCost,Localization.unitEventCost]

/-- **The reference credit is Reversible Encoding metadata held by the parent.** A record's
configuration is its reference value plus the differences from it (`relational_injective`); the
differences alone do not determine it (`differences_without_reference_not_injective`), so the
reference data must be held somewhere. An owned boundary requires both references from tier one
(`shared_requirements`) and the vacuum parent holds both (`parent_all`): the record keeps only
differences and is credited one unit per reference the parent holds, `2` (`= chi` on the sphere). -/
theorem credit_is_parent_metadata {attach : Reference → Coordinate} {required : ℕ → Finset Reference}
 {parent : Finset Reference} (h : BoundaryReferenceShared true attach required parent)
 {G : Type*} [AddGroup G] [Nontrivial G] (o : Fin 5) {n : ℕ} (hn : 1 ≤ n) :
 Function.Injective (ReversibleEncoding.relational (G := G) o) ∧
 ¬ Function.Injective (fun x : Fin 5 → G => fun i : {i : Fin 5 // i ≠ o} => x i - x o) ∧
 required n ∩ parent = univ ∧ credit (required n) parent = 2 := by
 refine ⟨ReversibleEncoding.relational_injective o,
   ReversibleEncoding.differences_without_reference_not_injective o, ?_, (shared_credit h).2 n hn⟩
 rw [(shared_requirements h).2 n hn, h.parent_all, inter_self]

/-- **The credit does not depend on which configuration coordinates carry the
references.** Any two admitted attachments give the same credit at every tier, so which
configuration coordinates carry the two references (the boundary chart) does not reach the
coefficient. -/
theorem credit_independent_of_chart {attach attach' : Reference → Coordinate}
 {required required' : ℕ → Finset Reference} {parent parent' : Finset Reference}
 (h : BoundaryReferenceShared true attach required parent)
 (h' : BoundaryReferenceShared true attach' required' parent') (n : ℕ) :
 credit (required n) parent=credit (required' n) parent' := by
 rcases Nat.eq_zero_or_pos n with rfl | hn
 · rw [(shared_credit h).1,(shared_credit h').1]
 · rw [(shared_credit h).2 n hn,(shared_credit h').2 n hn]

/-- **Which records hold their interaction direction.** An owned boundary requires its two
references on configuration coordinates from tier one on (`shared_requirements`): the record
regulates them, so its interaction direction is a held datum and Toll's valid returns keep it
fixed (only the orientation reversal is invisible, `PersistenceMechanics.StateIdentity.involution_orbit_card`).
A record without an owned boundary (colour) requires no reference at any tier: nothing it holds
reads the direction, so every interaction direction is a valid return
(`ParticleConstants.MassHop.colour_carried_term`). -/
theorem colour_requires_nothing {attach : Reference → Coordinate} {required : ℕ → Finset Reference}
 {parent : Finset Reference} (h : BoundaryReferenceShared false attach required parent) (n : ℕ) :
 required n=∅ := by
 rw [h.requirement]
 simp

def mapEntry (required parent : Finset Reference) : SourcedEntry :=
 ⟨.native ⟨0⟩,.native ⟨credit required parent⟩,le_rfl,referenceCost.nonneg _⟩

theorem map_entry (required parent : Finset Reference) :
 (mapEntry required parent).events.net= -credit required parent := by
 simp [mapEntry,SourcedEntry.events,Entry.net,EventSource.events]

def fillMap (owner : Subsystem) (required parent : Finset Reference)
 (other : Subsystem → Pillar → SourcedEntry) : Subsystem → Pillar → SourcedEntry :=
 fun s p => if s=owner ∧ p=.map then mapEntry required parent else other s p

theorem filled_map (owner : Subsystem) (required parent : Finset Reference)
 (other : Subsystem → Pillar → SourcedEntry) :
 (fillMap owner required parent other owner .map).events.net= -credit required parent := by
 simpa [fillMap] using map_entry required parent

end ParticleConstants.BoundaryCredits
