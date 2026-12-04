import PMFermionConstants.SubsystemAudit

/-!
# Held-slice boundaries: counts and the reference-valuation obstruction

Tier n uses `CausalCones.cone shape (n-1) Delta`. A slice is the existing
integer ball. Its outer shell is empty at the apex; in dimension one it
has two ends, and in dimension two it has 8t (box) or 4t (diamond) sites.
The equal vertex/edge counts of an abstract polygon give Euler zero.
Identifying that polygon with the geometric shell, its connectedness, and
an S² cellulation in dimension three are separate topology obligations.

The requested NerveReading is an explicit Euler-valued NET pricing premise.
It gives cost two for S⁰ and zero for a polygon. Inclusion-exclusion alone
does not derive it: positive unit pricing of a nonempty coverage union gives
positive cost, unlike a circle's Euler characteristic. That countermodel
refutes an automatic valuation bridge, not the named signed-net premise.
No cone shape or mass is selected.
-/
set_option autoImplicit false
noncomputable section
namespace PMFermionConstants.SliceBoundary
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values PMSubstrate.PersistencePremises
open CausalCones PersistenceMechanics.LedgerSigns

/-- The shell between successive integer balls; the apex has no boundary. -/
def boundary (s : Shape) (k t : ℕ) : Finset (Coordinates k) :=
 if t=0 then ∅ else ball s k t \ ball s k (t-1)

theorem fixed_time_slice (s : Shape) (k t : ℕ) (ht : t<Delta) (x : Coordinates k) :
 (t,x)∈cone s k Delta ↔ x∈ball s k t := by
 rw [mem_cone,mem_ball]; exact and_iff_right ht

theorem apex_boundary (s : Shape) (k : ℕ) : boundary s k 0=∅ := by simp [boundary]

def origin : (k : ℕ) → Coordinates k
 | 0 => ()
 | k+1 => (0,origin k)

theorem zero_radius (s : Shape) (k : ℕ) (x : Coordinates k) :
 radius s x=0 ↔ x=origin k := by
 induction k with
 | zero => cases x; simp [radius,origin]
 | succ k ih =>
   rcases x with ⟨x,xs⟩
   cases s <;> simp [radius,origin,ih]

theorem apex_is_point (s : Shape) (k : ℕ) : ball s k 0={origin k} := by
 ext x
 rw [mem_ball,mem_singleton]
 exact (Nat.le_zero).trans (zero_radius s k x)

theorem no_spatial_boundary (s : Shape) (t : ℕ) : boundary s 0 t=∅ := by
 simp [boundary,ball]

theorem ball_mono (s : Shape) (k : ℕ) {a b : ℕ} (h : a≤b) : ball s k a⊆ball s k b := by
 intro x hx; exact (mem_ball s k b x).2 (le_trans ((mem_ball s k a x).1 hx) h)

theorem shell_card_add (s : Shape) (k : ℕ) {t : ℕ} (ht : 0<t) :
 (boundary s k t).card+(ball s k (t-1)).card=(ball s k t).card := by
 rw [boundary,ite_eq_right (by omega),card_sdiff_of_subset (ball_mono s k (by omega))]
 exact Nat.sub_add_cancel (card_le_card (ball_mono s k (by omega)))

theorem one_boundary (s : Shape) {t : ℕ} (ht : 0<t) :
 boundary s 1 t=(SubsystemAudit.sliceEnds t).image (fun x => (x,())) := by
 ext x
 rcases x with ⟨x,u⟩; cases u
 simp only [boundary,ite_eq_right (show t≠0 by omega),mem_sdiff]
 have hr : @radius s 1 (x,())=x.natAbs := by cases s <;> simp [radius]
 rw [mem_ball s 1 t,mem_ball s 1 (t-1),hr]
 simp [SubsystemAudit.sliceEnds,show t≠0 by omega]
 omega

theorem one_boundary_card (s : Shape) {t : ℕ} (ht : 0<t) : (boundary s 1 t).card=2 := by
 rw [one_boundary s ht,card_image_of_injective _ (by intro a b h; exact Prod.mk.inj h |>.1)]
 exact SubsystemAudit.slice_two_ends ht

theorem box_boundary_card {t : ℕ} (ht : 0<t) : (boundary .box 2 t).card=8*t := by
 have h := shell_card_add .box 2 ht
 rw [ball_box_two,ball_box_two] at h
 have he : t-1+1=t := by omega
 nlinarith

theorem diamond_boundary_card {t : ℕ} (ht : 0<t) : (boundary .diamond 2 t).card=4*t := by
 have h := shell_card_add .diamond 2 ht
 rw [ball_diamond_two,ball_diamond_two] at h
 have he : t-1+1=t := by omega
 nlinarith

/-- Finite abstract polygon: this is not yet an incidence map onto the shell. -/
def polygonCells (vertices : ℕ) : Finset (Fin vertices ⊕ Fin vertices) := univ

def polygonDegree {n : ℕ} : Fin n ⊕ Fin n → ℕ
 | .inl _ => 0
 | .inr _ => 1

theorem polygon_euler (n : ℕ) : eulerCells polygonDegree (polygonCells n)=0 := by
 simp [eulerCells,polygonCells,Fintype.sum_sum_type,polygonDegree]

theorem ends_euler {t : ℕ} (ht : 0<t) :
 eulerCells (fun _ : ℤ => 0) (SubsystemAudit.sliceEnds t)=2 := by
 simp [eulerCells,SubsystemAudit.slice_two_ends ht]

/-- [Named net-pricing premise] The boundary reference account is the
cellular Euler valuation. This is additional to inclusion-exclusion, which
by itself supplies neither a nerve/cell correspondence nor this price. -/
def NerveReading {Cell : Type*} (net : ℤ) (cells : Finset Cell)
 (degree : Cell → ℕ) : Prop := net=eulerCells degree cells

theorem cycle_net_zero {net : ℤ} (n : ℕ)
 (h : NerveReading net (polygonCells n) polygonDegree) : net=0 := by
 exact h.trans (polygon_euler n)

theorem ends_net_two {net : ℤ} {t : ℕ} (ht : 0<t)
 (h : NerveReading net (SubsystemAudit.sliceEnds t) (fun _ => 0)) : net=2 :=
 h.trans (ends_euler ht)

/-- Separate positive union valuation, used only as a counterexample to
claiming that inclusion-exclusion forces the Euler-valued net premise. -/
def UnitReferenceUnionReading {Cell Ref : Type*} [DecidableEq Cell] [DecidableEq Ref]
 (cells : Finset Cell) (degree : Cell → ℕ) (coverage : Cell → Finset Ref) : Prop :=
 NerveReading ((cells.biUnion coverage).card:ℤ) cells degree

theorem nonempty_coverage_positive {Cell Ref : Type*} [DecidableEq Cell] [DecidableEq Ref]
 (cells : Finset Cell) (coverage : Cell → Finset Ref)
 (h : (cells.biUnion coverage).Nonempty) : 0<((cells.biUnion coverage).card:ℤ) := by
 exact_mod_cast card_pos.mpr h

theorem cycle_positive_union_reading_impossible {Ref : Type*} [DecidableEq Ref] (n : ℕ)
 (coverage : (Fin n ⊕ Fin n) → Finset Ref)
 (h : ((polygonCells n).biUnion coverage).Nonempty) :
 ¬UnitReferenceUnionReading (polygonCells n) polygonDegree coverage := by
 intro hn
 have hp := nonempty_coverage_positive (polygonCells n) coverage h
 rw [hn,polygon_euler] at hp
 omega

/-- Positive unit-address cost really does obey the existing full
inclusion-exclusion theorem, so inclusion-exclusion alone cannot select
Euler pricing. The alternating terms here are intersections, not cells. -/
theorem unit_price_inclusion_exclusion {Cell Ref : Type*}
 [DecidableEq Cell] [DecidableEq Ref] (cells : Finset Cell) (coverage : Cell → Finset Ref) :
 ((cells.biUnion coverage).card:ℤ)=
 ∑ t : cells.powerset.filter (·.Nonempty),(-1:ℤ)^(t.val.card+1) •
   ((t.val.inf' (mem_filter.mp t.property).2 coverage).card:ℤ) := by
 apply finite_inclusion_exclusion (fun s : Finset Ref => (s.card:ℤ)) (by simp)
 intro A B hd
 simp [card_union_of_disjoint hd]

theorem two_disjoint_references :
 UnitReferenceUnionReading (univ : Finset (Fin 2)) (fun _ => 0) (fun i => {i}) := by
 unfold UnitReferenceUnionReading NerveReading eulerCells
 decide +kernel

/-- A sphere's Euler price would require a cellulation with this relation;
`euler_two_dimensional` alone does not supply the relation or a price. -/
theorem sphere_euler_form {V E F : ℕ} (h : (V:ℤ)-E+F=2) :
 (∑ i : Fin 3,(-1:ℤ)^i.val * (![V,E,F] i:ℕ))=2 := by
 rw [←euler_two_dimensional]; exact h

/-- The same unit coverage union has cost three, not the Euler of a circle. -/
theorem coverage_union_not_alternating_cells :
 ((({0,1}:Finset ℕ)∪{1,2}).card:ℤ)=3 ∧
 eulerCells polygonDegree (polygonCells 3)=0 := by
 exact ⟨by decide +kernel,polygon_euler 3⟩

/-- Supporting-normal index counts, not an unproved geometric cellulation. -/
def facetNormalCount : Shape → ℕ → ℕ
 | .box,k => 2*k
 | .diamond,k => 2^k

theorem facet_counts : facetNormalCount .box 2=4 ∧ facetNormalCount .diamond 2=4 ∧
 facetNormalCount .box 3=6 ∧ facetNormalCount .diamond 3=8 := by decide +kernel

theorem facets_shape_dependent : facetNormalCount .box 3≠facetNormalCount .diamond 3 := by decide +kernel

/-- The existing type separation is reused; no interface Euler is an end. -/
theorem end_is_spacetime_A (t : ℕ) (x : ℤ) :
 SubsystemAudit.candidateOwner (.heldEnd t x)=.A := SubsystemAudit.candidate_is_A t x

end PMFermionConstants.SliceBoundary
