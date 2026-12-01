import PMKAutomaton.SectorCharge
import PMAction.ColourRegister
import PMAction.VacuumSplit
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Typed modes on separate spacetime and internal D4 factors

`Mode c` is the finite carrier-basis realization of
Sites tensor InternalCarrier c tensor GenerationKey. `requestedOrder` gives
that factor order. Sites is the existing eight-component spinor/wall space;
the eight internal minimal vectors remain full carrier labels, without an
antipodal-odd restriction. The class c selects an internal triality frame,
not a second generation index. One existing key chart is used for all types.

The Clifford map annihilates internal directions, and the aligned root shifts
have no internal displacement. EP's TypedModesBridge certifies the actual
reference placement (2,0,0,0) in the aligned internal D4. No Dirac component is
identified with one of those four internal axes. SectorCharge's raw carrier
readout is reused; its odd coordinate isometry is not used for the new states.

`liftInternal` constructs A tensor 1 for every finite external operator. It
preserves unitarity and commutes with all internal operators by ColourRegister.
The named Wilson/root, graded spin, coin and mass instances are these extensions,
not a proof that the old internal-axis Dirac placement already had this form.
The spin component is distinct from the full clock group's geometric action
on keys or internal frames. Supplied on-site paths are covered by the general
lift; CoinWall did not select a physical coin. Literal wall-dependent Q/L/u/d/
nu/e labels change under a wall hop. The conserved type is their internal
right-species refinement; electric charge is the same on its two wall partners.

Per-type carrier rates, a common incidence identification, stationary pricing
and independent Economy optimization are explicit hypotheses. Economy selects
the existing resonance in each such sector. The type-restricted mass has an
occupied nonzero kernel and determinant zero, and zero is an attained lower
bound of its squared-mass spectrum. Type-dependent inputs give a controlled
sum M_t tensor P_t, rather than one shared A tensor 1; it still commutes with
species and charge. A shared flip would require equal cycle products. The
real lazy branch needs the existing positive-real-product premise; its offset
changes the zero's wall, not its charge. No rates or measured masses are chosen.

The statements concern the supplied first-order light operator. The physical
sector admission, its identification with the full KA coin, and the event/rate
law remain open. The previous internal-axis Dirac realization is retained as
a conflict record: its explicit lepton-to-colour entry is not charge-equivariant,
in agreement with ColourRegister.colour_not_on_axes. It is not silently identified
with this typed space.
-/

noncomputable section
namespace PMKAutomaton.TypedModes
open Matrix PMAction PMConstants
open scoped Kronecker ComplexOrder

abbrev InternalCarrier (c : Fin 3) := CarrierEvents.Carrier c
abbrev Vec3 := Fin 3 → ℂ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ

def RightSpecies (t : RequirementTable.Ty) : Prop := t=.u ∨ t=.d ∨ t=.n ∨ t=.e
abbrev species (c : Fin 3) := SectorCharge.type c
abbrev electric (c : Fin 3) := SectorCharge.charge c

def typeProjector (c : Fin 3) (t : RequirementTable.Ty) : Matrix (InternalCarrier c) (InternalCarrier c) ℂ :=
 diagonal (fun v=>if species c v=t then 1 else 0)
def chargeOperator (c : Fin 3) : Matrix (InternalCarrier c) (InternalCarrier c) ℂ :=
 diagonal (fun v=>(electric c v:ℂ))
def typeCharge (t : RequirementTable.Ty) : ℚ :=
 RequirementTable.packetHypercharge CarrierRepresentation.carrierStandard t/2

/-- Internal carrier labels are an independent factor, not the odd carrier
image of a Dirac spinor. This lift is defined for every finite external space. -/
def liftInternal {X : Type*} [Fintype X] [DecidableEq X]
 (c : Fin 3) (A : Matrix X X ℂ) := A ⊗ₖ (1 : Matrix (InternalCarrier c) (InternalCarrier c) ℂ)

theorem lift_commutes {X : Type*} [Fintype X] [DecidableEq X]
 (c : Fin 3) (A : Matrix X X ℂ) (B : Matrix (InternalCarrier c) (InternalCarrier c) ℂ) :
 liftInternal c A*((1 : Matrix X X ℂ) ⊗ₖ B)=((1 : Matrix X X ℂ) ⊗ₖ B)*liftInternal c A :=
 ColourRegister.factor_commutes A B

theorem lift_unitary {X : Type*} [Fintype X] [DecidableEq X]
 (c : Fin 3) (A : Matrix X X ℂ) (hA : A∈unitary _) : liftInternal c A∈unitary _ :=
 Matrix.kronecker_mem_unitary hA (by simp)

theorem type_projector (c : Fin 3) (t : RequirementTable.Ty) :
 typeProjector c t*typeProjector c t=typeProjector c t := by
 ext v w
 simp only [typeProjector,diagonal_mul_diagonal,diagonal_apply]
 split_ifs <;> simp_all

/-- Pure tensor amplitudes in finite carrier bases. -/
def tensor {X Y : Type*} (ψ : X → ℂ) (χ : Y → ℂ) : X × Y → ℂ := fun p=>ψ p.1*χ p.2

theorem tensor_action {X Y : Type*} [Fintype X] [Fintype Y]
 (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) (ψ : X → ℂ) (χ : Y → ℂ) :
 (A ⊗ₖ B)*ᵥtensor ψ χ=tensor (A*ᵥψ) (B*ᵥχ) := by
 ext ⟨i,j⟩
 simp only [tensor,Matrix.mulVec,dotProduct,kroneckerMap_apply,Fintype.sum_prod_type]
 rw [Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro k hk
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro l hl
 ring

theorem tensor_ne_zero {X Y : Type*} (ψ : X → ℂ) (χ : Y → ℂ) (hψ : ψ≠0) (hχ : χ≠0) :
 tensor ψ χ≠0 := by
 obtain ⟨i,hi⟩ := Function.ne_iff.mp hψ
 obtain ⟨j,hj⟩ := Function.ne_iff.mp hχ
 intro he
 exact mul_ne_zero hi hj (congrFun he (i,j))

theorem type_nonempty (c : Fin 3) (t : RequirementTable.Ty) (ht : RightSpecies t) :
 ∃ v : InternalCarrier c,species c v=t := by
 have h : ∃ w : CarrierRepresentation.V,CarrierRepresentation.rightType w=t := by
  rcases ht with rfl | rfl | rfl | rfl <;> decide +kernel
 obtain ⟨w,hw⟩ := h
 refine ⟨(SectorCharge.toVector c).symm w,?_⟩
 change CarrierRepresentation.rightType ((SectorCharge.toVector c) ((SectorCharge.toVector c).symm w))=t
 rw [Equiv.apply_symm_apply,hw]

theorem charge_of_type (c : Fin 3) (t : RequirementTable.Ty) (v : InternalCarrier c)
 (hv : species c v=t) : electric c v=typeCharge t := by
 change RequirementTable.packetHypercharge CarrierRepresentation.carrierStandard (species c v)/2=_
 rw [hv]
 rfl

theorem charge_table : typeCharge .u=2/3 ∧ typeCharge .d= -1/3 ∧
 typeCharge .n=0 ∧ typeCharge .e= -1 := by decide +kernel

theorem basis_properties (c : Fin 3) (t : RequirementTable.Ty) (v : InternalCarrier c)
 (hv : species c v=t) :
 typeProjector c t*ᵥPi.single v 1=Pi.single v 1 ∧
 chargeOperator c*ᵥPi.single v 1=(typeCharge t:ℂ) • Pi.single v 1 := by
 have hq := charge_of_type c t v hv
 constructor <;> ext w <;> by_cases h : w=v <;>
  simp [typeProjector,chargeOperator,Matrix.mulVec_diagonal,Pi.single_apply,h,hv,hq]

def massType (c : Fin 3) (t : RequirementTable.Ty) (M : Mat3) := M ⊗ₖ typeProjector c t

/-- The kernel witness lies inside the type projector's range; it is not a
spurious zero on another species that this projector annihilates. -/
theorem typed_zero {X : Type*} [Fintype X] [DecidableEq X] (c : Fin 3) (t : RequirementTable.Ty) (ht : RightSpecies t)
 (M : Matrix X X ℂ) (z : X → ℂ) (hz : z≠0) (hM : M*ᵥz=0) :
 ∃ ψ : X × InternalCarrier c → ℂ,ψ≠0 ∧
 ((1 : Matrix X X ℂ) ⊗ₖ typeProjector c t)*ᵥψ=ψ ∧ (M ⊗ₖ typeProjector c t)*ᵥψ=0 ∧
 ((1 : Matrix X X ℂ) ⊗ₖ chargeOperator c)*ᵥψ=(typeCharge t:ℂ) • ψ := by
 obtain ⟨v,hv⟩ := type_nonempty c t ht
 have hb : (Pi.single v 1 : InternalCarrier c → ℂ)≠0 := by
  intro h
  have := congrFun h v
  simp at this
 refine ⟨tensor z (Pi.single v 1),tensor_ne_zero _ _ hz hb,?_,?_,?_⟩
 · rw [tensor_action,Matrix.one_mulVec,(basis_properties c t v hv).1]
 · rw [tensor_action,hM]
   ext p
   simp [tensor]
 · rw [tensor_action,Matrix.one_mulVec,(basis_properties c t v hv).2]
   ext p
   simp [tensor,Pi.smul_apply,smul_eq_mul]
   ring

/-- Determinant zero also holds after restricting to the occupied type,
where the projector becomes identity and there are no spectator zero blocks. -/
abbrev TypeCarrier (c : Fin 3) (t : RequirementTable.Ty) := {v : InternalCarrier c // species c v=t}
def restrictedMass (c : Fin 3) (t : RequirementTable.Ty) (M : Mat3) :=
 M ⊗ₖ (1 : Matrix (TypeCarrier c t) (TypeCarrier c t) ℂ)

theorem restricted_det_zero (c : Fin 3) (t : RequirementTable.Ty) (ht : RightSpecies t)
 (M : Mat3) (z : Vec3) (hz : z≠0) (hM : M*ᵥz=0) : (restrictedMass c t M).det=0 := by
 obtain ⟨v,hv⟩ := type_nonempty c t ht
 let w : TypeCarrier c t := ⟨v,hv⟩
 letI : Nonempty (TypeCarrier c t) := ⟨w⟩
 apply Matrix.exists_mulVec_eq_zero_iff.mp
 have hb : (Pi.single w 1 : TypeCarrier c t → ℂ)≠0 := by
  intro h
  have := congrFun h w
  simp at this
 refine ⟨tensor z (Pi.single w 1),tensor_ne_zero _ _ hz hb,?_⟩
 rw [restrictedMass,tensor_action,hM]
 ext p
 simp [tensor]

/-- A resonant flip gives a genuine kernel even for zero cycle product;
no nonzero-rate condition is imposed merely to use the division formula. -/
theorem resonance_kernel (δ : ℂ) (d k : Vec3) (hδ : δ^3= -(k 0*k 1*k 2)) :
 ∃ z : Vec3,z≠0 ∧ DetunedWire.detunedWireOperator δ d k*ᵥz=0 := by
 apply Matrix.exists_mulVec_eq_zero_iff.mpr
 rw [DetunedWire.det_detunedWireOperator,hδ]
 ring

/-- Economy is applied separately to each supplied type sector. Prices,
flip freedom, nonzero reference carriers and selected states are explicit. -/
structure EconomyPerType (d k : RequirementTable.Ty → Vec3)
 (δ : RequirementTable.Ty → ℂ) (z : RequirementTable.Ty → Vec3) where
 price : RequirementTable.Ty → ℂ → Vec3 → ℝ
 beta : ℝ
 beta_pos : 0<beta
 reference_nonzero : ∀ t,RightSpecies t → ∀i,d t i≠0
 nonnegative : ∀ t,RightSpecies t → ∀a v,0≤price t a v
 zero_iff : ∀ t,RightSpecies t → ∀a v,price t a v=0 ↔ DetunedWire.detunedWireOperator a (d t) (k t)*ᵥv=0
 state_nonzero : ∀ t,RightSpecies t → z t≠0
 selected : ∀ t,RightSpecies t → ∀a v,v≠0 →
  Real.exp (-beta*price t a v)≤Real.exp (-beta*price t (δ t) (z t))

theorem economy_kernel {d k : RequirementTable.Ty → Vec3} {δ : RequirementTable.Ty → ℂ}
 {z : RequirementTable.Ty → Vec3} (h : EconomyPerType d k δ z)
 (t : RequirementTable.Ty) (ht : RightSpecies t) :
 DetunedWire.detunedWireOperator (δ t) (d t) (k t)*ᵥz t=0 ∧
 (δ t)^3= -(k t 0*k t 1*k t 2) := by
 have hM := (OtherWallStationary.economy_selects (d t) (k t) (h.reference_nonzero t ht)
  (h.price t) (h.nonnegative t ht) (h.zero_iff t ht) h.beta h.beta_pos (δ t) (z t)).mp (h.selected t ht)
 exact ⟨hM,OtherWallStationary.selected_flip (d t) (k t) (h.reference_nonzero t ht)
  (δ t) (z t) (h.state_nonzero t ht) hM⟩

/-- A supplied physical-sector operator uses the same incidence chart for
all types and equals the existing scalar light operator in that chart. -/
def SameIncidence (L : RequirementTable.Ty → Mat3) (d k : RequirementTable.Ty → Vec3)
 (δ : RequirementTable.Ty → ℂ) : Prop :=
 ∀ t,RightSpecies t → L t=DetunedWire.detunedWireOperator (δ t) (d t) (k t)

theorem per_type_economy (c : Fin 3) (L : RequirementTable.Ty → Mat3)
 (d k : RequirementTable.Ty → Vec3) (δ : RequirementTable.Ty → ℂ) (z : RequirementTable.Ty → Vec3)
 (hchart : SameIncidence L d k δ) (h : EconomyPerType d k δ z) :
 ∀ t,RightSpecies t → (restrictedMass c t (L t)).det=0 ∧
 ∃ ψ : Fin 3 × InternalCarrier c → ℂ,ψ≠0 ∧
 ((1 : Mat3) ⊗ₖ typeProjector c t)*ᵥψ=ψ ∧ massType c t (L t)*ᵥψ=0 ∧
 ((1 : Mat3) ⊗ₖ chargeOperator c)*ᵥψ=(typeCharge t:ℂ) • ψ := by
 intro t ht
 have hM : L t*ᵥz t=0 := by rw [hchart t ht]; exact (economy_kernel h t ht).1
 exact ⟨restricted_det_zero c t ht (L t) (z t) (h.state_nonzero t ht) hM,
  typed_zero c t ht (L t) (z t) (h.state_nonzero t ht) hM⟩


/-- Zero is an attained lower bound of the squared-mass spectrum, not just
a determinant of a space with excluded species. -/
theorem per_type_lowest_squared_mass (c : Fin 3) (L : RequirementTable.Ty → Mat3)
 (d k : RequirementTable.Ty → Vec3) (δ : RequirementTable.Ty → ℂ) (z : RequirementTable.Ty → Vec3)
 (hchart : SameIncidence L d k δ) (h : EconomyPerType d k δ z) :
 ∀ t,RightSpecies t →
 ((restrictedMass c t (L t))ᴴ*restrictedMass c t (L t)).PosSemidef ∧
 ∃ ψ : Fin 3 × TypeCarrier c t → ℂ,ψ≠0 ∧
 ((restrictedMass c t (L t))ᴴ*restrictedMass c t (L t))*ᵥψ=0 := by
 intro t ht
 obtain ⟨v,hv⟩ := type_nonempty c t ht
 letI : Nonempty (TypeCarrier c t) := ⟨⟨v,hv⟩⟩
 obtain ⟨ψ,hψ,hM⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (per_type_economy c L d k δ z hchart h t ht).1
 refine ⟨Matrix.posSemidef_conjTranspose_mul_self _,ψ,hψ,?_⟩
 rw [← Matrix.mulVec_mulVec,hM,Matrix.mulVec_zero]

/-- The coherent mass block includes the other-wall zero and its reference
partner; the right-null state is killed without supplying an offset phase. -/
theorem typed_coherent_zero (c : Fin 3) (t : RequirementTable.Ty) (ht : RightSpecies t)
 (M : Mat3) (z : Vec3) (hz : z≠0) (hM : M*ᵥz=0) :
 ∃ ψ : (Fin 3 ⊕ Fin 3) × InternalCarrier c → ℂ,ψ≠0 ∧
 ((1 : Matrix (Fin 3 ⊕ Fin 3) _ ℂ) ⊗ₖ typeProjector c t)*ᵥψ=ψ ∧
 (OtherWallStationary.lightBlock M ⊗ₖ typeProjector c t)*ᵥψ=0 ∧
 ((1 : Matrix (Fin 3 ⊕ Fin 3) _ ℂ) ⊗ₖ chargeOperator c)*ᵥψ=(typeCharge t:ℂ) • ψ := by
 have hz' : (Sum.elim z 0 : Fin 3 ⊕ Fin 3 → ℂ)≠0 := by
  intro he
  apply hz
  funext i
  exact congrFun he (.inl i)
 have hM' : OtherWallStationary.lightBlock M*ᵥ(Sum.elim z 0 : Fin 3 ⊕ Fin 3 → ℂ)=0 := by
  rw [OtherWallStationary.lightBlock,Matrix.fromBlocks_mulVec]
  simp [hM]
 exact typed_zero c t ht _ _ hz' hM'



def rightTypes : Finset RequirementTable.Ty := {.u,.d,.n,.e}
theorem mem_rightTypes (t : RequirementTable.Ty) : t∈rightTypes ↔ RightSpecies t := by
 simp [rightTypes,RightSpecies,or_assoc]

theorem projector_product (c : Fin 3) (s t : RequirementTable.Ty) :
 typeProjector c s*typeProjector c t=if s=t then typeProjector c t else 0 := by
 ext v w
 simp only [typeProjector,diagonal_mul_diagonal,diagonal_apply]
 split_ifs <;> simp_all

def controlledMass (c : Fin 3) (L : RequirementTable.Ty → Mat3) :=
 ∑ t ∈ rightTypes,massType c t (L t)

theorem massType_commutes (c : Fin 3) (t s : RequirementTable.Ty) (M : Mat3) :
 massType c t M*((1 : Mat3) ⊗ₖ chargeOperator c)=
   ((1 : Mat3) ⊗ₖ chargeOperator c)*massType c t M ∧
 massType c t M*((1 : Mat3) ⊗ₖ typeProjector c s)=
   ((1 : Mat3) ⊗ₖ typeProjector c s)*massType c t M := by
 constructor <;> simp only [massType,← mul_kronecker_mul,mul_one,one_mul]
 · congr 1
   ext v w
   by_cases h:v=w
   · subst w; simp [typeProjector,chargeOperator,diagonal_apply,mul_comm]
   · simp [typeProjector,chargeOperator,diagonal_apply,h]
 · rw [projector_product,projector_product]
   by_cases h:t=s
   · subst s; simp
   · simp [h,Ne.symm h]

theorem controlled_commutes (c : Fin 3) (L : RequirementTable.Ty → Mat3) (s : RequirementTable.Ty) :
 controlledMass c L*((1 : Mat3) ⊗ₖ chargeOperator c)=
   ((1 : Mat3) ⊗ₖ chargeOperator c)*controlledMass c L ∧
 controlledMass c L*((1 : Mat3) ⊗ₖ typeProjector c s)=
   ((1 : Mat3) ⊗ₖ typeProjector c s)*controlledMass c L := by
 constructor <;> simp only [controlledMass,Finset.sum_mul,Finset.mul_sum] <;>
  apply Finset.sum_congr rfl
 · intro t ht; exact (massType_commutes c t s _).1
 · intro t ht; exact (massType_commutes c t s _).2

theorem controlled_on_type (c : Fin 3) (L : RequirementTable.Ty → Mat3)
 (t : RequirementTable.Ty) (ht : RightSpecies t) :
 controlledMass c L*((1 : Mat3) ⊗ₖ typeProjector c t)=massType c t (L t) := by
 simp only [controlledMass,Finset.sum_mul,massType,← mul_kronecker_mul,mul_one]
 rw [Finset.sum_eq_single t]
 · rw [projector_product,if_pos rfl]
 · intro s hs hst
   rw [projector_product,if_neg hst]
   simp
 · intro hnot
   exact False.elim (hnot ((mem_rightTypes t).mpr ht))

theorem controlled_type_zero (c : Fin 3) (L : RequirementTable.Ty → Mat3)
 (t : RequirementTable.Ty) (ht : RightSpecies t) (ψ : Fin 3 × InternalCarrier c → ℂ)
 (hp : ((1 : Mat3) ⊗ₖ typeProjector c t)*ᵥψ=ψ) (hM : massType c t (L t)*ᵥψ=0) :
 controlledMass c L*ᵥψ=0 := by
 rw [← hp,Matrix.mulVec_mulVec,controlled_on_type c L t ht]
 exact hM

/-- Independent Economy optimizations need not be jointly realizable with
one shared flip: the four cycle products must then agree. -/
theorem shared_flip_requires_equal_products {d k : RequirementTable.Ty → Vec3}
 {δ : RequirementTable.Ty → ℂ} {z : RequirementTable.Ty → Vec3}
 (h : EconomyPerType d k δ z) (s t : RequirementTable.Ty)
 (hs : RightSpecies s) (ht : RightSpecies t) (he : δ s=δ t) :
 k s 0*k s 1*k s 2=k t 0*k t 1*k t 2 := by
 have h1 := (economy_kernel h s hs).2
 have h2 := (economy_kernel h t ht).2
 rw [he] at h1
 exact neg_injective (h1.symm.trans h2)


/-- Each declared species contributes an occupied zero of the whole
controlled first-order mass operator. The four results share one chart. -/
theorem all_species_zero (c : Fin 3) (L : RequirementTable.Ty → Mat3)
 (d k : RequirementTable.Ty → Vec3) (δ : RequirementTable.Ty → ℂ) (z : RequirementTable.Ty → Vec3)
 (hchart : SameIncidence L d k δ) (h : EconomyPerType d k δ z) :
 ∀ t,RightSpecies t → (L t).det=0 ∧ (restrictedMass c t (L t)).det=0 ∧
 ∃ ψ : Fin 3 × InternalCarrier c → ℂ,ψ≠0 ∧
 ((1 : Mat3) ⊗ₖ typeProjector c t)*ᵥψ=ψ ∧ controlledMass c L*ᵥψ=0 ∧
 ((1 : Mat3) ⊗ₖ chargeOperator c)*ᵥψ=(typeCharge t:ℂ) • ψ := by
 intro t ht
 have hM : L t*ᵥz t=0 := by rw [hchart t ht]; exact (economy_kernel h t ht).1
 have hd : (L t).det=0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨z t,h.state_nonzero t ht,hM⟩
 obtain ⟨hdet,ψ,hψ,hp,hm,hq⟩ := per_type_economy c L d k δ z hchart h t ht
 exact ⟨hd,hdet,ψ,hψ,hp,controlled_type_zero c L t ht ψ hp hm,hq⟩

/-- The existing real lazy flip branch needs a positive real cycle product.
Neither reality nor independent per-type flip freedom follows from the axes. -/
theorem lazy_flip_value {d k : RequirementTable.Ty → Vec3} {δ : RequirementTable.Ty → ℂ}
 {z : RequirementTable.Ty → Vec3} (h : EconomyPerType d k δ z)
 (t : RequirementTable.Ty) (ht : RightSpecies t) (a r : ℝ) (ha : 0<a)
 (hr : δ t=(r:ℂ)) (hk : k t 0*k t 1*k t 2=(a:ℂ)) : r= -a^((1:ℝ)/3) := by
 have he := (economy_kernel h t ht).2
 rw [hr,hk] at he
 have he' : r^3= -a := by exact_mod_cast he
 exact OtherWallFlipEvent.lazy_root a r ha he'

/-- A retained lazy offset changes the wall of the zero, not its internal
species or electric charge. Reuse the existing adjoint-null construction. -/
theorem typed_lazy_zero (c : Fin 3) (t : RequirementTable.Ty) (ht : RightSpecies t)
 (M : Mat3) (hdet : M.det=0) (offset : ℂ) :
 ∃ ψ : (Fin 3 ⊕ Fin 3) × InternalCarrier c → ℂ,ψ≠0 ∧
 ((1 : Matrix (Fin 3 ⊕ Fin 3) _ ℂ) ⊗ₖ typeProjector c t)*ᵥψ=ψ ∧
 ((fromBlocks (offset • (1 : Mat3)) Mᴴ M 0) ⊗ₖ typeProjector c t)*ᵥψ=0 ∧
 ((1 : Matrix (Fin 3 ⊕ Fin 3) _ ℂ) ⊗ₖ chargeOperator c)*ᵥψ=(typeCharge t:ℂ) • ψ := by
 have hd : Mᴴ.det=0 := by rw [Matrix.det_conjTranspose,hdet]; simp
 obtain ⟨y,hy,hMy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
 have hy' : (Sum.elim 0 y : Fin 3 ⊕ Fin 3 → ℂ)≠0 := by
  intro he
  apply hy
  funext i
  exact congrFun he (.inr i)
 exact typed_zero c t ht _ _ hy' (OtherWallFlipEvent.offset_zero_mode offset M y hMy)


/-- Clifford sees only the spacetime projection. -/
theorem clifford_internal_zero (z : ClockRing.V) (hz : ClockSymmetry.sectorProjection z=0) :
 AlignedSpinLift.clifford z=0 := by
 have h0 := congrFun hz 0
 have h5 := congrFun hz 5
 have h6 := congrFun hz 6
 have h7 := congrFun hz 7
 norm_num [ClockSymmetry.sectorProjection,ClockSymmetry.projectorMatrix,Matrix.mulVec,
  dotProduct,Fin.sum_univ_eight] at h0 h5 h6 h7
 have z0 : z 0=0 := by omega
 have z5 : z 5=0 := by omega
 have z6 : z 6=0 := by omega
 have z7 : z 7=0 := by omega
 simp [AlignedSpinLift.clifford,ClockSymmetry.chart,ClockSymmetry.chartMatrix,Matrix.mulVec,
  dotProduct,Fin.sum_univ_eight,Fin.sum_univ_three,z0,z5,z6,z7]

theorem clifford_ignores_internal (x z : ClockRing.V) (hz : ClockSymmetry.sectorProjection z=0) :
 AlignedSpinLift.clifford (x+z)=AlignedSpinLift.clifford x := by
 rw [AlignedSpinLift.clifford_add,clifford_internal_zero z hz,add_zero]

theorem root_has_no_internal_step (r : AlignedRootWalk.Root) :
 ClockSymmetry.internalProjection r.val=0 := by
 have hs := List.mem_toFinset.mp r.property
 have hr := (List.mem_filter.mp hs).1
 have he := (ClockSymmetry.projector_root_sectors _ hr).1.mpr hs
 simp [ClockSymmetry.internalProjection,he]

abbrev GenerationKey := ClockSymmetry.NonzeroKey
/-- One common, existing key chart is used for every species. -/
def keyEquiv : Fin 3 ≃ GenerationKey := Equiv.ofBijective GenerationClock.key (by decide +kernel)
abbrev External := ConcreteFermion.Sites × GenerationKey
abbrev Mode (c : Fin 3) := External × InternalCarrier c
abbrev State (c : Fin 3) := Mode c → ℂ

def requestedOrder (c : Fin 3) : Mode c ≃ ConcreteFermion.Sites × (InternalCarrier c × GenerationKey) where
 toFun p := (p.1.1,(p.2,p.1.2))
 invFun p := ((p.1,p.2.2),p.2.1)
 left_inv p := by rcases p with ⟨⟨s,g⟩,v⟩; rfl
 right_inv p := by rcases p with ⟨s,v,g⟩; rfl

theorem mode_card (c : Fin 3) : Fintype.card (Mode c)=192 := by
 have hk : Fintype.card GenerationKey=3 := by decide +kernel
 simp [Mode,External,Fintype.card_prod,CarrierEvents.carrier_card,hk]

def onSites (c : Fin 3) (A : Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ) :=
 liftInternal c (A ⊗ₖ (1 : Matrix GenerationKey GenerationKey ℂ))

theorem onSites_internal_free (c : Fin 3) (A : Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ)
 (i j : External) (v w : InternalCarrier c) (h : v≠w) : onSites c A (i,v) (j,w)=0 := by
 simp [onSites,liftInternal,kroneckerMap_apply,Matrix.one_apply,h]

/-- This is an internal carrier reference, independent of the spacetime
Dirac polarizations. Its placement in E8 is certified downstream in EP. -/
abbrev internalReference : InternalCarrier 0 := SectorCharge.nu

theorem reference_axis : CarrierEvents.vector internalReference=![2,0,0,0] ∧
 SectorCharge.axis 0 internalReference=0 := by decide +kernel


theorem onSites_entry (c : Fin 3) (A : Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ)
 (s t : ConcreteFermion.Sites) (g h : GenerationKey) (v w : InternalCarrier c) :
 onSites c A ((s,g),v) ((t,h),w)=if g=h ∧ v=w then A s t else 0 := by
 simp only [onSites,liftInternal,kroneckerMap_apply,Matrix.one_apply]
 by_cases hg:g=h <;> by_cases hv:v=w <;> simp [hg,hv]

theorem onSites_unitary (c : Fin 3) (A : Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ)
 (hA : A∈unitary _) : onSites c A∈unitary _ :=
 lift_unitary c _ (Matrix.kronecker_mem_unitary hA (by simp))

theorem beta_alpha_internal_free (c : Fin 3) (i j : External)
 (v w : InternalCarrier c) (h : v≠w) :
 onSites c VacuumSplit.beta8 (i,v) (j,w)=0 ∧
 ∀ a : Fin 3,onSites c (fromBlocks (ConcreteFermion.alpha a) 0 0 (ConcreteFermion.alpha a)) (i,v) (j,w)=0 :=
 ⟨onSites_internal_free c _ i j v w h,fun _=>onSites_internal_free c _ i j v w h⟩


/-- The canonical spin representation, with the internal carrier untouched. -/
def spinLift (c : Fin 3) (p : AlignedSpinLift.PositiveCover) :=
 onSites c (AlignedSpinLift.representation p).val

def wilsonHamiltonian (c : Fin 3) (a : Fin 3 → ℝ) (m0 : ℝ) (k : Fin 3 → ℝ) :=
 onSites c (WilsonRoots.rootHamiltonian a m0 k)

def fixedHamiltonian (c : Fin 3) (k : Fin 3 → ℝ) :=
 wilsonHamiltonian c FixedWalk.fixedRates FixedWalk.fixedWilsonPoint k

def wilsonOnsite (c : Fin 3) (m0 : ℝ) := onSites c (WilsonRoots.onsite m0)

/-- A supplied on-site coin is lifted without choosing its event law. -/
def coinLift (c : Fin 3) (coin : ℝ → Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ) (t : ℝ) :=
 onSites c (coin t)

theorem coinLift_unitary (c : Fin 3) (coin : ℝ → Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ)
 (h : ∀t,coin t∈unitary _) (t : ℝ) : coinLift c coin t∈unitary _ :=
 onSites_unitary c _ (h t)

def wilsonWalk (c : Fin 3) (q : ℕ) [NeZero q] (rate : AlignedRootWalk.Root → ℝ)
 (coin : ℝ → Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ) (t : ℝ) :=
 liftInternal c (SpinRootFamily.walk WilsonRoots.family q rate coin t)

theorem wilsonWalk_unitary (c : Fin 3) (q : ℕ) [NeZero q] (rate : AlignedRootWalk.Root → ℝ)
 (coin : ℝ → Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ) (h : ∀t,coin t∈unitary _) (t : ℝ) :
 wilsonWalk c q rate coin t∈unitary _ :=
 lift_unitary c _ (SpinRootFamily.walk_unitary _ q rate coin h t)

/-- The statement applies to all existing finite address walks and all on-site
matrices, including supplied CoinWall paths. The factorisation is the constructed
extension; it does not derive a physical coin or identify the old odd isometry. -/
theorem operator_preserves_charge_and_species {X : Type*} [Fintype X] [DecidableEq X]
 (c : Fin 3) (A : Matrix X X ℂ) (t : RequirementTable.Ty) :
 liftInternal c A*((1 : Matrix X X ℂ) ⊗ₖ chargeOperator c)=
   ((1 : Matrix X X ℂ) ⊗ₖ chargeOperator c)*liftInternal c A ∧
 liftInternal c A*((1 : Matrix X X ℂ) ⊗ₖ typeProjector c t)=
   ((1 : Matrix X X ℂ) ⊗ₖ typeProjector c t)*liftInternal c A :=
 ⟨lift_commutes c A _,lift_commutes c A _⟩

/-- Literal wall-dependent Q/L/u/d/nu/e labels are not conserved by a wall
hop. The conserved type is the internal right-species refinement. -/
def wallType (c : Fin 3) (p : ConcreteFermion.Sites × InternalCarrier c) : RequirementTable.Ty :=
 match p.1 with | .inl _=>species c p.2 | .inr _=>SectorCharge.left c p.2

def wallTypeProjector (c : Fin 3) (t : RequirementTable.Ty) :=
 diagonal (fun p : ConcreteFermion.Sites × InternalCarrier c=>if wallType c p=t then (1:ℂ) else 0)

theorem displayed_type_not_conserved :
 liftInternal 0 (ConcreteFermion.hamiltonian 0 0)*wallTypeProjector 0 .n≠
 wallTypeProjector 0 .n*liftInternal 0 (ConcreteFermion.hamiltonian 0 0) := by
 intro h
 have he := congrArg (fun A=>A ((Sum.inl 2),internalReference) ((Sum.inr 0),internalReference)) h
 have hn : species 0 internalReference=.n := by decide +kernel
 have hl : SectorCharge.left 0 internalReference=.L := by decide +kernel
 change (liftInternal 0 (ConcreteFermion.hamiltonian 0 0)*
  diagonal (fun p=>if wallType 0 p=RequirementTable.Ty.n then (1:ℂ) else 0)) _ _ =
  (diagonal (fun p=>if wallType 0 p=RequirementTable.Ty.n then (1:ℂ) else 0)*
   liftInternal 0 (ConcreteFermion.hamiltonian 0 0)) _ _ at he
 rw [Matrix.mul_diagonal,Matrix.diagonal_mul] at he
 have hhop : ConcreteFermion.hamiltonian 0 0 (Sum.inl 2) (Sum.inr 0)= -1 := by
  change DomainWallSpectrum.hop ConcreteFermion.beta ConcreteFermion.gamma 2 0= -1
  norm_num [DomainWallSpectrum.hop,DomainWallSpectrum.plus,ConcreteFermion.beta,
   ConcreteFermion.gamma,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_four]
 norm_num [wallType,liftInternal,kroneckerMap_apply,hn,hl,hhop] at he

/-- ColourRegister's incompatibility theorem is retained; the conflict record
also exhibits the actual old lepton-to-colour entry instead of a dimension count. -/
theorem old_placement_conflict (δ : ℂ) (d k : Vec3) (g : Fin 3) (rev : Bool)
 (hd : d g≠0) (hk : k 0*k 1*k 2≠0) (hδ : δ^3= -(k 0*k 1*k 2)) :
 SectorCharge.induced (DetunedWire.detunedWireOperator δ d k) g rev
   (SectorCharge.referenceCarrier rev) SectorCharge.nu= -(d g*δ)/4 ∧
 SectorCharge.charge (SectorCharge.referenceClass rev) (SectorCharge.referenceCarrier rev)≠
   SectorCharge.charge 0 SectorCharge.nu ∧
 SectorCharge.induced (DetunedWire.detunedWireOperator δ d k) g rev
   (SectorCharge.referenceCarrier rev) SectorCharge.nu≠0 :=
 ⟨SectorCharge.wire_changes_axis δ d k g rev,(SectorCharge.economy_type_mixing δ d k g rev hd hk hδ).2⟩


/-- An explicit positive-chirality other-wall light state, with an actual
single internal carrier. Spin polarization is a basis witness, not a selected
physical polarization. GenerationKey uses the same chart for every type. -/
def zeroMode (c : Fin 3) (z : Vec3) (v : InternalCarrier c) : State c :=
 tensor (fun p : External=>FixedWalk.polarize z ![1,0] (keyEquiv.symm p.2) p.1) (Pi.single v 1)

theorem zeroMode_nonzero (c : Fin 3) (z : Vec3) (hz : z≠0) (v : InternalCarrier c) :
 zeroMode c z v≠0 := by
 obtain ⟨g,hg⟩ := Function.ne_iff.mp hz
 intro he
 have hh := congrFun he (((Sum.inl 0),keyEquiv g),v)
 apply hg
 simpa [zeroMode,tensor,FixedWalk.polarize,ConcreteFermion.zeroState] using hh

theorem zeroMode_charge_and_type (c : Fin 3) (t : RequirementTable.Ty)
 (z : Vec3) (v : InternalCarrier c) (hv : species c v=t) :
 ((1 : Matrix External External ℂ) ⊗ₖ typeProjector c t)*ᵥzeroMode c z v=zeroMode c z v ∧
 ((1 : Matrix External External ℂ) ⊗ₖ chargeOperator c)*ᵥzeroMode c z v=(typeCharge t:ℂ) • zeroMode c z v := by
 constructor
 · rw [zeroMode,tensor_action,Matrix.one_mulVec,(basis_properties c t v hv).1]
 · rw [zeroMode,tensor_action,Matrix.one_mulVec,(basis_properties c t v hv).2]
   ext p
   simp [tensor,Pi.smul_apply,smul_eq_mul]
   ring

/-- The scalar first-order coherent light block kills this full typed state
on each spin polarization and internal carrier slice. No heavy-sector or
finite-tick coin spectrum is asserted here. -/
theorem zeroMode_light_equation (c : Fin 3) (M : Mat3) (z : Vec3)
 (hM : M*ᵥz=0) (v w : InternalCarrier c) (spin : Fin 2) :
 OtherWallStationary.lightBlock M*ᵥ
  Sum.elim (fun g=>zeroMode c z v (((Sum.inl (WallSeesaw.ix 0 spin)),keyEquiv g),w))
    (fun g=>zeroMode c z v (((Sum.inr (WallSeesaw.ix 1 spin)),keyEquiv g),w))=0 := by
 have he := FixedWalk.coherent_zero M z hM
 have hcoord :
  Sum.elim (fun g=>zeroMode c z v (((Sum.inl (WallSeesaw.ix 0 spin)),keyEquiv g),w))
    (fun g=>zeroMode c z v (((Sum.inr (WallSeesaw.ix 1 spin)),keyEquiv g),w))=
    if w=v ∧ spin=0 then (Sum.elim z 0 : Fin 3 ⊕ Fin 3 → ℂ) else 0 := by
  ext i
  rcases i with g | g <;> fin_cases spin <;> by_cases hw:w=v <;>
   simp [zeroMode,tensor,FixedWalk.polarize,ConcreteFermion.zeroState,WallSeesaw.ix,hw]
 rw [hcoord]
 split_ifs
 · exact he
 · exact Matrix.mulVec_zero _


theorem old_placement_not_charge_equivariant (δ : ℂ) (d k : Vec3) (g : Fin 3) (rev : Bool)
 (hd : d g≠0) (hk : k 0*k 1*k 2≠0) (hδ : δ^3= -(k 0*k 1*k 2)) :
 diagonal (fun v : InternalCarrier (SectorCharge.referenceClass rev)=>
   (electric (SectorCharge.referenceClass rev) v:ℂ))*
     SectorCharge.induced (DetunedWire.detunedWireOperator δ d k) g rev≠
 SectorCharge.induced (DetunedWire.detunedWireOperator δ d k) g rev*chargeOperator 0 := by
 intro he
 have hentry := congrArg (fun B=>B (SectorCharge.referenceCarrier rev) SectorCharge.nu) he
 dsimp only [chargeOperator] at hentry
 rw [Matrix.diagonal_mul,Matrix.mul_diagonal] at hentry
 have hout := (SectorCharge.reference_pair rev).2.2
 have hin := SectorCharge.lepton_pair.2.2.1
 simp only [electric] at hentry
 rw [hout,hin] at hentry
 norm_num at hentry
 have hn := (SectorCharge.economy_type_mixing δ d k g rev hd hk hδ).2.2
 exact hn hentry

end PMKAutomaton.TypedModes
