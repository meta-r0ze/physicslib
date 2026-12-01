import PMKAutomaton.TypedModes
import PMAction.NativeDetuning
import PMAction.OtherWallFlipEvent

/-!
# Shared flip: the typed placement does not force a shared rate

The bare other-wall beta matrix has the type-blind lift `TypedModes.onSites`.
Its attempt rate need not be a scalar on internal carriers. The existing
species projectors also allow a controlled beta event. For symbolic `a > 0`,
`flip` has detuning `-a` on u/d/nu and `-2*a` on e. Each fibre uses the existing
`OtherWallFlipEvent.attempt` and `NativeDetuning.generator_split`, with attempt
probability strictly between zero and one half. This is a counterprofile, not
an assigned physical rate.

The centered controlled generator is Hermitian, preserves charge and species, and leaves
the reference wall unchanged. Its coherent evolution is unitary. It is not one
external matrix tensor the internal identity (`not_type_blind`), even at
arbitrarily small rates (`arbitrarily_small_counter`). The decomposition uses
exactly the type-projector control already available in `TypedModes`.

Thus tensor placement and charge conservation alone do not replace the separate
flip freedom in `TypedModes.EconomyPerType`. Equal cycle products follow only
with an extra shared-flip premise (`TypedModes.shared_flip_requires_equal_products`).
An admitted primitive attempt law, or a price/exclusion for type-conditioned
controls, is still needed to force that premise. No actual background response
law is derived by this counterexample. The shared-rate test stops here: no
closed-form spectrum, second-generation universality or comparison is claimed.
-/

noncomputable section
namespace PMKAutomaton.SharedFlip
open Matrix PMAction PMConstants
open scoped Kronecker

/-- The existing other-wall detuning direction, with no reference-wall flip. -/
def betaOther : Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ :=
 ReferenceDetuning.Hw 1 0-ReferenceDetuning.Hw 0 0

theorem betaOther_blocks : betaOther=fromBlocks ConcreteFermion.beta 0 0 0 := by
 ext i j
 rcases i with i | i <;> rcases j with j | j <;> simp [betaOther,ReferenceDetuning.Hw,fromBlocks]

theorem betaOther_hermitian : betaOther.IsHermitian := by
 rw [betaOther_blocks]
 simp [IsHermitian,fromBlocks_conjTranspose,ConcreteFermion.beta_hermitian.eq]

/-- The bare event direction is type blind. Sharing its scalar coefficient
is a separate statement, refuted below for admissible controlled rates. -/
theorem bare_beta_type_blind (c : Fin 3) :
 ∃ A : Matrix TypedModes.External TypedModes.External ℂ,
   TypedModes.onSites c betaOther=TypedModes.liftInternal c A :=
 ⟨betaOther ⊗ₖ (1 : Matrix TypedModes.GenerationKey _ ℂ),rfl⟩

/-- A symbolic counterprofile: electron rate is twice the rate of the other
species. For positive a every attempt is strictly inside the admitted interval.
This is a witness, not a proposed physical rate law. -/
def magnitude (a : ℝ) (c : Fin 3) (v : TypedModes.InternalCarrier c) : ℝ :=
 if TypedModes.species c v=.e then 2*a else a

def attempt (a : ℝ) (c : Fin 3) (v : TypedModes.InternalCarrier c) : ℝ :=
 OtherWallFlipEvent.attempt (magnitude a c v)

def delta (a : ℝ) (c : Fin 3) (v : TypedModes.InternalCarrier c) : ℝ :=
 -RootTransferPhase.gap (attempt a c v)/2

theorem attempts_admissible (a : ℝ) (ha : 0<a) (c : Fin 3) (v : TypedModes.InternalCarrier c) :
 0<attempt a c v ∧ attempt a c v<1/2 := by
 apply OtherWallFlipEvent.attempt_range
 unfold magnitude
 split_ifs <;> linarith

theorem delta_eq (a : ℝ) (c : Fin 3) (v : TypedModes.InternalCarrier c) :
 delta a c v= -magnitude a c v := OtherWallFlipEvent.attempt_probability _

/-- The parameter is the existing NativeDetuning beta coefficient, not a
new phase/turn conversion. The primitive involution can remain unchanged. -/
theorem native_fibre_split {X : Type*} [Fintype X] [DecidableEq X]
 (e : Equiv.Perm X) (a : ℝ) (c : Fin 3) (v : TypedModes.InternalCarrier c) :
 RootTransferPhase.generator e (attempt a c v)=
 ((magnitude a c v:ℂ) • (1 : Matrix X X ℂ))+
 ((delta a c v:ℂ) • e.permMatrix ℂ) := by
 rw [NativeDetuning.generator_split,delta_eq]
 have h := OtherWallFlipEvent.attempt_probability (magnitude a c v)
 change -RootTransferPhase.gap (attempt a c v)/2= -magnitude a c v at h
 have he : RootTransferPhase.gap (attempt a c v)/2=magnitude a c v := by linarith
 rw [he]
 simp [sub_eq_add_neg]

/-- A species-dependent beta coefficient on the independent internal factor. -/
def rateMatrix (a : ℝ) (c : Fin 3) : Matrix (TypedModes.InternalCarrier c) (TypedModes.InternalCarrier c) ℂ :=
 diagonal (fun v=>(delta a c v:ℂ))

def flip (a : ℝ) (c : Fin 3) : Matrix (TypedModes.Mode c) (TypedModes.Mode c) ℂ :=
 (betaOther ⊗ₖ (1 : Matrix TypedModes.GenerationKey TypedModes.GenerationKey ℂ)) ⊗ₖ rateMatrix a c

theorem rateMatrix_hermitian (a : ℝ) (c : Fin 3) : (rateMatrix a c).IsHermitian := by
 ext v w
 by_cases h:v=w
 · subst w; simp [rateMatrix,conjTranspose_apply]
 · simp [rateMatrix,conjTranspose_apply,diagonal_apply,h,Ne.symm h]

theorem flip_hermitian (a : ℝ) (c : Fin 3) : (flip a c).IsHermitian := by
 change (flip a c)ᴴ=flip a c
 simp only [flip,conjTranspose_kronecker,conjTranspose_one,
  betaOther_hermitian.eq,(rateMatrix_hermitian a c).eq]

/-- Type-controlled rates still commute with charge and species: commuting
with these internal labels does not make the rate matrix a scalar identity. -/
theorem commutes_charge_and_species (a : ℝ) (c : Fin 3) (t : RequirementTable.Ty) :
 flip a c*((1 : Matrix TypedModes.External TypedModes.External ℂ) ⊗ₖ TypedModes.chargeOperator c)=
   ((1 : Matrix TypedModes.External TypedModes.External ℂ) ⊗ₖ TypedModes.chargeOperator c)*flip a c ∧
 flip a c*((1 : Matrix TypedModes.External TypedModes.External ℂ) ⊗ₖ TypedModes.typeProjector c t)=
   ((1 : Matrix TypedModes.External TypedModes.External ℂ) ⊗ₖ TypedModes.typeProjector c t)*flip a c := by
 constructor <;> simp only [flip,← mul_kronecker_mul,mul_one,one_mul]
 · exact congrArg (fun B=>(betaOther ⊗ₖ (1 : Matrix TypedModes.GenerationKey _ ℂ)) ⊗ₖ B)
    (Matrix.commute_diagonal _ _).eq
 · exact congrArg (fun B=>(betaOther ⊗ₖ (1 : Matrix TypedModes.GenerationKey _ ℂ)) ⊗ₖ B)
    (Matrix.commute_diagonal _ _).eq

theorem flip_entry (a : ℝ) (c : Fin 3) (g : TypedModes.GenerationKey)
 (v : TypedModes.InternalCarrier c) :
 flip a c (((Sum.inl 2),g),v) (((Sum.inl 0),g),v)=(delta a c v:ℂ) := by
 simp [flip,rateMatrix,betaOther_blocks,kroneckerMap_apply,ConcreteFermion.beta]

theorem unequal_rates (a : ℝ) (ha : 0<a) :
 delta a 0 SectorCharge.nu≠delta a 0 SectorCharge.electron := by
 have hn : TypedModes.species 0 SectorCharge.nu=.n := SectorCharge.lepton_pair.1
 have he : TypedModes.species 0 SectorCharge.electron=.e := SectorCharge.lepton_pair.2.1
 simp only [delta_eq,magnitude,hn,he]
 norm_num
 linarith

/-- The type-controlled event cannot be represented by one type-blind
external matrix A tensor 1, even though it is Hermitian and charge-preserving. -/
theorem not_type_blind (a : ℝ) (ha : 0<a) :
 ¬∃ A : Matrix TypedModes.External TypedModes.External ℂ,flip a 0=TypedModes.liftInternal 0 A := by
 rintro ⟨A,hA⟩
 let g := TypedModes.keyEquiv 0
 have hn := congrArg (fun B=>B (((Sum.inl 2),g),SectorCharge.nu) (((Sum.inl 0),g),SectorCharge.nu)) hA
 have he := congrArg (fun B=>B (((Sum.inl 2),g),SectorCharge.electron) (((Sum.inl 0),g),SectorCharge.electron)) hA
 rw [flip_entry] at hn he
 simp only [TypedModes.liftInternal,kroneckerMap_apply,Matrix.one_apply_eq,mul_one] at hn he
 apply unequal_rates a ha
 exact_mod_cast hn.trans he.symm


/-- The rate difference can be arbitrarily small. A small-rate or principal-
phase bound cannot force equality of rates from the tensor placement alone. -/
theorem arbitrarily_small_counter (ε : ℝ) (hε : 0<ε) :
 ∃ a : ℝ,0<a ∧ (∀ (c : Fin 3) (v : TypedModes.InternalCarrier c),
   0< -delta a c v ∧ -delta a c v<ε) ∧
 ¬∃ A : Matrix TypedModes.External TypedModes.External ℂ,flip a 0=TypedModes.liftInternal 0 A := by
 refine ⟨ε/4,by positivity,?_,not_type_blind _ (by positivity)⟩
 intro c v
 rw [delta_eq,neg_neg]
 unfold magnitude
 split_ifs <;> constructor <;> linarith

/-- This is exactly the existing type-projector control mechanism, not a
new charge-changing interaction or a change of the Dirac beta matrix. -/
theorem rateMatrix_decomposition (a : ℝ) (c : Fin 3) :
 rateMatrix a c=(-a:ℂ) • (1 : Matrix (TypedModes.InternalCarrier c) _ ℂ)+
   (-a:ℂ) • TypedModes.typeProjector c .e := by
 ext v w
 by_cases hv:v=w
 · subst w
   by_cases he:TypedModes.species c v=.e
   · simp [rateMatrix,delta_eq,magnitude,TypedModes.typeProjector,he]
     <;> push_cast <;> ring
   · simp [rateMatrix,delta_eq,magnitude,TypedModes.typeProjector,he]
 · simp [rateMatrix,TypedModes.typeProjector,diagonal_apply,Matrix.one_apply,hv]

theorem flip_decomposition (a : ℝ) (c : Fin 3) :
 flip a c=(-a:ℂ) • TypedModes.onSites c betaOther+
   (-a:ℂ) • ((betaOther ⊗ₖ (1 : Matrix TypedModes.GenerationKey _ ℂ)) ⊗ₖ TypedModes.typeProjector c .e) := by
 rw [flip,rateMatrix_decomposition,kronecker_add,kronecker_smul,kronecker_smul]
 rfl

local instance external_nonempty : Nonempty TypedModes.External :=
 ⟨(Sum.inl 0,TypedModes.keyEquiv 0)⟩
local instance internal_nonempty (c : Fin 3) : Nonempty (TypedModes.InternalCarrier c) := by
 obtain ⟨v,hv⟩ := TypedModes.type_nonempty c .n (by simp [TypedModes.RightSpecies])
 exact ⟨v⟩

/-- The type-controlled Hermitian beta generator also admits a unitary
coherent evolution; the obstruction is not caused by nonunitarity. -/
theorem coherent_evolution_unitary (a t : ℝ) (c : Fin 3) :
 NormedSpace.exp ((-Complex.I*(t:ℂ)) • flip a c)∈unitary (Matrix (TypedModes.Mode c) _ ℂ) := by
 have hs : ((-Complex.I*(t:ℂ)) • flip a c)ᴴ= -((-Complex.I*(t:ℂ)) • flip a c) := by
  simp only [conjTranspose_neg,conjTranspose_smul,(flip_hermitian a c).eq,
   RCLike.star_def,map_mul,Complex.conj_I,Complex.conj_ofReal,neg_neg,neg_smul,neg_mul]
 have he : (NormedSpace.exp ((-Complex.I*(t:ℂ)) • flip a c))ᴴ=
   NormedSpace.exp (-((-Complex.I*(t:ℂ)) • flip a c)) := by
  rw [← Matrix.exp_conjTranspose,hs]
 constructor
 · change (NormedSpace.exp _)ᴴ*NormedSpace.exp _=1
   rw [he,← Matrix.exp_add_of_commute _ _ (Commute.refl ((-Complex.I*(t:ℂ)) • flip a c)).neg_left]
   simp
 · change NormedSpace.exp _*(NormedSpace.exp _)ᴴ=1
   rw [he,← Matrix.exp_add_of_commute _ _ (Commute.refl ((-Complex.I*(t:ℂ)) • flip a c)).neg_right]
   simp


/-- The controlled coefficient is confined to the other wall. Even the
reference-wall stationarity condition does not force the rates to be shared. -/
theorem reference_wall_zero (a : ℝ) (c : Fin 3) (x : Fin 4 → ℂ)
 (u : TypedModes.GenerationKey → ℂ) (χ : TypedModes.InternalCarrier c → ℂ) :
 flip a c*ᵥTypedModes.tensor (TypedModes.tensor (Sum.elim (0 : Fin 4 → ℂ) x) u) χ=0 := by
 have hb : betaOther*ᵥ(Sum.elim (0 : Fin 4 → ℂ) x)=0 := by
  rw [betaOther_blocks,fromBlocks_mulVec]
  simp
 rw [flip,TypedModes.tensor_action,TypedModes.tensor_action,hb]
 ext p
 simp [TypedModes.tensor]

end PMKAutomaton.SharedFlip
