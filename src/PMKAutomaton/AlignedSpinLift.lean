import PMKAutomaton.AlignedRootWalk
import PMAction.PinAction

/-!
# Projective spacetime spin action of the clock stabilizers

This is a pullback along the existing spacetime action of Gplus and Gpm.
Internal transformations have no action on this spin factor. Their native
carrier-label action is not replaced or identified with this spin action.
The matrices are the existing Hermitian Hamiltonian Clifford set. Ordinary
conjugation uses the chirality-corrected graded Pin reflection.
-/
noncomputable section
namespace PMKAutomaton.AlignedSpinLift
open Matrix ClockRing ClockAlignment ClockSymmetry PMAction
open PMAction.ConcreteFermion

def clifford (z : V) : Spin :=
  (chart z 0 : ℂ) • ConcreteFermion.beta + ∑ j : Fin 3, (chart z ⟨j.val+1,by omega⟩ : ℂ) • alpha j

theorem clifford_zero : clifford 0=0 := by simp [clifford,chart]

theorem clifford_add (x y : V) : clifford (x+y)=clifford x+clifford y := by
  simp [clifford,chart,Matrix.mulVec_add,add_smul,Finset.sum_add_distrib]
  abel

theorem clifford_smul (a : ℤ) (z : V) : clifford (a • z)=a • clifford z := by
  have hc : chart (a • z)=a • chart z := by simp only [chart,Matrix.mulVec_smul]
  simp only [clifford,hc]
  ext i j
  simp [Matrix.add_apply,Matrix.smul_apply,Matrix.sum_apply,zsmul_eq_mul,
    mul_add,Finset.mul_sum,mul_assoc]

theorem clifford_sum {J : Type*} (s : Finset J) (f : J → V) :
    clifford (∑ j ∈ s, f j)=∑ j ∈ s, clifford (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [clifford_zero]
  | @insert j s hj ih => simp [Finset.sum_insert,hj,clifford_add,ih]

/-- Clifford conjugation, not a permutation of carrier coordinates. -/
def Implements (w : Gpm) (U : Spin) : Prop :=
  ∀ z, U*clifford z=clifford (w.val.val z)*U

theorem implements_one : Implements 1 (1 : Spin) := by intro z; simp

theorem implements_mul {w v : Gpm} {U V : Spin}
    (hu : Implements w U) (hv : Implements v V) : Implements (w*v) (U*V) := by
  intro z
  change (U*V)*clifford z=clifford (w.val.val (v.val.val z))*(U*V)
  rw [Matrix.mul_assoc,hv,← Matrix.mul_assoc,hu,Matrix.mul_assoc]

def normal (g : Fin 7) : Fin 3 → ℝ :=
  ![![1/Real.sqrt 2,-1/Real.sqrt 2,0],
    ![0,1/Real.sqrt 2,-1/Real.sqrt 2],
    ![1/Real.sqrt 2,1/Real.sqrt 2,0],
    ![1,0,0],![1,0,0],![1,0,0],![1,0,0]] g

theorem normal_unit (g : Fin 7) : ∑ j, normal g j^2=1 := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  fin_cases g <;> simp [normal,Fin.sum_univ_three] <;> field_simp <;> nlinarith

def generatorMatrix (g : Fin 7) : Spin :=
  if g.val < 3 ∨ g=6 then PinAction.reflection (normal g) else 1

theorem generator_unitary (g : Fin 7) : generatorMatrix g ∈ unitary Spin := by
  unfold generatorMatrix
  split_ifs
  · exact PinAction.reflection_unitary _ (normal_unit g)
  · exact (unitary _).one_mem

theorem clifford_neg (z : V) : clifford (-z)= -clifford z := by
  simpa using clifford_smul (-1) z


def axisGamma : Fin 8 → Spin := ![ConcreteFermion.beta,alpha 0,alpha 1,alpha 2,0,0,0,0]

set_option maxHeartbeats 2000000 in
theorem clifford_axis (i : Fin 8) : clifford (axis i)=(4 : ℂ) • axisGamma i := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [clifford,axisGamma,axis,chart,axesMatrix,chartMatrix,Matrix.mulVec,dotProduct,
      ConcreteFermion.beta,alpha,Fin.sum_univ_succ]

/-- Use the existing certified normal form, rather than introduce another root action. -/
theorem generator_axes (g : Fin 7) : ∀ i,
    (generatorWeyl g).val (axis i)=
      frameAxes false (generatorFrames g).1 (generatorFrames g).2 i :=
  axes_normal_form (positiveGenerator g) false (positive_clock _) _ _ (generator_frame_check g)

set_option maxHeartbeats 4000000 in
theorem generator_axis (g : Fin 7) (b : Fin 8) :
    generatorMatrix g*clifford (axis b)=
      clifford ((generatorWeyl g).val (axis b))*generatorMatrix g := by
  rw [generator_axes]
  simp only [frameAxes,frameAxis,signed,clifford_neg,clifford_axis]
  fin_cases g <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [generatorMatrix,normal,PinAction.reflection,PinAction.spatial,
      ConcreteFermion.beta,gamma,alpha,Matrix.mul_apply,Fin.sum_univ_three,Fin.sum_univ_four,
      axisGamma,generatorFrames,spatialIndex,timeIndex,clifford_axis,clifford_neg] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem cancel_four (A B : Spin) (h : (4 : ℂ) • A=(4 : ℂ) • B) : A=B := by
  ext i j
  have he := congrArg (fun M : Spin => M i j) h
  simp only [Matrix.smul_apply,smul_eq_mul] at he
  linear_combination (1/4 : ℂ)*he

private theorem cancel_z_four (A B : Spin) (h : (4 : ℤ) • A=(4 : ℤ) • B) : A=B := by
  ext i j
  have he := congrArg (fun M : Spin => M i j) h
  norm_num [Matrix.smul_apply,zsmul_eq_mul] at he
  exact he

/-- The eight aligned axes span the existing lattice; extend their intertwining linearly. -/
theorem implements_of_axes (w : Gpm) (U : Spin)
    (h : ∀ i, U*clifford (axis i)=clifford (w.val.val (axis i))*U) : Implements w U := by
  intro z
  apply cancel_z_four
  have he := congrArg (fun q : V => U*clifford q) (axes_expand z)
  have hf := congrArg (fun q : V => clifford (w.val.val q)*U) (axes_expand z)
  simp only [map_sum,map_smul,clifford_sum,clifford_smul,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul] at he hf
  rw [← he,← hf]
  simp_rw [h]

/-- Every positive generator has its certified spin implementer. -/
theorem generator_implements (g : Fin 7) :
    Implements (includePositive (positiveGenerator g)) (generatorMatrix g) :=
  implements_of_axes _ _ (generator_axis g)

def wordMatrix : List (Fin 7) → Spin
  | [] => 1
  | g :: gs => generatorMatrix g*wordMatrix gs

theorem word_unitary (gs : List (Fin 7)) : wordMatrix gs ∈ unitary Spin := by
  induction gs with
  | nil => exact (unitary _).one_mem
  | cons g gs ih => exact (unitary _).mul_mem (generator_unitary g) ih

theorem word_implements (gs : List (Fin 7)) :
    Implements (includePositive (wordElement gs)) (wordMatrix gs) := by
  induction gs with
  | nil => exact implements_one
  | cons g gs ih =>
    change Implements (includePositive (positiveGenerator g*wordElement gs)) _
    rw [map_mul]
    exact implements_mul (generator_implements g) ih


theorem reversal_implements : Implements reversingElement PinAction.reversal := by
  intro z
  change PinAction.reversal*clifford z=clifford (reversingWeyl.val z)*PinAction.reversal
  rw [reversing_neg,clifford_neg]
  simp only [clifford,Matrix.mul_add,Matrix.mul_sum,Matrix.mul_smul,
    PinAction.reversal_relations.2.2.1,PinAction.reversal_relations.2.2.2,
    smul_neg,Finset.sum_neg_distrib,neg_add_rev,Matrix.neg_mul,Matrix.add_mul,
    Matrix.sum_mul,Matrix.smul_mul]
  abel

/-- Surjectivity onto the existing full clock stabilizer, with no new group of vector maps. -/
theorem exists_implementer (w : Gpm) : ∃ U : unitary Spin, Implements w U.val := by
  obtain ⟨t,gs,hw⟩ := line_generators_exhaustive w
  cases t
  · refine ⟨⟨wordMatrix gs,word_unitary gs⟩,?_⟩
    rw [hw]
    exact word_implements gs
  · refine ⟨⟨PinAction.reversal*wordMatrix gs,
      (unitary _).mul_mem PinAction.reversal_unitary (word_unitary gs)⟩,?_⟩
    rw [hw]
    exact implements_mul reversal_implements (word_implements gs)

theorem implements_adjoint {w : Gpm} (U : unitary Spin) (hu : Implements w U.val) :
    Implements w⁻¹ U.valᴴ := by
  intro z
  have h := hu (w.val.val.symm z)
  rw [LinearEquiv.apply_symm_apply] at h
  have hll : U.valᴴ*U.val=1 := U.property.1
  have hrr : U.val*U.valᴴ=1 := U.property.2
  calc
    _ = U.valᴴ*(clifford z*U.val)*U.valᴴ := by
      rw [Matrix.mul_assoc,Matrix.mul_assoc,hrr,mul_one]
    _ = U.valᴴ*(U.val*clifford (w.val.val.symm z))*U.valᴴ := by rw [h]
    _ = _ := by rw [← Matrix.mul_assoc,hll,one_mul]; rfl

set_option maxHeartbeats 1000000 in
theorem clifford_tests : clifford (axis 0)=(4 : ℂ) • ConcreteFermion.beta ∧
    ∀ j, clifford (axis (spatialIndex false j))=(4 : ℂ) • alpha j := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [clifford,axis,chart,axesMatrix,chartMatrix,Matrix.mulVec,dotProduct,
        ConcreteFermion.beta,alpha,Fin.sum_univ_succ]
  · intro k
    fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [clifford,axis,chart,axesMatrix,chartMatrix,spatialIndex,Matrix.mulVec,dotProduct,
        ConcreteFermion.beta,alpha,Fin.sum_univ_succ]

/-- The projective kernel is central: every lift of the identity is scalar. -/
theorem kernel_scalar (U : Spin) (h : Implements 1 U) : ∃ z : ℂ, U=z • 1 := by
  apply PinAction.clifford_commutant U
  · apply cancel_four
    have ht := h (axis 0)
    change U*clifford (axis 0)=clifford (axis 0)*U at ht
    simpa only [clifford_tests.1,Matrix.mul_smul,Matrix.smul_mul] using ht
  · intro j
    apply cancel_four
    have ht := h (axis (spatialIndex false j))
    change U*clifford (axis (spatialIndex false j))=clifford (axis (spatialIndex false j))*U at ht
    simpa only [clifford_tests.2,Matrix.mul_smul,Matrix.smul_mul] using ht

/-- A section exists, but its multiplication law is projective. -/
def spin (w : Gpm) : unitary Spin := Classical.choose (exists_implementer w)

theorem spin_implements (w : Gpm) : Implements w (spin w).val :=
  Classical.choose_spec (exists_implementer w)

/-- Two implementers of the same vector action differ only by a unit phase. -/
theorem implementer_phase {w : Gpm} (U V : unitary Spin)
    (hU : Implements w U.val) (hV : Implements w V.val) :
    ∃ z : ℂ, z*star z=1 ∧ U.val=z • V.val := by
  let M : unitary Spin := U*V⁻¹
  have hM : Implements 1 M.val := by
    have hm := implements_mul hU (implements_adjoint V hV)
    change Implements 1 (U.val*V.valᴴ)
    simpa only [mul_inv_cancel] using hm
  obtain ⟨z,hz⟩ := kernel_scalar M.val hM
  have hp : z*star z=1 := by
    have he := congrArg (fun A : Spin => A 0 0) M.property.2
    change (M.val*M.valᴴ) 0 0=1 at he
    rw [hz] at he
    simpa [conjTranspose_smul,smul_mul_smul_comm,mul_comm] using he
  have hV : V.valᴴ*V.val=1 := V.property.1
  refine ⟨z,hp,?_⟩
  calc
    _ = M.val*V.val := by
      change U.val=(U.val*V.valᴴ)*V.val
      rw [Matrix.mul_assoc,hV,mul_one]
    _ = _ := by rw [hz]; simp

/-- All relations of Gpm hold up to a scalar unit phase. -/
theorem projective_mul (w v : Gpm) : ∃ z : ℂ, z*star z=1 ∧
    (spin w).val*(spin v).val=z • (spin (w*v)).val :=
  implementer_phase (spin w*spin v) (spin (w*v))
    (implements_mul (spin_implements w) (spin_implements v)) (spin_implements (w*v))

/-- A genuine group of implementers above Gplus. Its scalar kernel acts trivially on coefficients. -/
def PositiveCover : Subgroup (Gplus × unitary Spin) where
  carrier := {p | Implements (includePositive p.1) p.2.val}
  one_mem' := by
    change Implements (includePositive 1) 1
    rw [map_one]
    exact implements_one
  mul_mem' := by
    intro p q hp hq
    change Implements (includePositive (p.1*q.1)) (p.2.val*q.2.val)
    rw [map_mul]
    exact implements_mul hp hq
  inv_mem' := by
    intro p hp
    change Implements (includePositive p.1⁻¹) p.2.valᴴ
    rw [map_inv]
    exact implements_adjoint p.2 hp

instance : MulAction PositiveCover AlignedRootWalk.Root where
  smul p r := AlignedRootWalk.rootAction p.val.1 r
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The existing two-wall carrier space carries the same spin action on both walls. -/
def doubled (U : unitary Spin) : unitary (Matrix Sites Sites ℂ) :=
  ⟨fromBlocks U.val 0 0 U.val, by
    have hl : U.valᴴ*U.val=1 := U.property.1
    have hr : U.val*U.valᴴ=1 := U.property.2
    constructor
    · change (fromBlocks U.val 0 0 U.val)ᴴ*fromBlocks U.val 0 0 U.val=1
      simp [fromBlocks_conjTranspose,fromBlocks_multiply,hl,fromBlocks_one]
    · change fromBlocks U.val 0 0 U.val*(fromBlocks U.val 0 0 U.val)ᴴ=1
      simp [fromBlocks_conjTranspose,fromBlocks_multiply,hr,fromBlocks_one]⟩

def representation : PositiveCover →* unitary (Matrix Sites Sites ℂ) where
  toFun p := doubled p.val.2
  map_one' := by apply Subtype.ext; exact fromBlocks_one
  map_mul' p q := by apply Subtype.ext; simp [doubled,fromBlocks_multiply]

/-- Every geometric transporter has a unitary spin lift. -/
def lift (g : Gplus) : PositiveCover :=
  ⟨(g,spin (includePositive g)),spin_implements _⟩

theorem lift_action (g : Gplus) (r : AlignedRootWalk.Root) :
    lift g • r=AlignedRootWalk.rootAction g r := rfl

/-- The central extension has exactly the same three root orbits as Gplus. -/
theorem cover_orbit (r s : AlignedRootWalk.Root) :
    (∃ p : PositiveCover, p • r=s) ↔ AlignedRootWalk.rootKind r=AlignedRootWalk.rootKind s := by
  constructor
  · rintro ⟨p,hp⟩
    exact AlignedRootWalk.same_orbit_iff r s |>.mp ⟨p.val.1,hp⟩
  · intro h
    obtain ⟨g,hg⟩ := (AlignedRootWalk.same_orbit_iff r s).mpr h
    exact ⟨lift g,hg⟩

end PMKAutomaton.AlignedSpinLift
