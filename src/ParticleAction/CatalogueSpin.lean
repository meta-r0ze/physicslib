import ParticleAction.Catalogue
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# A finite little-group restriction

Superseded for the spin value: the continuous generators fix `j` on the records (ParticleSubstrate
`RecordLabels.spin_casimir`: `j = 1/2`; `GaugeModes.vector_casimir`: `j = 1`; the scalar `j = 0`).
This module keeps the finite occurrence certificate and the rotation parities.

The two perpendicular pi rotations generate Q8. Its displayed two-dimensional
complex module is irreducible. The four-component Clifford module restricts
to two copies of it, in the positive and negative beta subspaces. This is an
occurrence certificate for a finite subgroup of the clock-fixing rotations.
The beta restrictions are irreducible also for the full positive lifted word
action (positive_word_irreducible). This is not a character table or a finite
scalar-kernel proof for the full clock double group. In
particular a finite restriction does not fix a unique continuous spin j.
The central sign certifies half-integral parity. Vector components have
integral parity, but this does not establish transverse photon helicities.

The spin fibre and the internal packet inventory are distinct factors.
Attaching this fibre to a named physical particle still needs an admission
map from the selected walk's modes. No spin degeneracy multiplies the
sixteen chiral channel count in Catalogue.
-/
noncomputable section
namespace ParticleAction.CatalogueSpin
open Matrix E8Action.ConcreteFermion

abbrev Two := Matrix (Fin 2) (Fin 2) ℂ

def rx : Two := !![0,Complex.I;Complex.I,0]
def rz : Two := !![Complex.I,0;0,-Complex.I]

private def iz : GaussianInt := ⟨0,1⟩
private def rxz : Matrix (Fin 2) (Fin 2) GaussianInt := !![0,iz;iz,0]
private def rzz : Matrix (Fin 2) (Fin 2) GaussianInt := !![iz,0;0,-iz]
private def cyclicZ (j : ZMod 4) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  ![1,rzz,-1,-rzz] ⟨j.val,ZMod.val_lt j⟩
private def quaternionZ : QuaternionGroup 2 → Matrix (Fin 2) (Fin 2) GaussianInt
  | .a j => cyclicZ j
  | .xa j => rxz*cyclicZ j

private theorem quaternionZ_mul : ∀ g h, quaternionZ (g*h)=quaternionZ g*quaternionZ h := by
  decide +kernel

def quaternion (g : QuaternionGroup 2) : Two := (quaternionZ g).map GaussianInt.toComplex

theorem quaternion_mul (g h : QuaternionGroup 2) : quaternion (g*h)=quaternion g*quaternion h := by
  unfold quaternion
  rw [quaternionZ_mul]
  exact Matrix.map_mul

def quaternionRepresentation : QuaternionGroup 2 →* Two where
  toFun := quaternion
  map_one' := by
    change ((1 : Matrix (Fin 2) (Fin 2) GaussianInt).map GaussianInt.toComplex)=1
    exact Matrix.map_one _ (map_zero _) (map_one _)
  map_mul' := quaternion_mul

theorem quaternion_order : Fintype.card (QuaternionGroup 2)=8 := by decide +kernel

theorem central_rotation : quaternion (.a 2)= -(1 : Two) := by
  change ((-(1 : Matrix (Fin 2) (Fin 2) GaussianInt)).map GaussianInt.toComplex)= -1
  ext i j
  simp [Matrix.map_apply,Matrix.neg_apply,Matrix.one_apply]

theorem quaternion_generators : quaternion (.xa 0)=rx ∧ quaternion (.a 1)=rz := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [quaternion,quaternionZ,cyclicZ,rxz,rzz,iz,rx,rz,
      Matrix.map_apply,GaussianInt.toComplex_def,Matrix.mul_apply,Fin.sum_univ_two,ZMod.val_one_eq_one_mod]


/-- Positive/negative beta eigenspaces, without normalization (only the representation is at issue). -/
def embed (negative : Bool) (v : Fin 2 → ℂ) : Fin 4 → ℂ :=
  ![v 0,v 1,(if negative then -v 0 else v 0),(if negative then -v 1 else v 1)]

theorem embed_injective (s : Bool) : Function.Injective (embed s) := by
  intro u v h
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1

theorem embed_beta (s : Bool) (v : Fin 2 → ℂ) :
    beta*ᵥembed s v=(if s then (-1 : ℂ) else 1) • embed s v := by
  ext i
  cases s <;> fin_cases i <;> simp [embed,beta,mulVec,Fin.sum_univ_four,dotProduct]

theorem rotation_x (s : Bool) (v : Fin 2 → ℂ) :
    (alpha 1*alpha 2)*ᵥembed s v=embed s (rx*ᵥv) := by
  ext i
  cases s <;> fin_cases i <;>
    simp [embed,rx,alpha,mulVec,Matrix.mul_apply,dotProduct,Fin.sum_univ_two,Fin.sum_univ_four]

theorem rotation_z (s : Bool) (v : Fin 2 → ℂ) :
    (alpha 0*alpha 1)*ᵥembed s v=embed s (rz*ᵥv) := by
  ext i
  cases s <;> fin_cases i <;>
    simp [embed,rz,alpha,mulVec,Matrix.mul_apply,dotProduct,Fin.sum_univ_two,Fin.sum_univ_four]

/-- Infinitesimal rotation generators of the same Clifford representation. -/
def angular (i : Fin 3) : Spin :=
  (-(Complex.I)/2) • (![alpha 1*alpha 2,alpha 2*alpha 0,alpha 0*alpha 1] : Fin 3 → Spin) i

/-- Casimir 3/4 fixes j=1/2 for this constructed spin module; particle admission is separate. -/
theorem angular_casimir : (∑ i, angular i*angular i)=(3/4 : ℂ) • (1 : Spin) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [angular,alpha,Matrix.mul_apply,Fin.sum_univ_three,Fin.sum_univ_four] <;>
    ring_nf <;> simp [Complex.I_sq] <;> norm_num

set_option maxHeartbeats 2000000 in
/-- The generators use the standard angular-momentum commutator, not just a Casimir normalization. -/
theorem angular_cyclic :
    angular 0*angular 1-angular 1*angular 0=Complex.I • angular 2 ∧
    angular 1*angular 2-angular 2*angular 1=Complex.I • angular 0 ∧
    angular 2*angular 0-angular 0*angular 2=Complex.I • angular 1 := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [angular,alpha,Matrix.mul_apply,Fin.sum_univ_four] <;>
    ring_nf <;> simp [Complex.I_sq] <;> norm_num

/-- The certified time reversal exchanges the two positive little-group beta modules. -/
theorem reversal_exchanges (s : Bool) (v : Fin 2 → ℂ) :
    E8Action.PinAction.reversal*ᵥembed s v=
      embed (!s) ((if s then Complex.I else -Complex.I) • v) := by
  ext i
  cases s <;> fin_cases i <;>
    simp [E8Action.PinAction.reversal,embed,beta,gamma,mulVec,dotProduct,
      Fin.sum_univ_four]

/-- The certified little-group word really supplies the Q8 z rotation. -/
theorem little_rotation_z : ParticleSubstrate.AlignedSpinLift.wordMatrix [0,2]=alpha 0*alpha 1 := by
  simpa [ParticleSubstrate.AlignedSpinLift.wordMatrix] using WalkSpinTransport.lift_pair

set_option maxHeartbeats 3000000 in
/-- Conjugating by the existing spatial permutations supplies the other Q8 generator. -/
theorem little_rotation_x : ParticleSubstrate.AlignedSpinLift.wordMatrix [0,1,0,2,1,0]=alpha 1*alpha 2 := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)^2=2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hi : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)^2=(1/2 : ℂ) := by rw [inv_pow,hs]; norm_num
  have hi6 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)^6=(1/8 : ℂ) := by
    calc _ = ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹)^2)^3 := by ring
         _ = _ := by rw [hi]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ParticleSubstrate.AlignedSpinLift.wordMatrix,ParticleSubstrate.AlignedSpinLift.generatorMatrix,
      ParticleSubstrate.AlignedSpinLift.normal,E8Action.PinAction.reflection,E8Action.PinAction.spatial,
      beta,gamma,alpha,Matrix.mul_apply,Fin.sum_univ_three,Fin.sum_univ_four] <;>
    ring_nf <;> simp [hi6,Complex.I_sq] <;> ring_nf <;> simp

/-- All positive clock generators preserve the two beta eigenspaces. -/
theorem generator_beta (g : Fin 7) :
    ParticleSubstrate.AlignedSpinLift.generatorMatrix g*beta=
      beta*ParticleSubstrate.AlignedSpinLift.generatorMatrix g := by
  unfold ParticleSubstrate.AlignedSpinLift.generatorMatrix
  split_ifs
  · exact E8Action.PinAction.fixes_beta _
  · simp

/-- Every four-component spinor is the sum of its two beta components. -/
theorem two_copies (v : Fin 4 → ℂ) :
    embed false ![(v 0+v 2)/2,(v 1+v 3)/2]+
      embed true ![(v 0-v 2)/2,(v 1-v 3)/2]=v := by
  ext i
  fin_cases i <;> simp [embed] <;> ring

/-- Explicit irreducibility criterion for the Q8 restriction. -/
theorem quaternion_irreducible (W : Submodule ℂ (Fin 2 → ℂ))
    (hx : ∀ v ∈ W, rx*ᵥv ∈ W) (hz : ∀ v ∈ W, rz*ᵥv ∈ W) : W=⊥ ∨ W=⊤ := by
  by_cases h : W=⊥
  · exact Or.inl h
  right
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have h0 : (![v 0,0] : Fin 2 → ℂ) ∈ W := by
    have hm := W.smul_mem (-(Complex.I)) (hz v hv)
    have ha := W.smul_mem (1/2 : ℂ) (W.add_mem hv hm)
    convert ha using 1
    ext i
    fin_cases i <;> simp [rz,dotProduct,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail] <;> ring_nf <;> simp [Complex.I_sq]
    ring
  have h1 : (![0,v 1] : Fin 2 → ℂ) ∈ W := by
    have hm := W.smul_mem (-(Complex.I)) (hz v hv)
    have ha := W.smul_mem (1/2 : ℂ) (W.sub_mem hv hm)
    convert ha using 1
    ext i
    fin_cases i <;> simp [rz,dotProduct,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail] <;> ring_nf <;> simp [Complex.I_sq]
    ring
  have he0 : (![1,0] : Fin 2 → ℂ) ∈ W := by
    by_cases hzero : v 0=0
    · have hn : v 1 ≠ 0 := by
        intro hh
        apply hv0
        ext i
        fin_cases i <;> simp [hzero,hh]
      have hm := W.smul_mem (-(Complex.I)*(v 1)⁻¹) (hx _ h1)
      convert hm using 1
      ext i
      fin_cases i <;> simp [rx]
      field_simp
      ring_nf
      simp [Complex.I_sq]
    · have hm := W.smul_mem ((v 0)⁻¹) h0
      simpa [hzero] using hm
  have he1 : (![0,1] : Fin 2 → ℂ) ∈ W := by
    have hm := W.smul_mem (-(Complex.I)) (hx _ he0)
    convert hm using 1
    ext i
    fin_cases i <;> simp [rx]
  apply top_unique
  intro w _
  have hm := W.add_mem (W.smul_mem (w 0) he0) (W.smul_mem (w 1) he1)
  convert hm using 1
  ext i
  fin_cases i <;> simp

/-- Upper coordinates of the action on a beta eigenspace. -/
def restriction (s : Bool) (U : Spin) : Two := fun i j =>
  U ⟨i.val,by omega⟩ ⟨j.val,by omega⟩ +
    (if s then (-1 : ℂ) else 1)*U ⟨i.val,by omega⟩ ⟨j.val+2,by omega⟩

theorem word_beta (word : List (Fin 7)) :
    ParticleSubstrate.AlignedSpinLift.wordMatrix word*beta=
      beta*ParticleSubstrate.AlignedSpinLift.wordMatrix word := by
  induction word with
  | nil => simp [ParticleSubstrate.AlignedSpinLift.wordMatrix]
  | cons g gs ih =>
    simp only [ParticleSubstrate.AlignedSpinLift.wordMatrix]
    rw [Matrix.mul_assoc,ih,← Matrix.mul_assoc,generator_beta,Matrix.mul_assoc]

/-- Restriction is an actual intertwiner whenever the beta subspaces are invariant. -/
theorem restriction_intertwines (s : Bool) (U : Spin) (h : U*beta=beta*U) (v : Fin 2 → ℂ) :
    U*ᵥembed s v=embed s (restriction s U*ᵥv) := by
  have recover (w : Fin 4 → ℂ)
      (hw : beta*ᵥw=(if s then (-1 : ℂ) else 1) • w) : w=embed s ![w 0,w 1] := by
    have h0 := congrFun hw 0
    have h1 := congrFun hw 1
    cases s <;> simp [beta,mulVec,dotProduct,Fin.sum_univ_four] at h0 h1 ⊢ <;>
      ext i <;> fin_cases i <;> simp [embed,h0,h1]
  have heig : beta*ᵥ(U*ᵥembed s v)=(if s then (-1 : ℂ) else 1) • (U*ᵥembed s v) := by
    rw [mulVec_mulVec,← h,← mulVec_mulVec,embed_beta,mulVec_smul]
  have htop : (![(U*ᵥembed s v) 0,(U*ᵥembed s v) 1] : Fin 2 → ℂ)=restriction s U*ᵥv := by
    ext i
    cases s <;> fin_cases i <;>
      simp [embed,restriction,mulVec,dotProduct,Fin.sum_univ_two,Fin.sum_univ_four] <;> ring
  rw [recover _ heig,htop]

theorem restriction_rotations (s : Bool) :
    restriction s (ParticleSubstrate.AlignedSpinLift.wordMatrix [0,1,0,2,1,0])=rx ∧
      restriction s (ParticleSubstrate.AlignedSpinLift.wordMatrix [0,2])=rz := by
  rw [little_rotation_x,little_rotation_z]
  constructor <;> ext i j <;> cases s <;> fin_cases i <;> fin_cases j <;>
    norm_num [restriction,alpha,rx,rz,Matrix.mul_apply,Fin.sum_univ_four]

/-- The Q8 witnesses also prove irreducibility for the FULL positive lifted word action.
The two beta modules exhaust Spin4 by two_copies. This does not count all
irreps of the finite point group or quotient the scalar phase kernel. -/
theorem positive_word_irreducible (s : Bool) (W : Submodule ℂ (Fin 2 → ℂ))
    (h : ∀ word v, v ∈ W → restriction s (ParticleSubstrate.AlignedSpinLift.wordMatrix word)*ᵥv ∈ W) :
    W=⊥ ∨ W=⊤ := by
  apply quaternion_irreducible W
  · intro v hv
    simpa only [(restriction_rotations s).1] using h [0,1,0,2,1,0] v hv
  · intro v hv
    simpa only [(restriction_rotations s).2] using h [0,2] v hv

end ParticleAction.CatalogueSpin
