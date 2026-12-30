import ParticleSubstrate.SpinRootFamily
import ParticleSubstrate.GradedWalls
import E8Action.LocalUnitary
import E8Action.ReferenceDetuning
import E8Action.WallCoin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Wilson roots: the shared domain-wall Hamiltonian on the aligned geometry

The link is the affine directional transport of E8Action.LocalUnitary.coefficient,
not a second implementation of its axial coefficient. Its formula is
(beta + i alpha(n))/2. The two outer-wall blocks are identical. They mix gamma
chirality, so CoinWall's chirality-preserving no-go does not apply.

All 24 aligned roots are included. In the existing cubic-neighbour units
(chart/2), the six forward and six backward roots have spatial length 1;
the twelve silent roots have length sqrt(2). None has zero spatial projection.
Their unit directions give nilpotent normalized links, covariant for the full
PositiveCover with the canonical gradedDoubled action.

The additive Fourier Hamiltonian is exactly DomainWallSpectrum.H with the
root kinetic term and momentum-dependent Wilson detuning. At rest,
W = 6 a0 + 6 a1 + 12 a2 and delta = W-m0. E8Action supplies the attained
light gap and the squared spectral branches. This is a Hamiltonian identity;
it is not an equality to the logarithm of an arbitrary finite ordered tick.

On each cubic axis the kinetic velocity is v = 2(a0+a1)+4 sqrt(2) a2,
and the Wilson curvature is b = 2(a0+a1)+8 a2. At the Wilson point the
light squared branch is v^2 t^2 with an explicit global fourth-order error.
Away from that point the exact formula retains lightGap(delta+b(cos t-1))^2;
the true coefficient is v^2-b*lightGap(delta)*delta/sqrt(delta^2+1/4).
The axis-defect derivative proves this coefficient and a reversal-symmetric
counterexample excludes a mass-independent rate-only coefficient. An explicit global fourth-order bound also proves the corrected massive
axis expansion.
Equality of the three axis coefficients is not fourth-order rotational
isotropy. E8Action.D4Isotropy is a root-moment result and does not select
these independent orbit rates or identify the finite update scheme.

At a corner with n pi components, detuning at the Wilson point is
-4(a0+a1)n-8 a2 n(3-n). Every nonzero corner has a positive gap if
a0+a1>0 and a2>=0. With only silent links active the all-pi corner remains
ungapped; no universal doubler claim follows for unrestricted rates.

The Economy light operator in CyclicSeesaw is a distinct
flavor input. No intertwiner identifies its Fin 3 coordinate with ParticleSubstrate's
address glue keys or with ParticleAction's electric-charge catalogue. The Wilson walk
keeps those keys for any on-site coin. At the Wilson point a first-wall,
positive-gamma zero mode differs from every supplied reference background;
zero energy alone therefore cannot identify the reference. This does not
classify the separate Economy-selected mode as reference or charged lepton.
Its generation and electric-charge labels remain undetermined here.
The light-wire factorization, which no mass row uses, also used zero detuning on the reference wall
and a generation-space flip on the other wall. The present scalar coin has
equal detunings on both walls. No theorem here identifies its W-m0 with
that asymmetric model's delta_O. ParticleAction's conditional glued-register crossing
and charged-insertion selectors do not supply this Wilson-mode intertwiner.
-/
noncomputable section
namespace ParticleSubstrate.WilsonRoots
open Matrix E8Action ConcreteFermion AlignedSpinLift SpinRootFamily
open E8Action.ClockAlignment AlignedRootWalk ClockSymmetry
abbrev Root := AlignedRootWalk.Root

/-- Affine directional transport of the imported E8Action coefficients. -/
def along (n : Fin 3 → ℝ) : Spin :=
  LocalUnitary.coefficient 0 + (Complex.I/2) • (PinAction.spatial n-alpha 0)

theorem along_formula (n : Fin 3 → ℝ) :
    along n=(1/2 : ℂ) • ConcreteFermion.beta+(Complex.I/2) • PinAction.spatial n := by
  unfold along LocalUnitary.coefficient
  module

theorem along_axis (j : Fin 3) : along (Pi.single j 1)=LocalUnitary.coefficient j := by
  rw [along_formula]
  simp [PinAction.spatial,LocalUnitary.coefficient]

private theorem spatial_anti (n : Fin 3 → ℝ) :
    PinAction.spatial n*ConcreteFermion.beta = -(ConcreteFermion.beta*PinAction.spatial n) := by
  simp only [PinAction.spatial, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  have h := ConcreteFermion.clifford.2.2.2
  simp_rw [fun j => eq_neg_of_add_eq_zero_left (h j)]
  simp

theorem along_relations (n : Fin 3 → ℝ) (hn : ∑ j, n j^2=1) :
    along n*along n=0 ∧ along n*(along n)ᴴ+(along n)ᴴ*along n=1 := by
  have hA : PinAction.spatial n*PinAction.spatial n=1 := by
    rw [PinAction.spatial_square,hn]; simp
  have ha := spatial_anti n
  have hadj : (along n)ᴴ=(1/2 : ℂ) • ConcreteFermion.beta-(Complex.I/2) • PinAction.spatial n := by
    rw [along_formula]
    simp [conjTranspose_add,conjTranspose_smul,ConcreteFermion.beta_hermitian.eq,
      (PinAction.spatial_hermitian n).eq, RCLike.star_def, neg_div,neg_smul,sub_eq_add_neg]
  rw [hadj,along_formula]
  constructor <;> simp only [add_mul,mul_add,sub_mul,mul_sub,smul_mul_smul_comm,
    ConcreteFermion.beta_square,hA,ha,smul_neg] <;>
    norm_num [div_mul_div_comm,Complex.I_sq]; module

/-- Spatial displacement in the existing cubic-neighbour units (chart/2). -/
def displacement (r : Root) (j : Fin 3) : ℤ := chart r.val ⟨j.val+1,by omega⟩ / 2

def lengthSq (r : Root) : ℕ := if rootKind r=2 then 2 else 1

theorem geometry : ∀ r : Root,
    (∑ j : Fin 3, displacement r j^2)=(lengthSq r : ℤ) ∧
    ∃ j, displacement r j ≠ 0 := by decide +kernel

def length (r : Root) : ℝ := Real.sqrt (lengthSq r)
def direction (r : Root) (j : Fin 3) : ℝ := displacement r j / length r

theorem length_pos (r : Root) : 0 < length r := by
  unfold length lengthSq
  split_ifs <;> norm_num

theorem direction_unit (r : Root) : ∑ j, direction r j^2=1 := by
  have hs : ∑ j : Fin 3, (displacement r j : ℝ)^2=(lengthSq r : ℝ) := by
    exact_mod_cast (geometry r).1
  have h2 : length r^2=(lengthSq r : ℝ) := by
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  simp only [direction,div_pow,← Finset.sum_div]
  rw [hs,← h2,div_self (ne_of_gt (sq_pos_of_pos (length_pos r)))]

def coefficient (r : Root) : Spin := along (direction r)
def link (r : Root) : Mat := fromBlocks (coefficient r) 0 0 (coefficient r)

theorem link_relations (r : Root) : link r*link r=0 ∧ RootLinkSymbol.support (link r)=1 := by
  obtain ⟨h0,h1⟩ := along_relations _ (direction_unit r)
  change coefficient r*coefficient r=0 at h0
  change coefficient r*(coefficient r)ᴴ+(coefficient r)ᴴ*coefficient r=1 at h1
  constructor
  · simp [link,fromBlocks_multiply,h0]
  · simp only [RootLinkSymbol.support,link,fromBlocks_conjTranspose,fromBlocks_multiply,
      mul_zero,zero_mul,add_zero,zero_add,conjTranspose_zero]
    rw [fromBlocks_add,h1]
    simp [fromBlocks_one]

private theorem chart_double : ∀ r : Root, ∀ j : Fin 3,
    2*displacement r j=chart r.val ⟨j.val+1,by omega⟩ := by decide +kernel

private theorem time_table : ∀ r : Root, chart r.val 0=
    if rootKind r=0 then 2 else if rootKind r=1 then -2 else 0 := by decide +kernel

private theorem spatial_formula (r : Root) :
    PinAction.spatial (direction r) = (1/(2*(length r : ℂ))) •
      (AlignedSpinLift.clifford r.val-(chart r.val 0 : ℂ) • ConcreteFermion.beta) := by
  have he (j : Fin 3) : (displacement r j : ℂ)=(chart r.val ⟨j.val+1,by omega⟩ : ℂ)/2 := by
    have h : 2*(displacement r j : ℂ)=(chart r.val ⟨j.val+1,by omega⟩ : ℂ) := by
      exact_mod_cast chart_double r j
    linear_combination h/2
  simp only [PinAction.spatial,direction,Complex.ofReal_div,Complex.ofReal_intCast,he,
    AlignedSpinLift.clifford,add_sub_cancel_left,Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ring

private theorem spatial_transport (p : PositiveCover) (r : Root) :
    p.val.2.val*PinAction.spatial (direction r)=
      PinAction.spatial (direction (p • r))*p.val.2.val := by
  have hl : length (p • r)=length r := by simp [length,lengthSq,kind_invariant]
  have ht : chart (p • r).val 0=chart r.val 0 := by rw [time_table,time_table,kind_invariant]
  have hi : p.val.2.val*AlignedSpinLift.clifford r.val=AlignedSpinLift.clifford (p • r).val*p.val.2.val := p.property r.val
  rw [spatial_formula,spatial_formula,hl,ht]
  simp only [mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul]
  rw [hi,cover_fixes_beta]

private theorem coefficient_transport (p : PositiveCover) (r : Root) :
    p.val.2.val*coefficient r=coefficient (p • r)*p.val.2.val := by
  simp only [coefficient,along_formula,mul_add,add_mul,mul_smul_comm,smul_mul_assoc]
  rw [cover_fixes_beta,spatial_transport]

theorem link_covariant (p : PositiveCover) (r : Root) :
    link (p • r)=conjugate p (link r) := by
  have he : (representation p).val*link r=link (p • r)*(representation p).val := by
    change WallRest.gradedMatrix (chiralityGrade p) p.val.2.val*link r=
      link (p • r)*WallRest.gradedMatrix (chiralityGrade p) p.val.2.val
    cases h : chiralityGrade p <;>
      simp [WallRest.gradedMatrix,link,fromBlocks_multiply,coefficient_transport]
  have hu : (representation p).val*(representation p).valᴴ=1 := (representation p).property.2
  rw [conjugate,he,Matrix.mul_assoc,hu,mul_one]

def family : Family where
  link := link
  covariant := link_covariant
  nilpotent r := (link_relations r).1
  support_projector r := by rw [(link_relations r).2]; simp

/-- Wilson scalar at zero spatial momentum, with all 24 roots included. -/
def W (a : Fin 3 → ℝ) : ℝ := 6*a 0+6*a 1+12*a 2


theorem link_rest (r : Root) : RootLinkSymbol.matrix (link r) 1=WallCoin.beta8 := by
  have hs : coefficient r+(coefficient r)ᴴ=ConcreteFermion.beta := by
    simp [coefficient,along_formula,conjTranspose_add,conjTranspose_smul,
      ConcreteFermion.beta_hermitian.eq,(PinAction.spatial_hermitian _).eq,RCLike.star_def]
    module
  simp only [RootLinkSymbol.matrix,one_smul,star_one,link,fromBlocks_conjTranspose]
  rw [fromBlocks_add]
  simp only [conjTranspose_zero,zero_add,hs]
  simp [WallCoin.beta8]

theorem rest_sum (a : Fin 3 → ℝ) :
    (order.map fun r => (a (rootKind r) : ℂ) • RootLinkSymbol.matrix (link r) 1).sum=
      (W a : ℂ) • WallCoin.beta8 := by
  simp_rw [link_rest]
  have h (xs : List Root) :
      (xs.map fun r => (a (rootKind r) : ℂ) • WallCoin.beta8).sum=
        (((xs.map fun r => a (rootKind r)).sum : ℝ) : ℂ) • WallCoin.beta8 := by
    induction xs with
    | nil => simp
    | cons r xs ih => simp only [List.map_cons,List.sum_cons,ih,Complex.ofReal_add,add_smul]
  rw [h,rate_sum]
  rfl


/-- The coin here is a Hamiltonian term; no finite ordered tick is identified with its exponential. -/
def onsite (m0 : ℝ) : Mat :=
  fromBlocks ((-m0) • ConcreteFermion.beta) (DomainWallSpectrum.hop ConcreteFermion.beta gamma)
    (DomainWallSpectrum.back ConcreteFermion.beta gamma) ((-m0) • ConcreteFermion.beta)

theorem rest_hamiltonian (a : Fin 3 → ℝ) (m0 : ℝ) :
    (order.map fun r => (a (rootKind r) : ℂ) • RootLinkSymbol.matrix (link r) 1).sum+onsite m0=
      DomainWallSpectrum.H 0 ConcreteFermion.beta gamma (W a-m0) := by
  rw [rest_sum]
  simp only [WallCoin.beta8,onsite,fromBlocks_smul,fromBlocks_add,DomainWallSpectrum.H,zero_add,smul_zero]
  congr 1 <;> ext i j <;> simp [Complex.real_smul,sub_eq_add_neg] <;> ring

theorem massless_iff (a : Fin 3 → ℝ) (m0 : ℝ) :
    DetuningGap.lightGap (W a-m0)=0 ↔ m0=W a := by
  constructor
  · intro h
    have he := DetuningGap.gap_relation (W a-m0)
    rw [h] at he
    nlinarith [sq_nonneg (W a-m0)]
  · intro h; rw [h,sub_self,DetuningGap.light_gap_zero]


/-- The Wilson coefficient evades CoinWall's extra gamma-preservation hypothesis. -/
theorem coefficient_changes_chirality (r : Root) :
    coefficient r*gamma-gamma*coefficient r=ConcreteFermion.beta*gamma := by
  simp only [coefficient,along_formula,mul_add,add_mul,smul_mul_assoc,mul_smul_comm,
    beta_gamma,PinAction.spatial,Finset.sum_mul,Finset.mul_sum,alpha_gamma]
  module

/-! The finite table is the full ordered root geometry, not a selected stencil. -/
abbrev Datum := Fin 3 × (Fin 3 → ℤ)
def rootData : List Datum :=
  [(0, ![0,0,-1]),
    (0, ![0,-1,0]),
    (0, ![-1,0,0]),
    (0, ![1,0,0]),
    (0, ![0,1,0]),
    (0, ![0,0,1]),
    (1, ![0,0,-1]),
    (1, ![0,-1,0]),
    (1, ![-1,0,0]),
    (1, ![1,0,0]),
    (1, ![0,1,0]),
    (1, ![0,0,1]),
    (2, ![0,-1,-1]),
    (2, ![-1,0,-1]),
    (2, ![-1,-1,0]),
    (2, ![1,0,-1]),
    (2, ![0,1,-1]),
    (2, ![1,-1,0]),
    (2, ![-1,1,0]),
    (2, ![0,-1,1]),
    (2, ![-1,0,1]),
    (2, ![1,1,0]),
    (2, ![1,0,1]),
    (2, ![0,1,1])]

theorem root_data : order.map (fun r => (rootKind r,displacement r))=rootData := by
  decide +kernel

def datumLength (d : Datum) : ℝ := Real.sqrt (if d.1=2 then 2 else 1)
def datumPhase (d : Datum) (k : Fin 3 → ℝ) : ℝ := ∑ j, (d.2 j : ℝ)*k j

def scalar (a : Fin 3 → ℝ) (k : Fin 3 → ℝ) : ℝ :=
  (rootData.map fun d => a d.1*Real.cos (datumPhase d k)).sum

def vector (a : Fin 3 → ℝ) (k : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  -(rootData.map fun d => a d.1*((d.2 j : ℝ)/datumLength d)*Real.sin (datumPhase d k)).sum

def kinetic (a : Fin 3 → ℝ) (k : Fin 3 → ℝ) : Spin := PinAction.spatial (vector a k)

def hamiltonian (a : Fin 3 → ℝ) (m0 : ℝ) (k : Fin 3 → ℝ) : Mat :=
  DomainWallSpectrum.H (kinetic a k) ConcreteFermion.beta gamma (scalar a k-m0)


def character (d : Datum) (k : Fin 3 → ℝ) : ℂ :=
  (Real.cos (datumPhase d k) : ℂ)+Complex.I*(Real.sin (datumPhase d k) : ℂ)

def datumLink (d : Datum) : Mat :=
  let c := along (fun j => (d.2 j : ℝ)/datumLength d)
  fromBlocks c 0 0 c

private theorem datum_link (r : Root) : datumLink (rootKind r,displacement r)=link r := by
  have hl : datumLength (rootKind r,displacement r)=length r := by
    unfold datumLength length lengthSq
    split_ifs <;> norm_num
  simp only [datumLink,link,coefficient,hl]
  rfl

/-- The additive root Hamiltonian, not the logarithm of an unproved ordered tick. -/
def rootHamiltonian (a : Fin 3 → ℝ) (m0 : ℝ) (k : Fin 3 → ℝ) : Mat :=
  (order.map fun r => (a (rootKind r) : ℂ) •
    RootLinkSymbol.matrix (link r) (character (rootKind r,displacement r) k)).sum+onsite m0

private theorem along_symbol (n : Fin 3 → ℝ) (t : ℝ) :
    RootLinkSymbol.matrix (along n) ((Real.cos t : ℂ)+Complex.I*(Real.sin t : ℂ))=
      (Real.cos t : ℂ) • ConcreteFermion.beta-(Real.sin t : ℂ) • PinAction.spatial n := by
  have hadj : (along n)ᴴ=(1/2 : ℂ) • ConcreteFermion.beta-(Complex.I/2) • PinAction.spatial n := by
    rw [along_formula]
    simp [conjTranspose_add,conjTranspose_smul,ConcreteFermion.beta_hermitian.eq,
      (PinAction.spatial_hermitian n).eq,RCLike.star_def,neg_div,neg_smul,sub_eq_add_neg]
  have hz : star ((Real.cos t : ℂ)+Complex.I*(Real.sin t : ℂ))=
      (Real.cos t : ℂ)-Complex.I*(Real.sin t : ℂ) := by
    simp only [RCLike.star_def,map_add,map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul,sub_eq_add_neg]
  rw [RootLinkSymbol.matrix,hadj,along_formula,hz]
  simp only [smul_add,smul_sub,smul_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring_nf
  simp [Complex.I_sq,sub_eq_add_neg]

set_option maxHeartbeats 4000000 in
/-- The actual complete root Fourier sum has the shared domain-wall form. -/
theorem root_hamiltonian_eq (a : Fin 3 → ℝ) (m0 : ℝ) (k : Fin 3 → ℝ) :
    rootHamiltonian a m0 k=hamiltonian a m0 k := by
  have hmap : (order.map fun r => (a (rootKind r) : ℂ) •
      RootLinkSymbol.matrix (link r) (character (rootKind r,displacement r) k)).sum=
      (rootData.map fun d => (a d.1 : ℂ) • RootLinkSymbol.matrix (datumLink d) (character d k)).sum := by
    conv_rhs => rw [← root_data,List.map_map]
    congr 1
    apply List.map_congr_left
    intro r _
    dsimp only [Function.comp_apply]
    rw [datum_link]
  unfold rootHamiltonian
  rw [hmap]
  have hsym (d : Datum) : RootLinkSymbol.matrix (datumLink d) (character d k)=
      fromBlocks
        ((Real.cos (datumPhase d k) : ℂ) • ConcreteFermion.beta-
          (Real.sin (datumPhase d k) : ℂ) • PinAction.spatial (fun j => (d.2 j : ℝ)/datumLength d)) 0 0
        ((Real.cos (datumPhase d k) : ℂ) • ConcreteFermion.beta-
          (Real.sin (datumPhase d k) : ℂ) • PinAction.spatial (fun j => (d.2 j : ℝ)/datumLength d)) := by
    have h := along_symbol (fun j => (d.2 j : ℝ)/datumLength d) (datumPhase d k)
    ext (i|i) (j|j)
    · exact congrArg (fun A : Spin => A i j) h
    · simp [RootLinkSymbol.matrix,datumLink,fromBlocks_conjTranspose]
    · simp [RootLinkSymbol.matrix,datumLink,fromBlocks_conjTranspose]
    · exact congrArg (fun A : Spin => A i j) h

  simp_rw [hsym]
  ext (i|i) (j|j) <;>
    simp [hamiltonian,DomainWallSpectrum.H,onsite,kinetic,PinAction.spatial,vector,scalar,
      rootData,Fin.sum_univ_three,Complex.real_smul] <;> ring

/-- Coordinate-axis velocity and Wilson curvature are fixed by the supplied orbit rates. -/
def velocity (a : Fin 3 → ℝ) : ℝ := 2*(a 0+a 1)+4*Real.sqrt 2*a 2
def curvature (a : Fin 3 → ℝ) : ℝ := 2*(a 0+a 1)+8*a 2

theorem scalar_axis (a : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) :
    scalar a (Pi.single j t)=W a+curvature a*(Real.cos t-1) := by
  fin_cases j <;>
    norm_num [scalar,rootData,datumPhase,Fin.sum_univ_three,Pi.single_apply,W,curvature,
      Real.cos_neg] <;> ring

theorem vector_axis (a : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) :
    vector a (Pi.single j t)=Pi.single j (-(velocity a*Real.sin t)) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hn := ne_of_gt (Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num))
  ext i
  fin_cases j <;> fin_cases i <;>
    norm_num [vector,rootData,datumPhase,datumLength,Fin.sum_univ_three,Pi.single_apply,
      velocity,Real.sin_neg] <;> field_simp <;> linear_combination 4*a 2*Real.sin t*hs

private theorem kinetic_gamma (a : Fin 3 → ℝ) (k : Fin 3 → ℝ) :
    kinetic a k*gamma=gamma*kinetic a k := by
  simp [kinetic,PinAction.spatial,Finset.sum_mul,Finset.mul_sum,alpha_gamma]

/-- The exact Hamiltonian branches, without a finite-tick factor-order claim. -/
theorem energy_branches (a : Fin 3 → ℝ) (m0 : ℝ) (k : Fin 3 → ℝ)
    (v : Sites → ℂ) (hv : v ≠ 0) (E : ℝ)
    (he : hamiltonian a m0 k*ᵥv=E • v) :
    E^2=(∑ j, vector a k j^2)+DetuningGap.lightGap (scalar a k-m0)^2 ∨
    E^2=(∑ j, vector a k j^2)+(DetuningGap.lightGap (scalar a k-m0)+1)^2 := by
  have hK : kinetic a k*kinetic a k=(∑ j, vector a k j^2) • (1 : Spin) := by
    rw [kinetic,PinAction.spatial_square]
    ext i j
    simp [Matrix.smul_apply,smul_eq_mul,Complex.real_smul]
  exact DomainWallSpectrum.energy_branches _ _ _ _ _ _ beta_square gamma_square beta_gamma
    hK (spatial_anti _) (kinetic_gamma a k) v hv he

/-- Exact light squared branch on every cubic axis; away from the Wilson point,
the Wilson detuning also varies with momentum. -/
theorem axis_light_formula (a : Fin 3 → ℝ) (m0 : ℝ) (j : Fin 3) (t : ℝ) :
    (∑ i, vector a (Pi.single j t) i^2)+DetuningGap.lightGap (scalar a (Pi.single j t)-m0)^2=
      (velocity a*Real.sin t)^2+
        DetuningGap.lightGap (W a-m0+curvature a*(Real.cos t-1))^2 := by
  rw [vector_axis,scalar_axis]
  have hs : (∑ i : Fin 3, (Pi.single j (-(velocity a*Real.sin t)) i)^2)=
      (velocity a*Real.sin t)^2 := by fin_cases j <;> simp [Pi.single_apply]
  rw [hs]
  congr 2
  ring_nf

private theorem sin_error (t : ℝ) : |Real.sin t^2-t^2|≤t^4/3 := by
  have he : |Real.sin t-t|≤|t|^3/6 := by simpa [abs_sub_comm] using Real.abs_sub_sin_le t
  have hp : |Real.sin t+t|≤2*|t| := by
    exact (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_abs (x:=t)])
  have h4 : |t|^4=t^4 := by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,sq_abs]; ring
  calc
    _ = |Real.sin t-t| *|Real.sin t+t| := by rw [← abs_mul]; congr 1; ring
    _ ≤ (|t|^3/6)*(2*|t|) := mul_le_mul he hp (abs_nonneg _) (by positivity)
    _ = t^4/3 := by rw [show |t|^3/6*(2*|t|)=|t|^4/3 by ring,h4]

private theorem cos_error (t : ℝ) : 0≤1-Real.cos t ∧ 1-Real.cos t≤t^2/2 := by
  have hh := Real.sin_sq_le_sq (x:=t/2)
  have hc := Real.cos_two_mul (t/2)
  have hsc := Real.sin_sq_add_cos_sq (t/2)
  have ht : 2*(t/2)=t := by ring
  rw [ht] at hc
  constructor
  · linarith [Real.cos_le_one t]
  · nlinarith

/-- Global fourth-order error for the light squared branch at the Wilson point. -/
private theorem wilson_error (v b t : ℝ) :
    |(v*Real.sin t)^2+E8Action.DetuningGap.lightGap (b*(Real.cos t-1))^2-v^2*t^2|≤
      (v^2/3+b^2/4)*t^4 := by
  have hm := (E8Action.DetuningGap.gap_le (b*(Real.cos t-1))).1
  have hr := E8Action.DetuningGap.gap_relation (b*(Real.cos t-1))
  have hs := sin_error t
  obtain ⟨hc0,hc1⟩ := cos_error t
  have hc2 : (1-Real.cos t)^2 ≤ (t^2/2)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (show 0≤t^2/2+(1-Real.cos t) by positivity)]
  have hc3 := mul_le_mul_of_nonneg_left hc2 (sq_nonneg b)
  have hmass : E8Action.DetuningGap.lightGap (b*(Real.cos t-1))^2≤b^2*t^4/4 := by
    nlinarith [hc3]
  calc
    _ = |v^2*(Real.sin t^2-t^2)+E8Action.DetuningGap.lightGap (b*(Real.cos t-1))^2| := by congr 1; ring
    _ ≤ |v^2*(Real.sin t^2-t^2)|+|E8Action.DetuningGap.lightGap (b*(Real.cos t-1))^2| := abs_add_le _ _
    _ = v^2*|Real.sin t^2-t^2|+E8Action.DetuningGap.lightGap (b*(Real.cos t-1))^2 := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg v)]
      rw [abs_of_nonneg (sq_nonneg (E8Action.DetuningGap.lightGap (b*(Real.cos t-1))))]
    _ ≤ v^2*(t^4/3)+b^2*t^4/4 := add_le_add (mul_le_mul_of_nonneg_left hs (sq_nonneg v)) hmass
    _ = _ := by ring

/-- At the Wilson point, the light branch is v²t² + O(t⁴) on every cubic axis,
with the same derived v in all three directions. The displayed constant is global. -/
theorem axis_wilson_error (a : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) :
    |(∑ i, vector a (Pi.single j t) i^2)+
      DetuningGap.lightGap (scalar a (Pi.single j t)-W a)^2-(velocity a)^2*t^2|≤
      ((velocity a)^2/3+(curvature a)^2/4)*t^4 := by
  rw [axis_light_formula]
  simpa only [sub_self,zero_add] using wilson_error (velocity a) (curvature a) t


theorem hamiltonian_rest (a : Fin 3 → ℝ) (m0 : ℝ) :
    hamiltonian a m0 0=DomainWallSpectrum.H 0 ConcreteFermion.beta gamma (W a-m0) := by
  have hs : scalar a 0=W a := by simpa using scalar_axis a 0 0
  have hv : vector a 0=0 := by simpa using vector_axis a 0 0
  simp [hamiltonian,kinetic,hs,hv,PinAction.spatial]

/-- The light gap is an attained rest eigenvalue, by E8Action's spectrum theorem. -/
theorem rest_light_eigenvalue (a : Fin 3 → ℝ) (m0 : ℝ) :
    ∃ psi : Sites → ℂ, psi ≠ 0 ∧
      rootHamiltonian a m0 0*ᵥpsi=(DetuningGap.lightGap (W a-m0) : ℂ) • psi := by
  rw [root_hamiltonian_eq,hamiltonian_rest]
  simpa [ConcreteFermion.hamiltonian,DomainWallSpectrum.momentum] using
    WallRest.light_eigenvalue (W a-m0)

private theorem gap_sq_deriv (d : ℝ) :
    HasDerivAt (fun x => DetuningGap.lightGap x^2)
      (2*DetuningGap.lightGap d*d/Real.sqrt (d^2+1/4)) d := by
  have hpos : Real.sqrt (d^2+1/4)≠0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have h := (((((hasDerivAt_id d).pow 2).add_const (1/4)).sqrt
    (show d^2+1/4≠0 by positivity)).sub_const (1/2)).pow 2
  convert h using 1
  · funext x; rfl
  · dsimp [DetuningGap.lightGap]
    field_simp

private def defectEnergy (v b d u : ℝ) : ℝ := v^2*(2*u-u^2)+DetuningGap.lightGap (d-b*u)^2

private theorem defect_deriv (v b d : ℝ) :
    HasDerivAt (defectEnergy v b d)
      (2*(v^2-b*DetuningGap.lightGap d*d/Real.sqrt (d^2+1/4))) 0 := by
  have hd : HasDerivAt (fun u : ℝ => d-b*u) (-b) 0 := by
    convert (hasDerivAt_const (0:ℝ) d).sub ((hasDerivAt_id (0:ℝ)).const_mul b) using 1 <;> first | rfl | ring
  have hg : HasDerivAt (fun x => DetuningGap.lightGap x^2)
      (2*DetuningGap.lightGap d*d/Real.sqrt (d^2+1/4)) (d-b*0) := by simpa using gap_sq_deriv d
  have hgap := hg.comp 0 hd
  have hk := (((hasDerivAt_id (0:ℝ)).const_mul 2).sub ((hasDerivAt_id (0:ℝ)).pow 2)).const_mul (v^2)
  convert hk.add hgap using 1
  · funext u; dsimp [defectEnergy]
  · dsimp; ring

/-- The massive quadratic coefficient includes Wilson curvature as well as rates. -/
def squaredSpeed (a : Fin 3 → ℝ) (m0 : ℝ) : ℝ :=
  (velocity a)^2-curvature a*DetuningGap.lightGap (W a-m0)*(W a-m0)/
    Real.sqrt ((W a-m0)^2+1/4)

/-- The exact axis energy as a function of u=1-cos(t). Its derivative at zero
is twice the true quadratic coefficient in t, since u=t²/2+O(t⁴). -/
def axisDefect (a : Fin 3 → ℝ) (m0 u : ℝ) : ℝ :=
  defectEnergy (velocity a) (curvature a) (W a-m0) u

theorem axis_defect_derivative (a : Fin 3 → ℝ) (m0 : ℝ) :
    HasDerivAt (axisDefect a m0) (2*squaredSpeed a m0) 0 :=
  defect_deriv _ _ _

theorem axis_defect_formula (a : Fin 3 → ℝ) (m0 : ℝ) (j : Fin 3) (t : ℝ) :
    axisDefect a m0 (1-Real.cos t)=
      (∑ i, vector a (Pi.single j t) i^2)+DetuningGap.lightGap (scalar a (Pi.single j t)-m0)^2 := by
  rw [axis_light_formula]
  unfold axisDefect defectEnergy
  have hk : (velocity a)^2*(2*(1-Real.cos t)-(1-Real.cos t)^2)=
      (velocity a*Real.sin t)^2 := by
    linear_combination -(velocity a)^2*Real.sin_sq_add_cos_sq t
  rw [hk]
  congr 2
  ring_nf

/-- Even reversal-symmetric axial rates do not give a mass-independent speed.
This is a counterexample, not a selected rate or mass parameter. -/
theorem massive_speed_counterexample :
    squaredSpeed (![1/2,1/2,0]) (W (![1/2,1/2,0])-1) <
      (velocity (![1/2,1/2,0]))^2 := by
  have hm : 0<DetuningGap.lightGap 1 := by
    have h0 := (DetuningGap.gap_le 1).1
    have hr := DetuningGap.gap_relation 1
    nlinarith
  have hp : 0<2*DetuningGap.lightGap 1/Real.sqrt (1^2+1/4) := by positivity
  norm_num [squaredSpeed,W,velocity,curvature] at hp ⊢
  linarith

private theorem sqrt_remainder (d h : ℝ) :
    let S := Real.sqrt (d^2+1/4)
    let T := Real.sqrt ((d+h)^2+1/4)
    0≤T-S-d/S*h ∧ T-S-d/S*h≤h^2 := by
  intro S T
  have hS : S^2=d^2+1/4 := Real.sq_sqrt (by positivity)
  have hT : T^2=(d+h)^2+1/4 := Real.sq_sqrt (by positivity)
  have hSpos : 0<S := Real.sqrt_pos.2 (by positivity)
  have hTpos : 0<T := Real.sqrt_pos.2 (by positivity)
  have hSmin : 1/2≤S := by nlinarith [sq_nonneg d]
  have hid : (S*T)^2-(S^2+d*h)^2=h^2/4 := by
    rw [mul_pow,hT,hS]; ring
  have hlow : S^2+d*h≤S*T := by
    by_cases hz : S^2+d*h≤0
    · exact hz.trans (le_of_lt (mul_pos hSpos hTpos))
    · have hp : 0<S^2+d*h := lt_of_not_ge hz
      have hsq : (S^2+d*h)^2≤(S*T)^2 := by nlinarith [sq_nonneg h]
      exact (sq_le_sq₀ hp.le (le_of_lt (mul_pos hSpos hTpos))).mp hsq
  have hup : S*T-(S^2+d*h)≤h^2/2 := by nlinarith [sq_nonneg (T-S)]
  have he : T-S-d/S*h=(S*T-(S^2+d*h))/S := by field_simp; ring
  rw [he]
  constructor
  · exact div_nonneg (sub_nonneg.mpr hlow) (le_of_lt hSpos)
  · apply (div_le_iff₀ hSpos).2
    have hmul := mul_le_mul_of_nonneg_left hSmin (sq_nonneg h)
    nlinarith

private theorem gap_remainder (d h : ℝ) :
    |DetuningGap.lightGap (d+h)^2-DetuningGap.lightGap d^2-
      (2*DetuningGap.lightGap d*d/Real.sqrt (d^2+1/4))*h|≤h^2 := by
  have hb := sqrt_remainder d h
  dsimp only at hb
  have hs : Real.sqrt (d^2+1/4)≠0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have he : 2*DetuningGap.lightGap d*d/Real.sqrt (d^2+1/4)=
      2*d-d/Real.sqrt (d^2+1/4) := by
    unfold DetuningGap.lightGap
    field_simp
  rw [he,WallRest.light_square_formula,WallRest.light_square_formula]
  rw [abs_le]
  constructor <;> nlinarith [hb.1,hb.2]
private theorem cos_fourth (t : ℝ) : |1-Real.cos t-t^2/2|≤t^4/24 := by
  have hs := sin_error (t/2)
  have hc := Real.cos_two_mul (t/2)
  have ht : 2*(t/2)=t := by ring
  rw [ht] at hc
  have hid : 1-Real.cos t-t^2/2=2*(Real.sin (t/2)^2-(t/2)^2) := by
    nlinarith [Real.sin_sq_add_cos_sq (t/2)]
  rw [hid,abs_mul]
  rw [abs_of_pos (show (0:ℝ)<2 by norm_num)]
  calc
    _ ≤ 2*((t/2)^4/3) := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = _ := by ring

private theorem defect_square (b t : ℝ) : (b*(Real.cos t-1))^2≤b^2*t^4/4 := by
  obtain ⟨hc0,hc1⟩ := cos_error t
  have hc2 : (1-Real.cos t)^2 ≤ (t^2/2)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (show 0≤t^2/2+(1-Real.cos t) by positivity)]
  have hc3 := mul_le_mul_of_nonneg_left hc2 (sq_nonneg b)
  nlinarith

/-- True global fourth-order bound including the massive Wilson curvature correction. -/
private theorem massive_error (v b d t : ℝ) :
    |(v*Real.sin t)^2+DetuningGap.lightGap (d+b*(Real.cos t-1))^2-
      (DetuningGap.lightGap d^2+
        (v^2-b*DetuningGap.lightGap d*d/Real.sqrt (d^2+1/4))*t^2)|≤
      (v^2/3+b^2/4+|2*b*DetuningGap.lightGap d*d/Real.sqrt (d^2+1/4)|/24)*t^4 := by
  let p := 2*DetuningGap.lightGap d*d/Real.sqrt (d^2+1/4)
  let h := b*(Real.cos t-1)
  let A := DetuningGap.lightGap (d+h)^2-DetuningGap.lightGap d^2-p*h
  have hA : |A|≤b^2*t^4/4 := (gap_remainder d h).trans (defect_square b t)
  have hs : |v^2*(Real.sin t^2-t^2)|≤v^2*(t^4/3) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg v)]
    exact mul_le_mul_of_nonneg_left (sin_error t) (sq_nonneg v)
  have hc : |p*b*(Real.cos t-1+t^2/2)|≤|p*b| *(t^4/24) := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hid : Real.cos t-1+t^2/2= -(1-Real.cos t-t^2/2) := by ring
    rw [hid,abs_neg]
    exact cos_fourth t
  have hid : (v*Real.sin t)^2+DetuningGap.lightGap (d+b*(Real.cos t-1))^2-
      (DetuningGap.lightGap d^2+
        (v^2-b*DetuningGap.lightGap d*d/Real.sqrt (d^2+1/4))*t^2)=
      (v^2*(Real.sin t^2-t^2)+A)+p*b*(Real.cos t-1+t^2/2) := by
    dsimp [A,h,p]; ring
  rw [hid]
  calc
    _ ≤ (|v^2*(Real.sin t^2-t^2)|+|A|)+|p*b*(Real.cos t-1+t^2/2)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (v^2*(t^4/3)+b^2*t^4/4)+|p*b| *(t^4/24) := add_le_add (add_le_add hs hA) hc
    _ = _ := by
      dsimp [p]
      rw [show 2*DetuningGap.lightGap d*d/Real.sqrt (d^2+1/4)*b=
        2*b*DetuningGap.lightGap d*d/Real.sqrt (d^2+1/4) by ring]
      ring


/-- The true massive light-branch expansion, with a global explicit fourth-order
remainder and the detuning-dependent quadratic coefficient. -/
theorem axis_massive_error (a : Fin 3 → ℝ) (m0 : ℝ) (j : Fin 3) (t : ℝ) :
    |(∑ i, vector a (Pi.single j t) i^2)+DetuningGap.lightGap (scalar a (Pi.single j t)-m0)^2-
      (DetuningGap.lightGap (W a-m0)^2+squaredSpeed a m0*t^2)|≤
      ((velocity a)^2/3+(curvature a)^2/4+
        |2*curvature a*DetuningGap.lightGap (W a-m0)*(W a-m0)/
          Real.sqrt ((W a-m0)^2+1/4)|/24)*t^4 := by
  rw [axis_light_formula]
  exact massive_error (velocity a) (curvature a) (W a-m0) t

/-- A nonzero corner is not automatically gapped: rates are still free. -/
theorem zero_rates_corner_counterexample (b : Fin 3 → Bool) :
    scalar (fun _ => 0) (fun j => if b j then Real.pi else 0)=0 ∧
    vector (fun _ => 0) (fun j => if b j then Real.pi else 0)=0 ∧
    DetuningGap.lightGap (scalar (fun _ => 0) (fun j => if b j then Real.pi else 0)-W (fun _ => 0))=0 := by
  refine ⟨by simp [scalar,rootData], ?_, by simp [scalar,rootData,W,DetuningGap.light_gap_zero]⟩
  ext j; simp [vector,rootData]

def corner (b : Fin 3 → Bool) (j : Fin 3) : ℝ := if b j then Real.pi else 0
def cornerCount (b : Fin 3 → Bool) : ℕ := (Finset.univ.filter fun j => b j=true).card

private theorem fin3_univ : (Finset.univ : Finset (Fin 3))={0,1,2} := by decide +kernel

private theorem bool_coordinates (b : Fin 3 → Bool) : b=![b 0,b 1,b 2] := by
  ext j; fin_cases j <;> rfl

theorem corner_values (a : Fin 3 → ℝ) (b : Fin 3 → Bool) :
    vector a (corner b)=0 ∧
    scalar a (corner b)-W a=
      -4*(a 0+a 1)*(cornerCount b : ℝ)-8*a 2*(cornerCount b : ℝ)*(3-(cornerCount b : ℝ)) := by
  constructor
  · funext j
    rw [bool_coordinates b]
    generalize b 0=x, b 1=y, b 2=z
    cases x <;> cases y <;> cases z <;> fin_cases j <;>
      norm_num [vector,scalar,rootData,datumPhase,datumLength,corner,cornerCount,
        Fin.sum_univ_three,fin3_univ,Finset.filter_insert,Finset.filter_singleton,W,
        Real.sin_add,Real.sin_neg,Real.cos_add,Real.cos_neg]
  · rw [bool_coordinates b]
    generalize b 0=x, b 1=y, b 2=z
    cases x <;> cases y <;> cases z <;>
      norm_num [vector,scalar,rootData,datumPhase,datumLength,corner,cornerCount,
        Fin.sum_univ_three,fin3_univ,Finset.filter_insert,Finset.filter_singleton,W,
        Real.sin_add,Real.sin_neg,Real.cos_add,Real.cos_neg] <;> ring

private theorem gap_square_mono (x y : ℝ) (h : x^2 ≤ y^2) :
    DetuningGap.lightGap x ≤ DetuningGap.lightGap y := by
  unfold DetuningGap.lightGap
  exact sub_le_sub_right (Real.sqrt_le_sqrt (by linarith)) _

/-- The active axial orbit, rather than symmetry alone, removes every corner twin.
The bound is explicit in the rates and makes no choice of their value. -/
theorem corner_gap (a : Fin 3 → ℝ) (hB : 0<a 0+a 1) (hS : 0≤a 2)
    (b : Fin 3 → Bool) (hb : 1≤cornerCount b) :
    0<DetuningGap.lightGap (4*(a 0+a 1)) ∧
      DetuningGap.lightGap (4*(a 0+a 1)) ≤ DetuningGap.lightGap (scalar a (corner b)-W a) := by
  have hn : (1 : ℝ)≤cornerCount b := by exact_mod_cast hb
  have hn3 : (cornerCount b : ℝ)≤3 := by
    have h : cornerCount b≤3 := by
      simpa [cornerCount] using (Finset.card_le_card
        (Finset.filter_subset (fun j : Fin 3 => b j=true) Finset.univ))
    exact_mod_cast h
  have hd := (corner_values a b).2
  have hterm : 0≤8*a 2*(cornerCount b : ℝ)*(3-(cornerCount b : ℝ)) := by positivity
  have hdle : 4*(a 0+a 1)≤ -(scalar a (corner b)-W a) := by
    nlinarith [mul_nonneg (le_of_lt hB) (sub_nonneg.mpr hn)]
  constructor
  · have h0 := (DetuningGap.gap_le (4*(a 0+a 1))).1
    have hr := DetuningGap.gap_relation (4*(a 0+a 1))
    nlinarith [sq_pos_of_pos (show 0<4*(a 0+a 1) by positivity)]
  · apply gap_square_mono
    have hp : 0≤ -(scalar a (corner b)-W a)-4*(a 0+a 1) := by linarith
    have hq : 0≤ -(scalar a (corner b)-W a)+4*(a 0+a 1) := by linarith
    nlinarith [mul_nonneg hp hq]


/-- E8Action's standard twin bound is recovered when the supplied axial sum is
one half. No physical value of an orbit rate is selected by this corollary. -/
theorem standard_twin_gap (a : Fin 3 → ℝ) (hB : a 0+a 1=1/2) (hS : 0≤a 2)
    (b : Fin 3 → Bool) (hb : 1≤cornerCount b) :
    (1.56 : ℝ)<DetuningGap.lightGap (scalar a (corner b)-W a) := by
  have h := (corner_gap a (by rw [hB]; norm_num) hS b hb).2
  have ht := DetuningGap.twin_gap (n:=1) (by decide +kernel)
  norm_num [hB] at h ht
  norm_num at ⊢
  exact ht.trans_le h

/-- A nonzero silent-only stencil has an ungapped nonzero corner at its Wilson point. -/
theorem silent_corner_counterexample (u : ℝ) :
    vector (![0,0,u]) (corner (fun _ => true))=0 ∧
    scalar (![0,0,u]) (corner (fun _ => true))=W (![0,0,u]) ∧
    DetuningGap.lightGap (scalar (![0,0,u]) (corner (fun _ => true))-W (![0,0,u]))=0 := by
  obtain ⟨hv,hs⟩ := corner_values (![0,0,u]) (fun _ => true)
  have he : scalar (![0,0,u]) (corner (fun _ => true))=W (![0,0,u]) := by
    norm_num [cornerCount,fin3_univ,Finset.filter_insert,Finset.filter_singleton] at hs
    exact sub_eq_zero.mp hs
  exact ⟨hv,he,by rw [he,sub_self,DetuningGap.light_gap_zero]⟩

/-- A Wilson family still preserves ParticleSubstrate address keys for every on-site coin.
This is not the flavor permutation in the separate cyclic light operator. -/
theorem walk_preserves_keys (q : ℕ) [NeZero q] (hq : 2 ∣ q) (a : Fin 3 → ℝ)
    (coin : ℝ → Mat) (t : ℝ) (key : E8Substrate.Glue) :
    AlignedRootWalk.projector q hq key *
      SpinRootFamily.walk family q (fun r => a (rootKind r)) coin t =
      SpinRootFamily.walk family q (fun r => a (rootKind r)) coin t *
        AlignedRootWalk.projector q hq key :=
  AlignedRootWalk.walk_preserves_generation q hq family.link family.nilpotent
    family.support_projector _ coin t key

/-- At the Wilson point, zero energy alone does not identify the reference.
The witness is on the first wall with positive gamma chirality. This is not an
Economy/flavor-to-catalogue intertwiner and assigns no electric charge. -/
theorem wilson_zero_not_reference (a : Fin 3 → ℝ) :
    ∃ psi : Sites → ℂ, psi ≠ 0 ∧ rootHamiltonian a (W a) 0*ᵥpsi=0 ∧
      (∀ i, psi (.inr i)=0) ∧
      gamma*ᵥ(fun i => psi (.inl i))=(fun i => psi (.inl i)) ∧
      ∀ r : Fin 2 → ℂ, psi ≠ ChiralityConvention.physicalBackground r := by
  let psi := zeroState (![1,0,0,0] : Fin 4 → ℂ)
  refine ⟨psi, ?_, ?_, ?_, (wall_chirality _).1, ?_⟩
  · intro h
    have he := congrFun h (.inl 0)
    norm_num [psi,zeroState] at he
  · rw [root_hamiltonian_eq,hamiltonian_rest,sub_self]
    have he : ConcreteFermion.hamiltonian 0 0*ᵥpsi=0 := by
      rw [kernel_coordinates]
      norm_num [psi,zeroState]
    simpa [ConcreteFermion.hamiltonian,DomainWallSpectrum.momentum] using he
  · intro i; fin_cases i <;> rfl
  · intro r h
    rw [ReferenceDetuning.physical_form] at h
    have he := congrFun h (.inl 0)
    norm_num [psi,zeroState] at he

/-! ## The cubic restriction

With the silent roots off and the forward and backward rates `1/4` each, the root Hamiltonian is
E8Action's cubic sine model (`ConcreteFermion.hamiltonian`) at reflected momentum, with detuning
`Σⱼ cos kⱼ − m0`. So the cubic model is a restriction of this one, not a second fermion. The
fixed walk (`FixedWalk.fixedRates`, silent rate `√2/12`) is not this restriction: the silent
roots change the line at order `k⁴` (isotropy) while keeping the light velocity. -/

/-- The rates of the cubic restriction. -/
def cubicRates : Fin 3 → ℝ := ![1/4, 1/4, 0]

theorem vector_cubic (k : Fin 3 → ℝ) (j : Fin 3) : vector cubicRates k j = -Real.sin (k j) := by
  fin_cases j <;>
    norm_num [vector, rootData, datumPhase, datumLength, Fin.sum_univ_three, cubicRates,
      Real.sin_neg] <;> ring

theorem scalar_cubic (k : Fin 3 → ℝ) : scalar cubicRates k = ∑ j, Real.cos (k j) := by
  norm_num [scalar, rootData, datumPhase, Fin.sum_univ_three, cubicRates, Real.cos_neg]
  ring

/-- **The cubic sine model is the root Hamiltonian's cubic restriction.** -/
theorem cubic_restriction (m0 : ℝ) (k : Fin 3 → ℝ) :
    hamiltonian cubicRates m0 k =
      ConcreteFermion.hamiltonian (fun j => -k j) ((∑ j, Real.cos (k j)) - m0) := by
  unfold hamiltonian ConcreteFermion.hamiltonian
  rw [scalar_cubic]
  congr 1
  unfold kinetic PinAction.spatial DomainWallSpectrum.momentum
  refine Finset.sum_congr rfl fun j _ => ?_
  beta_reduce
  rw [vector_cubic, Real.sin_neg, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

end ParticleSubstrate.WilsonRoots
