import PMKAutomaton.GenerationIndex
import PMAction.OtherWallFlipEvent
import PMAction.ReferenceWallFactorization
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# A fixed Wilson walk, and the remaining orientation and zero-mode inputs

Reversal, unit speed and leading light isotropy at the Wilson point have
one rate solution: `(1/12,1/12,sqrt 2/12)`. Its bare Wilson cancellation is
`W = m0 = 1 + sqrt 2`. The fourth-order Wilson operator need not be isotropic:
its light mass contribution begins at order eight (`GenerationIndex`).

A balanced convention paired with the reference wall has two classes under
simultaneous wall exchange. Their crossings have opposite cyclic directions.
This does **not** select a law for reversing weighted operators. Reversing
an entire matrix word, including factor order, gives its transpose and the
same squared singular spectrum. Reversing each arrow in the same order can
give different spectra, even with the same Economy flip; a symbolic family
below proves this obstruction. A transpose preserves masses, not matrix
phases. No CP observable follows without the second sector and its readout.

`ReferenceDetuning` keeps the reference-wall flip at zero. For the supplied
stationary pricing and flip options, `OtherWallStationary.economy_selects`
gives the resonance; `OtherWallFlipEvent.real_root_unique` and `lazy_root`
specify its real-event branch. We reuse that equation without choosing kappa.
The generic resonant right null vectors occupy all three incidence labels.
Their amplitudes depend on symbolic kappa. In the existing coherent light
block they lie on the other wall; a supplied spin polarization embeds them
with positive chirality, disjoint from ReferenceDetuning's negative-chirality
reference wall. The lazy offset instead retains an adjoint-null mode on the
reference side (`OtherWallFlipEvent.offset_zero_mode`). Neither construction
supplies a joint native carrier/address/charge intertwiner. In particular,
a reference-wall kernel is not yet the specified reference background, and
no electric charge or charged-lepton identification is inferred here.
The zero-product case is separate and has basis kernels at zero edges.
-/

noncomputable section
namespace PMKAutomaton.FixedWalk
open Matrix PMAction PMAction.CyclicSeesaw PMAction.ReferenceWallRotation

/-- Canonical rates under reversal, unit speed and Wilson-point light isotropy. -/
def fixedRates : Fin 3 → ℝ := ![1/12,1/12,Real.sqrt 2/12]

/-- The bare Wilson cancellation point, separate from the interacting flavour flip. -/
def fixedWilsonPoint : ℝ := WilsonRoots.W fixedRates

theorem fixed_constraints : fixedRates 0=fixedRates 1 ∧
    WilsonRoots.velocity fixedRates=1 ∧ GenerationIndex.DiracIsotropic fixedRates := by
  exact ⟨GenerationIndex.unit_dirac_witness.1,GenerationIndex.unit_dirac_witness.2.1,
    GenerationIndex.unit_dirac_witness.2.2.1⟩

theorem fixed_unique (a : Fin 3 → ℝ) (hR : a 0=a 1)
    (hV : WilsonRoots.velocity a=1) (hI : GenerationIndex.DiracIsotropic a) : a=fixedRates := by
  apply GenerationIndex.rate_constraints_unique a hR hV
  exact (GenerationIndex.reversal_ratios a hR).1.mp hI

theorem fixedWilsonPoint_eq : fixedWilsonPoint=1+Real.sqrt 2 := by
  norm_num [fixedWilsonPoint,WilsonRoots.W,fixedRates] <;> ring

theorem fixed_massless_iff (m0 : ℝ) :
    PMAction.DetuningGap.lightGap (WilsonRoots.W fixedRates-m0)=0 ↔ m0=1+Real.sqrt 2 := by
  rw [WilsonRoots.massless_iff]
  change m0=fixedWilsonPoint ↔ _
  rw [fixedWilsonPoint_eq]

theorem fixed_doublers_gapped : GenerationIndex.CornersGapped fixedRates := by
  apply (GenerationIndex.corner_gap_nonnegative fixedRates (by norm_num [fixedRates,GenerationIndex.Axial])
    (by dsimp [fixedRates]; positivity)).mpr
  norm_num [fixedRates,GenerationIndex.Axial]

theorem fixed_light_isotropic :
    ∃ q : ℝ, ∀ k, GenerationIndex.lightAnisotropic4 fixedRates 0 k=
      q*(GenerationIndex.normSq k)^2 := by
  apply (GenerationIndex.wilson_point_light_isotropy fixedRates (by rw [fixed_constraints.2.1]; norm_num)).mpr
  exact fixed_constraints.2.2


/-- A balanced convention and the designated reference wall. -/
abbrev Placement := Bool × Bool

def exchange (p : Placement) : Placement := (!p.1,!p.2)
def orientation (p : Placement) : Bool := Bool.xor p.1 p.2

theorem orientation_classes : ∀ p q : Placement,
    orientation p=orientation q ↔ q=p ∨ q=exchange p := by decide +kernel

theorem fixed_reference_representatives : ∀ p : Placement,
    ∃! q : Placement, q.2=false ∧ orientation q=orientation p := by
  unfold ExistsUnique orientation
  decide +kernel

theorem orientations_inequivalent : orientation (false,false) ≠ orientation (true,false) := by decide +kernel

/-- Reverse arrow support, preserving the attached complex amplitudes. This
is a transpose. The inverse of a weighted matrix also inverts its weights. -/
def directed (reverse : Bool) (k : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  if reverse then (cyc k)ᵀ else cyc k

/-- The reference-wall light operator at delta_R = 0, with symbolic crossings
and carrier rates, as in ReferenceWallFactorization. -/
def forward (y r k : Fin 3 → ℂ) (d : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  cyc r*(cyc y)⁻¹*X d k

def linkReversed (y r k : Fin 3 → ℂ) (d : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (cyc r)ᵀ*((cyc y)ᵀ)⁻¹*(X d k)ᵀ

def drPlus (y r : Fin 3 → ℂ) : Fin 3 → ℂ := ![r 2*(y 2)⁻¹,r 0*(y 0)⁻¹,r 1*(y 1)⁻¹]
def drMinus (y r : Fin 3 → ℂ) : Fin 3 → ℂ := fun j => r j*(y j)⁻¹

theorem forward_factor (y r k : Fin 3 → ℂ) (d : ℂ) (hy : ∀ j, y j≠0) :
    forward y r k d=diagonal (drPlus y r)*X d k := by
  simpa [forward,drPlus,X] using ReferenceWallFactorization.reference_wall_factorization y r k d hy

theorem reverse_factor (y r k : Fin 3 → ℂ) (d : ℂ) (hy : ∀ j, y j≠0) :
    linkReversed y r k d=diagonal (drMinus y r)*(X d k)ᵀ := by
  have hd : (cyc y)⁻¹*cyc r=diagonal (drMinus y r) := by
    rw [CompositeSchur.inv_cyc y hy,CompositeSchur.cycInv_mul_cyc]
    congr 1
    ext j
    simp [drMinus,mul_comm]
  simp only [linkReversed,← Matrix.transpose_nonsing_inv,← Matrix.transpose_mul]
  rw [hd]
  simp

/-- Reversing the whole operator word, including its factor order, really
is transpose. Geometry by itself does not impose this extra ordering law. -/
def wordReversed (y r k : Fin 3 → ℂ) (d : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (X d k)ᵀ*((cyc y)ᵀ)⁻¹*(cyc r)ᵀ

theorem whole_word_transpose (y r k : Fin 3 → ℂ) (d : ℂ) :
    wordReversed y r k d=(forward y r k d)ᵀ := by
  simp only [wordReversed,forward,Matrix.transpose_mul,Matrix.transpose_nonsing_inv]
  noncomm_ring

/-- Characteristic polynomial of squared singular values. -/
def massPolynomial (A : Matrix (Fin 3) (Fin 3) ℂ) := (Aᴴ*A).charpoly

theorem transpose_massPolynomial (A : Matrix (Fin 3) (Fin 3) ℂ) :
    massPolynomial Aᵀ=massPolynomial A := by
  have he : (Aᵀ)ᴴ*Aᵀ=(A*Aᴴ)ᵀ := by simp [Matrix.transpose_mul, Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]
  rw [massPolynomial,he,Matrix.charpoly_transpose,Matrix.charpoly_mul_comm]
  rfl

theorem whole_word_mass_agreement (y r k : Fin 3 → ℂ) (d : ℂ) :
    massPolynomial (wordReversed y r k d)=massPolynomial (forward y r k d) := by
  rw [whole_word_transpose,transpose_massPolynomial]

/-- A unit scalar phase is invisible to this mass spectrum; a single mass
matrix specifies no charged-current CP observable. -/
theorem phase_mass_agreement (A : Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ) (hz : z*star z=1) :
    massPolynomial (z • A)=massPolynomial A := by
  unfold massPolynomial
  simp only [conjTranspose_smul,smul_mul_smul_comm]
  rw [show star z*z=1 by simpa [mul_comm] using hz,one_smul]

/-- Same-order reversal need not be transpose even before asking about masses. -/
theorem diagonal_transpose_condition (y r k : Fin 3 → ℂ) (d : ℂ) (hy : ∀ j, y j≠0)
    (he : linkReversed y r k d=(forward y r k d)ᵀ) :
    ∀ i, d*drMinus y r i=d*drPlus y r i := by
  rw [reverse_factor y r k d hy,forward_factor y r k d hy] at he
  intro i
  have h := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => A i i) he
  fin_cases i <;> simp only [X,cyc,Matrix.mul_apply,Fin.sum_univ_three,diagonal_apply,transpose_apply] at h ⊢ <;> norm_num at h <;> rcases h with h | h <;> simp_all


namespace GramCoefficient
open Polynomial
def s2 (G : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
 G 0 0*G 1 1+G 0 0*G 2 2+G 1 1*G 2 2-G 0 1*G 1 0-G 0 2*G 2 0-G 1 2*G 2 1
theorem poly (G : Matrix (Fin 3) (Fin 3) ℂ) :
 G.charpoly= Polynomial.X^3-C (G 0 0+G 1 1+G 2 2)*Polynomial.X^2+C (s2 G)*Polynomial.X-C G.det := by
 simp [Matrix.charpoly,Matrix.det_fin_three,Matrix.charmatrix, s2, Matrix.scalar,Matrix.diagonal_apply]
 <;> ring
theorem coeff_one (G : Matrix (Fin 3) (Fin 3) ℂ) : G.charpoly.coeff 1=s2 G := by
 rw [poly]
 simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
 norm_num
end GramCoefficient


/-- Unit crossing amplitudes give a symbolic subfamily; no carrier rate is selected. -/
def realForward (r k : Fin 3 → ℝ) (d : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
 diagonal ![(r 2:ℂ),(r 0:ℂ),(r 1:ℂ)]*X (d:ℂ) (fun i=>(k i:ℂ))
def realReverse (r k : Fin 3 → ℝ) (d : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
 diagonal (fun i=>(r i:ℂ))*(X (d:ℂ) (fun i=>(k i:ℂ)))ᵀ

/-- The obstruction is symbolic in all three other-wall rates. It survives
Economy resonance and cannot be removed by a permutation of generation labels. -/
theorem mass_coefficient_difference (u v a b c d : ℝ) :
 (massPolynomial (realReverse ![u,v,v] ![a,b,c] d)).coeff 1-
 (massPolynomial (realForward ![u,v,v] ![a,b,c] d)).coeff 1=
 ((d^2*v^2*(v^2-u^2)*(c^2-b^2):ℝ):ℂ) := by
 rw [massPolynomial,massPolynomial,GramCoefficient.coeff_one,GramCoefficient.coeff_one]
 simp [realForward,realReverse,GramCoefficient.s2,X,cyc,Matrix.mul_apply,
  Fin.sum_univ_three,conjTranspose_apply,diagonal_apply]
 <;> push_cast <;> ring

theorem same_order_masses_can_differ (u v a b c d : ℝ)
 (hu : 0<u) (huv : u<v) (ha : 0<a) (hb : 0<b) (hbc : b<c)
 (hd : d^3=-(a*b*c)) :
 massPolynomial (realReverse ![u,v,v] ![a,b,c] d)≠
 massPolynomial (realForward ![u,v,v] ![a,b,c] d) := by
 intro he
 have hd0 : d≠0 := by intro hz; rw [hz] at hd; nlinarith [mul_pos (mul_pos ha hb) (lt_trans hb hbc)]
 have hv : 0<v := lt_trans hu huv
 have hp : 0<d^2*v^2*(v^2-u^2)*(c^2-b^2) := by
  have hd2 : 0<d^2 := sq_pos_of_ne_zero hd0
  have hv2 : 0<v^2 := sq_pos_of_pos hv
  have hvu : 0<v^2-u^2 := by nlinarith
  have hcb : 0<c^2-b^2 := by nlinarith
  positivity
 have h := mass_coefficient_difference u v a b c d
 rw [he,sub_self] at h
 have hz : d^2*v^2*(v^2-u^2)*(c^2-b^2)=0 := by exact_mod_cast h.symm
 linarith

def reverseKappa (k : Fin 3 → ℂ) : Fin 3 → ℂ := ![k 2,k 1,k 0]
def reverseNull (d : ℂ) (k : Fin 3 → ℂ) : Fin 3 → ℂ :=
 OtherWallStationary.nullVec d (reverseKappa k) ∘ Equiv.swap 1 2

theorem reverse_resonance (d : ℂ) (k : Fin 3 → ℂ) (hd : d^3=-(k 0*k 1*k 2)) :
 d^3=-(reverseKappa k 0*reverseKappa k 1*reverseKappa k 2) := by
 simpa [reverseKappa,mul_comm,mul_left_comm,mul_assoc] using hd

theorem reverse_null (d : ℂ) (k : Fin 3 → ℂ) (hd0 : d≠0)
 (hd : d^3=-(k 0*k 1*k 2)) : (X d k)ᵀ *ᵥ reverseNull d k=0 := by
 have h := OtherWallStationary.null_vector d (fun _=>1) (reverseKappa k) hd0 (reverse_resonance d k hd)
 have hh : X d (reverseKappa k)*ᵥ OtherWallStationary.nullVec d (reverseKappa k)=0 := by
  change (diagonal (fun _ => (1:ℂ)) * X d (reverseKappa k)) *ᵥ OtherWallStationary.nullVec d (reverseKappa k) = 0 at h
  simpa using h
 have he (i : Fin 3) := congrFun hh (Equiv.swap (1:Fin 3) 2 i)
 ext i
 fin_cases i
 · simpa [X,cyc,reverseNull,reverseKappa,OtherWallStationary.nullVec,Matrix.mulVec,add_comm,
   dotProduct,Fin.sum_univ_three,Equiv.swap_apply_def] using he 0
 · simpa [X,cyc,reverseNull,reverseKappa,OtherWallStationary.nullVec,Matrix.mulVec,add_comm,
   dotProduct,Fin.sum_univ_three,Equiv.swap_apply_def] using he 1
 · simpa [X,cyc,reverseNull,reverseKappa,OtherWallStationary.nullVec,Matrix.mulVec,add_comm,
   dotProduct,Fin.sum_univ_three,Equiv.swap_apply_def] using he 2

theorem reverse_all_labels (d : ℂ) (k : Fin 3 → ℂ) (hd0 : d≠0) (hk : ∀i,k i≠0) :
 ∀i,reverseNull d k i≠0 := by
 intro i
 apply OtherWallStationary.null_all_labels d (reverseKappa k) hd0
 · simpa [reverseKappa] using hk 2
 · simpa [reverseKappa] using hk 1

theorem coherent_zero (M : Matrix (Fin 3) (Fin 3) ℂ) (v : Fin 3 → ℂ) (hv : M*ᵥv=0) :
 OtherWallStationary.lightBlock M *ᵥ (Sum.elim v 0 : Fin 3 ⊕ Fin 3 → ℂ)=0 := by
 rw [OtherWallStationary.lightBlock,Matrix.fromBlocks_mulVec]
 simp [hv]

/-- This light mode is on the other wall, not on the reference wall. -/
theorem other_ne_reference (v r : Fin 3 → ℂ) (hv : v≠0) :
 (Sum.elim v 0 : Fin 3 ⊕ Fin 3 → ℂ)≠Sum.elim (fun _ : Fin 3 => (0:ℂ)) r := by
 intro h
 apply hv
 funext i
 exact congrFun h (.inl i)



/-- Forward and reversed right nulls of the factored light operators. -/
theorem orientation_nulls (y r k : Fin 3 → ℂ) (d : ℂ)
 (hy : ∀i,y i≠0) (hd0 : d≠0) (hd : d^3=-(k 0*k 1*k 2)) :
 forward y r k d*ᵥ OtherWallStationary.nullVec d k=0 ∧
 linkReversed y r k d*ᵥ reverseNull d k=0 := by
 constructor
 · rw [forward_factor y r k d hy]
   exact OtherWallStationary.null_vector d (drPlus y r) k hd0 hd
 · rw [reverse_factor y r k d hy,← Matrix.mulVec_mulVec,reverse_null d k hd0 hd,Matrix.mulVec_zero]

/-- Economy resonance has the same cycle product in the opposite direction.
For a real lazy beta event, use OtherWallFlipEvent's real-root premises. -/
theorem same_real_flip (k : Fin 3 → ℂ) (d e : ℝ)
 (hd : (d:ℂ)^3=-(k 0*k 1*k 2))
 (he : (e:ℂ)^3=-(reverseKappa k 0*reverseKappa k 1*reverseKappa k 2)) : d=e := by
 have hh : (e:ℂ)^3=-(k 0*k 1*k 2) := by
  simpa [reverseKappa,mul_comm,mul_left_comm,mul_assoc] using he
 have hp : (d:ℂ)^3=(e:ℂ)^3 := hd.trans hh.symm
 have hp' : d^3=e^3 := by exact_mod_cast hp
 exact OtherWallFlipEvent.real_root_unique d e hp'

/-- A vanishing cycle product is a separate, degenerate case. -/
theorem zero_product_flip (k : Fin 3 → ℂ) (d : ℂ)
 (hk : k 0*k 1*k 2=0) (hd : d^3=-(k 0*k 1*k 2)) : d=0 := by
 rw [hk,neg_zero] at hd
 exact (pow_eq_zero_iff (by norm_num : (3:ℕ)≠0)).mp hd

/-- Zero edges give basis kernels at different adjacent labels in the two
orientations. Other zero diagonal rates can add further kernel vectors. -/
theorem zero_edge_nulls (k d : Fin 3 → ℂ) (j : Fin 3) (hk : k j=0) :
 (diagonal d*X 0 k)*ᵥPi.single j 1=0 ∧
 (diagonal d*(X 0 k)ᵀ)*ᵥPi.single (j+1) 1=0 := by
 fin_cases j <;> constructor <;> ext i <;> fin_cases i <;>
  simp_all [X,cyc,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Pi.single_apply]


/-- A spin polarization remains supplied. The flavour matrix alone does not
select it or identify its address support with a native carrier. -/
def polarize (v : Fin 3 → ℂ) (p : Fin 2 → ℂ) (g : Fin 3) : ConcreteFermion.Sites → ℂ :=
 ConcreteFermion.zeroState ![p 0*v g,p 1*v g,0,0]

theorem polarized_chirality (v : Fin 3 → ℂ) (p : Fin 2 → ℂ) (g : Fin 3) :
 ConcreteFermion.gamma*ᵥ(fun i=>polarize v p g (.inl i))=
   (fun i=>polarize v p g (.inl i)) :=
 (ConcreteFermion.wall_chirality _).1

theorem polarized_reference_wall_zero (v : Fin 3 → ℂ) (p : Fin 2 → ℂ) :
 ∀g i,polarize v p g (.inr i)=0 := by
 intro g i
 fin_cases i <;> simp [polarize,ConcreteFermion.zeroState]

/-- Even after a supplied polarization, the other-wall right null mode is
not ReferenceDetuning's background. This does not assign it electric charge. -/
theorem polarized_not_background (v : Fin 3 → ℂ) (p : Fin 2 → ℂ)
 (r : Fin 3 → Fin 2 → ℂ) (g : Fin 3) (hv : v g≠0) (hp : p≠0) :
 polarize v p≠(fun j=>PMAction.ChiralityConvention.physicalBackground (r j)) := by
 intro he
 have h0 := congrFun (congrFun he g) (.inl 0)
 have h1 := congrFun (congrFun he g) (.inl 1)
 rw [ReferenceDetuning.physical_form] at h0 h1
 simp [polarize,ConcreteFermion.zeroState] at h0 h1
 apply hp
 ext i
 fin_cases i
 · exact h0.resolve_right hv
 · exact h1.resolve_right hv

/-- Both balanced conventions give all three carrier-incidence components
for a generic Economy null mode; no single carrier class is selected. -/
theorem carrier_support (v : Fin 3 → ℂ) (hv : ∀i,v i≠0) (rev wall : Bool) :
 ∀c,v (GenerationIndex.incidence rev wall c)≠0 := by
 intro c
 exact hv _


/-- Relabelling cannot repair unequal squared singular spectra. -/
theorem reindex_massPolynomial (A : Matrix (Fin 3) (Fin 3) ℂ) (e : Fin 3 ≃ Fin 3) :
 massPolynomial (Matrix.reindex e e A)=massPolynomial A := by
 unfold massPolynomial
 rw [Matrix.conjTranspose_reindex]
 have hm : Matrix.reindex e e (Aᴴ*A)=Matrix.reindex e e Aᴴ*Matrix.reindex e e A :=
  (Matrix.reindexAlgEquiv ℂ ℂ e).map_mul _ _
 rw [← hm,Matrix.charpoly_reindex]

/-- The symbolic test operators are the actual factorizations with unit
crossings; all carrier rates and other-wall rates remain variables. -/
theorem real_test_maps (r k : Fin 3 → ℝ) (d : ℝ) :
 realForward r k d=forward (fun _=>1) (fun i=>(r i:ℂ)) (fun i=>(k i:ℂ)) d ∧
 realReverse r k d=linkReversed (fun _=>1) (fun i=>(r i:ℂ)) (fun i=>(k i:ℂ)) d := by
 constructor
 · rw [forward_factor _ _ _ _ (by intro i; norm_num)]
   simp [realForward,drPlus]
 · rw [reverse_factor _ _ _ _ (by intro i; norm_num)]
   change diagonal (fun i=>(r i:ℂ))*(X (d:ℂ) (fun i=>(k i:ℂ)))ᵀ=
     diagonal (fun i=>(r i:ℂ)*(1:ℂ)⁻¹)*(X (d:ℂ) (fun i=>(k i:ℂ)))ᵀ
   simp

theorem reverseNull_formula (d : ℂ) (k : Fin 3 → ℂ) :
 reverseNull d k=![1,k 1*k 2/d^2,-k 2/d] := by
 ext i
 fin_cases i <;> simp [reverseNull,reverseKappa,OtherWallStationary.nullVec,mul_comm,Equiv.swap_apply_def]


/-- Changing coordinates independently on the two light walls preserves
masses. This is a relabelling law, not a choice of carrier amplitudes. -/
theorem wall_relabel_massPolynomial (A : Matrix (Fin 3) (Fin 3) ℂ)
 (l r : Fin 3 ≃ Fin 3) : massPolynomial (Matrix.reindex l r A)=massPolynomial A := by
 unfold massPolynomial
 rw [Matrix.conjTranspose_reindex]
 have hm : Matrix.reindex r l Aᴴ*Matrix.reindex l r A=Matrix.reindex r r (Aᴴ*A) :=
  Matrix.reindexLinearEquiv_mul ℂ ℂ r l r Aᴴ A
 rw [hm,Matrix.charpoly_reindex]

/-- There is a real Economy flip for every member of this open symbolic
counterfamily. None of the carrier rates is assigned a physical value. -/
theorem same_order_counterfamily (u v a b c : ℝ)
 (hu : 0<u) (huv : u<v) (ha : 0<a) (hb : 0<b) (hbc : b<c) :
 ∃ d : ℝ, d^3=-(a*b*c) ∧
 massPolynomial (realReverse ![u,v,v] ![a,b,c] d)≠
 massPolynomial (realForward ![u,v,v] ![a,b,c] d) := by
 have hp : 0<a*b*c := mul_pos (mul_pos ha hb) (lt_trans hb hbc)
 let d := -(a*b*c)^((1:ℝ)/3)
 have hd : d^3=-(a*b*c) := by
  dsimp [d]
  rw [neg_pow,← Real.rpow_natCast ((a*b*c)^((1:ℝ)/3)),← Real.rpow_mul hp.le]
  norm_num
 exact ⟨d,hd,same_order_masses_can_differ u v a b c d hu huv ha hb hbc hd⟩

end PMKAutomaton.FixedWalk
