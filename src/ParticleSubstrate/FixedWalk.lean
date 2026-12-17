import ParticleSubstrate.GenerationIndex
import E8Action.OtherWallFlipEvent
import E8Action.CompositeSchur
import E8Action.ReferenceDetuning
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# A fixed Wilson walk, and the remaining zero-mode inputs

Reversal, unit speed and leading light isotropy at the Wilson point have
one rate solution: `(1/12,1/12,sqrt 2/12)`. Its bare Wilson cancellation is
`W = m0 = 1 + sqrt 2`. The fourth-order Wilson operator need not be isotropic:
its light mass contribution begins at order eight (`GenerationIndex`).

(The orientation and mass-polynomial analysis of the retired light-operator mass route was
removed 2026-12-17; git history.)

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
namespace ParticleSubstrate.FixedWalk
open Matrix E8Action E8Action.CyclicSeesaw E8Action.ReferenceWallRotation

/-- Canonical rates under reversal, unit speed and Wilson-point light isotropy. -/
def fixedRates : Fin 3 → ℝ := ![1/12,1/12,Real.sqrt 2/12]

/-- The bare Wilson cancellation point, separate from the interacting flavor flip. -/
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
  norm_num [fixedWilsonPoint,WilsonRoots.W,fixedRates]; ring

theorem fixed_massless_iff (m0 : ℝ) :
    E8Action.DetuningGap.lightGap (WilsonRoots.W fixedRates-m0)=0 ↔ m0=1+Real.sqrt 2 := by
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


/-- A spin polarization remains supplied. The flavor matrix alone does not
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
 polarize v p≠(fun j=>E8Action.ChiralityConvention.physicalBackground (r j)) := by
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


theorem reverseNull_formula (d : ℂ) (k : Fin 3 → ℂ) :
 reverseNull d k=![1,k 1*k 2/d^2,-k 2/d] := by
 ext i
 fin_cases i <;> simp [reverseNull,reverseKappa,OtherWallStationary.nullVec,mul_comm,Equiv.swap_apply_def]


end ParticleSubstrate.FixedWalk
