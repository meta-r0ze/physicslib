import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# A zero diagonal texture: exact mass/rotation relation and bounded expansion

In a supplied zero-mode basis, let H = [[0,epsilon],[epsilon,M]], M>0.
Write q=epsilon/M>=0 after a real sign change of basis. Its eigenvalues are
-mLight and mHeavy, with nonnegative physical masses mLight=M*a and
mHeavy=M*(1+a), where a^2+a=q^2. The rotation is atan(q/(1+a)).
The exact identity tan(theta)^2=mLight/mHeavy is stronger than a fourth-order
remainder. Relative to the UNPERTURBED heavy mass M the error is bounded:
0 <= epsilon^2/M-mLight <= epsilon^4/M^3, and
0 <= epsilon/M-theta <= 2*(epsilon/M)^3.

A three-state version has an explicitly decoupled spectator. A determinant
zero alone, including Economy's existing zero mode, does not supply this
texture, its physical left-current basis or its perturbation. In an arbitrary
basis the proposed quadratic law is false: [[1,1],[1,1]] has a zero eigenvalue,
but adding epsilon to both off-diagonals gives the exact eigenvalue -epsilon.
The third-state and physical-current identifications must be supplied.
-/
noncomputable section
namespace PMAction.TextureZero
open Matrix

def a (q : ℝ) := (Real.sqrt (1+4*q^2)-1)/2

def light (M q : ℝ) := M*a q
def heavy (M q : ℝ) := M*(1+a q)
def slope (q : ℝ) := q/(1+a q)
def angle (q : ℝ) := Real.arctan (slope q)
def H (M q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0,M*q;M*q,M]

theorem root_data (q : ℝ) : 0≤a q ∧ (a q)^2+a q=q^2 := by
 have hs := Real.sq_sqrt (show 0≤1+4*q^2 by positivity)
 have hn := Real.sqrt_nonneg (1+4*q^2)
 have hh : 1≤Real.sqrt (1+4*q^2) := by nlinarith [sq_nonneg q]
 dsimp [a]
 constructor <;> nlinarith

theorem a_le_sq (q : ℝ) : a q≤q^2 := by
 obtain ⟨_,h⟩ := root_data q
 nlinarith [sq_nonneg (a q)]

theorem mass_error (M q : ℝ) (hM : 0<M) :
 0≤M*q^2-light M q ∧ M*q^2-light M q≤M*q^4 := by
 obtain ⟨ha,he⟩ := root_data q
 have hb := a_le_sq q
 have hs : (a q)^2≤q^4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (by positivity : 0≤q^2+a q)]
 dsimp [light]
 constructor <;> nlinarith

/-- The unnormalized eigenvectors are perpendicular and have a common norm. -/
theorem eigenvectors (M q : ℝ) :
 H M q *ᵥ ![1,-slope q]=(-light M q) • ![1,-slope q] ∧
 H M q *ᵥ ![slope q,1]=heavy M q • ![slope q,1] := by
 have ha := (root_data q).1
 have he := (root_data q).2
 have hd : 1+a q≠0 := by positivity
 have hMe := congrArg (fun x : ℝ => M*x) he
 constructor <;> ext i <;> fin_cases i <;>
  simp [H,Matrix.mulVec,dotProduct,Fin.sum_univ_two,slope,light,heavy] <;>
  field_simp <;> nlinarith [he,hMe]

theorem hermitian (M q : ℝ) : (H M q).IsHermitian := by
 ext i j
 fin_cases i <;> fin_cases j <;> simp [H,Matrix.conjTranspose_apply]

theorem tangent_mass_ratio (M q : ℝ) (hM : 0<M) :
 (Real.tan (angle q))^2=light M q/heavy M q := by
 have ha := (root_data q).1
 have he := (root_data q).2
 have hd : 1+a q≠0 := by positivity
 simp only [angle,Real.tan_arctan,light,heavy,slope]
 field_simp
 nlinarith [he]

/-- A cubic arctangent bound from its derivative; no asymptotic oracle. -/
theorem arctan_error (x : ℝ) (hx : 0≤x) :
 0≤x-Real.arctan x ∧ x-Real.arctan x≤x^3 := by
 have h := norm_image_sub_le_of_norm_deriv_le_segment'
   (f := fun y : ℝ => y-Real.arctan y)
   (f' := fun y => 1-1/(1+y^2)) (a := 0) (b := x) (C := x^2)
   (fun y _ => ((hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)).hasDerivWithinAt)
   (by
    intro y hy
    have hd : 0<1+y^2 := by positivity
    have he : 1-1/(1+y^2)=y^2/(1+y^2) := by field_simp; ring
    rw [he,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ hd).mpr
    have hb : y^2≤x^2 := by nlinarith [hy.1,hy.2]
    nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg y)]) x ⟨hx,le_rfl⟩
 have hp := sub_nonneg.mpr (Real.arctan_le_self hx)
 simp only [Real.arctan_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg hp] at h
 exact ⟨hp,by nlinarith [h]⟩

theorem angle_error (q : ℝ) (hq : 0≤q) :
 0≤q-angle q ∧ q-angle q≤2*q^3 := by
 obtain ⟨ha,he⟩ := root_data q
 have hd : 0<1+a q := by positivity
 have hx : 0≤slope q := by unfold slope; positivity
 have hxq : slope q≤q := by
  apply (div_le_iff₀ hd).mpr
  nlinarith
 have hdiff : q-slope q≤q^3 := by
  unfold slope
  suffices q-q^3≤q/(1+a q) by linarith
  apply (le_div_iff₀ hd).mpr
  have hb := a_le_sq q
  nlinarith [mul_nonneg hq (sub_nonneg.mpr hb),mul_nonneg (pow_nonneg hq 3) ha]
 obtain ⟨h0,h1⟩ := arctan_error (slope q) hx
 have hc : (slope q)^3≤q^3 := pow_le_pow_left₀ hx hxq 3
 change 0≤q-Real.arctan (slope q) ∧ q-Real.arctan (slope q)≤2*q^3
 constructor <;> linarith

/-- Dimensional version: epsilon is nonnegative after a sign rephasing;
M is the unperturbed positive heavy mass. -/
theorem epsilon_error (M eps : ℝ) (hM : 0<M) (he : 0≤eps) :
 0≤eps^2/M-light M (eps/M) ∧
 eps^2/M-light M (eps/M)≤eps^4/M^3 ∧
 0≤eps/M-angle (eps/M) ∧
 eps/M-angle (eps/M)≤2*eps^3/M^3 := by
 have hm := mass_error M (eps/M) hM
 have ht := angle_error (eps/M) (div_nonneg he hM.le)
 have h2 : M*(eps/M)^2=eps^2/M := by field_simp
 have h4 : M*(eps/M)^4=eps^4/M^3 := by field_simp
 rw [h2,h4] at hm
 exact ⟨hm.1,hm.2,ht.1,by simpa only [div_pow,mul_div_assoc] using ht.2⟩

/-- With the unperturbed heavy scale M the GST error is fourth order;
with the actual heavy eigenvalue the relation is exact. -/
theorem gst_unperturbed_error (q : ℝ) :
 0≤a q-(Real.tan (angle q))^2 ∧ a q-(Real.tan (angle q))^2≤q^4 := by
 have ha := (root_data q).1
 have hd : 0<1+a q := by positivity
 rw [tangent_mass_ratio 1 q (by norm_num)]
 simp only [light,heavy,one_mul]
 have he : a q-a q/(1+a q)=(a q)^2/(1+a q) := by field_simp;ring
 rw [he]
 constructor
 · positivity
 · calc
    (a q)^2/(1+a q)≤(a q)^2 := div_le_self (sq_nonneg _) (by linarith)
    _≤q^4 := by
      have h := pow_le_pow_left₀ ha (a_le_sq q) 2
      nlinarith [h]

/-- The supplied spectator is no lighter than the mixed heavy state. This
ordering is needed to call the mixed light state the first generation. -/
theorem ordered_three_masses (M q N : ℝ) (hM : 0<M)
 (hN : heavy M q≤N) : 0≤light M q ∧ light M q≤heavy M q ∧ heavy M q≤N := by
 have ha := (root_data q).1
 dsimp [light,heavy] at *
 exact ⟨mul_nonneg hM.le ha,by nlinarith,hN⟩

/-- The third state is an explicitly decoupled spectator, not inferred
from the determinant-zero condition. A supplied orthonormal texture frame
is needed to identify this block with the physical light operator. -/
def H3 (M q N : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
 !![0,M*q,0;M*q,M,0;0,0,N]

theorem three_state_zero (M N : ℝ) : (H3 M 0 N).det=0 ∧
 H3 M 0 N *ᵥ ![1,0,0]=0 := by
 constructor
 · simp [H3,Matrix.det_fin_three]
 · ext i;fin_cases i <;> simp [H3,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

theorem three_state_eigenvectors (M q N : ℝ) :
 H3 M q N *ᵥ ![1,-slope q,0]=(-light M q) • ![1,-slope q,0] ∧
 H3 M q N *ᵥ ![slope q,1,0]=heavy M q • ![slope q,1,0] ∧
 H3 M q N *ᵥ ![0,0,1]=N • ![0,0,1] := by
 obtain ⟨hl,hh⟩ := eigenvectors M q
 constructor
 · ext i;fin_cases i
   · simpa [H3,H,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Fin.sum_univ_two] using congrFun hl 0
   · simpa [H3,H,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Fin.sum_univ_two] using congrFun hl 1
   · simp [H3,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
 · constructor
   · ext i;fin_cases i
     · simpa [H3,H,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Fin.sum_univ_two] using congrFun hh 0
     · simpa [H3,H,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Fin.sum_univ_two] using congrFun hh 1
     · simp [H3,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
   · ext i;fin_cases i <;> simp [H3,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

/-- An admitted change of basis transports these exact spectral statements.
The equality Hphys*U=U*H3 is the texture-frame input. Invertibility and the
physical current/readout identification are separate admission data. -/
theorem transport_frame (Hphys U : Matrix (Fin 3) (Fin 3) ℝ)
 (M q N lambda : ℝ) (v : Fin 3 → ℝ)
 (hframe : Hphys*U=U*H3 M q N)
 (hv : H3 M q N*ᵥv=lambda • v) :
 Hphys*ᵥ(U*ᵥv)=lambda • (U*ᵥv) := by
 rw [Matrix.mulVec_mulVec,hframe,←Matrix.mulVec_mulVec,hv,Matrix.mulVec_smul]

/-- Exact GST relation with the perturbed heavy mass. -/
theorem inverse_ratio (M q theta : ℝ) (hM : 0<M) (hq : 0<q)
 (hangle : theta=angle q) : heavy M q/light M q=1/(Real.tan theta)^2 := by
 have ha : 0<a q := by
  obtain ⟨ha,he⟩ := root_data q
  by_contra hn
  have hz : a q=0 := le_antisymm (le_of_not_gt hn) ha
  rw [hz] at he
  nlinarith
 have hl : light M q≠0 := by unfold light; positivity
 rw [hangle,tangent_mass_ratio M q hM]
 simp

/-- Determinant zero in an arbitrary basis does not imply quadratic onset. -/
theorem arbitrary_basis_linear (eps : ℝ) :
 (!![1,1;1,1] : Matrix (Fin 2) (Fin 2) ℝ).det=0 ∧
 (!![1,1+eps;1+eps,1] : Matrix (Fin 2) (Fin 2) ℝ)*ᵥ ![1,-1]=
 (-eps) • ![1,-1] := by
 constructor
 · norm_num [Matrix.det_fin_two]
 · ext i; fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]

end PMAction.TextureZero
