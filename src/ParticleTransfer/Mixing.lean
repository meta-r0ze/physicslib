import E8Action.CommonResponse
import ParticleTransfer.CKMDressing
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Normalization checks for the proposed mixing construction and uniform
amplitude dressing. Geometric angle choices remain model inputs. -/
noncomputable section
namespace ParticleTransfer
open Finset

theorem first_row_normalized (c12 s12 c13 s13 : ℝ)
    (h12 : c12^2+s12^2=1) (h13 : c13^2+s13^2=1) :
    (c12*c13)^2+(s12*c13)^2+s13^2=1  := by
  calc
    (c12*c13)^2+(s12*c13)^2+s13^2 = (c12^2+s12^2)*c13^2+s13^2 := by ring
    _ = 1 := by rw [h12, one_mul, h13]


theorem dressing_squared : (Real.sqrt CKMDressing.q2)^2 = 515/516 := by
  unfold CKMDressing.q2
  rw [Real.sq_sqrt (by norm_num)]

theorem common_nsq_eq_sum {ι : Type*} [Fintype ι] (row : ι → ℂ) :
    E8Action.CommonResponse.nsq row=∑ i, Complex.normSq (row i) := by
  simp [E8Action.CommonResponse.nsq,dotProduct,← Complex.normSq_eq_conj_mul_self]

theorem dressed_row_weight {ι : Type*} [Fintype ι] (q : ℝ) (row : ι → ℂ) :
    E8Action.CommonResponse.nsq (fun i => (q : ℂ)*row i) = q^2*E8Action.CommonResponse.nsq row := by
  simp only [common_nsq_eq_sum, Complex.normSq_mul, Complex.normSq_ofReal]
  rw [← mul_sum]
  ring

/-- Uniform dressing is a visible-channel probability loss, not a unitary 3×3 change. -/
theorem dressed_normalization_deficit {ι : Type*} [Fintype ι] (row : ι → ℂ)
    (h : E8Action.CommonResponse.nsq row = 1) :
    E8Action.CommonResponse.nsq (fun i => ((Real.sqrt CKMDressing.q2 : ℝ) : ℂ)*row i) = 515/516 ∧
    E8Action.CommonResponse.nsq (fun i => ((Real.sqrt CKMDressing.q2 : ℝ) : ℂ)*row i) ≠ 1 := by
  rw [dressed_row_weight, h, mul_one, dressing_squared]
  norm_num

theorem missing_outcome_restores_total : (515 : ℝ)/516 + 1/516 = 1 := by norm_num

def quartet (a b c d : ℂ) : ℝ := (a*b*star c*star d).im

theorem quartet_dressing (q : ℝ) (a b c d : ℂ) :
    quartet ((q:ℂ)*a) ((q:ℂ)*b) ((q:ℂ)*c) ((q:ℂ)*d) = q^4*quartet a b c d := by
  simp [quartet, Complex.mul_re, Complex.mul_im]
  ring

/-- A modulus table alone does not specify CP-violating phases. -/
theorem equal_modulus_opposite_imaginary :
    Complex.normSq Complex.I = Complex.normSq (-Complex.I) ∧
      Complex.I.im ≠ (-Complex.I).im := by norm_num

end ParticleTransfer
