import PMAction.AlignedRestPhase
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-! Exact cyclic-shift spectrum and principal phase spacing, for every positive length.
No clock length, occupied mode or maintained reflector is selected. -/
noncomputable section
namespace PMAction.CyclicSpectrum
open Matrix Module.End Fin.NatCast

def cycleMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := (finRotate n).permMatrix ℂ

private theorem rotate_iterate (n : ℕ) [NeZero n] (t : ℕ) (j : Fin n) :
    (finRotate n)^[t] j = j + (t : Fin n) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih,finRotate_apply]
    simp [Nat.cast_add,add_assoc]

private theorem rotate_value (n : ℕ) [NeZero n] (j : Fin n) :
    (finRotate n j).val = (j.val+1)%n := by
  have h : finRotate n j = ((j.val+1 : ℕ) : Fin n) := by
    rw [finRotate_apply]
    simp [Nat.cast_add]
  rw [h,Fin.val_natCast]

/-- Exact spectrum, without a choice of a physical mode. -/
theorem cycle_spectrum (n : ℕ) [NeZero n] (z : ℂ) :
    z ∈ spectrum ℂ (cycleMatrix n) ↔ z^n = 1 := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h.exists_hasEigenvector
    have he := hv.apply_eq_smul
    rw [Matrix.toLin'_apply,cycleMatrix,Matrix.permMatrix_mulVec] at he
    have hi (t : ℕ) (j : Fin n) : v ((finRotate n)^[t] j) = z^t*v j := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        have hj := congrFun he ((finRotate n)^[t] j)
        change v (finRotate n ((finRotate n)^[t] j)) = z*v ((finRotate n)^[t] j) at hj
        rw [hj,ih,pow_succ]
        ring
    obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra h
      push Not at h
      exact hv.2 (funext h)
    have hp := hi n j
    rw [rotate_iterate] at hp
    simp only [Fin.natCast_self,add_zero] at hp
    exact (mul_eq_left₀ hj).mp (by simpa only [mul_comm] using hp.symm)
  · intro hz
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := fun j : Fin n => z^j.val)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,?_⟩
    · rw [Matrix.toLin'_apply,cycleMatrix,Matrix.permMatrix_mulVec]
      funext j
      change z^(finRotate n j).val = z*z^j.val
      rw [rotate_value]
      by_cases h : j.val+1=n
      · rw [h,Nat.mod_self,pow_zero,← pow_succ',h,hz]
      · have hj : j.val+1<n := by omega
        rw [Nat.mod_eq_of_lt hj,pow_succ']
    · intro h
      have hh := congrFun h (0 : Fin n)
      simp at hh

def modeValue (n : ℕ) (k : Fin n) : ℂ :=
  Complex.exp (((2*Real.pi*k.val/(n : ℝ) : ℝ) : ℂ)*Complex.I)

private theorem mode_pow (n : ℕ) [NeZero n] (k : Fin n) :
    modeValue n k = (Complex.exp (2*Real.pi*Complex.I/(n : ℂ)))^k.val := by
  rw [← Complex.exp_nat_mul]
  unfold modeValue
  congr 1
  push_cast
  ring

theorem cycle_phases (n : ℕ) [NeZero n] (z : ℂ) :
    z ∈ spectrum ℂ (cycleMatrix n) ↔ ∃ k : Fin n, z = modeValue n k := by
  rw [cycle_spectrum]
  constructor
  · intro hz
    obtain ⟨k,hk,he⟩ := (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).eq_pow_of_pow_eq_one hz
    exact ⟨⟨k,hk⟩,by rw [mode_pow]; exact he.symm⟩
  · rintro ⟨k,rfl⟩
    rw [mode_pow,pow_right_comm,(Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_eq_one,one_pow]

/-- A nonzero real eigenphase is bounded below by the cycle spacing. -/
theorem cycle_phase_lower (n : ℕ) [NeZero n] (theta : ℝ) (ht : theta ≠ 0)
    (he : Complex.exp ((theta : ℂ)*Complex.I) ∈ spectrum ℂ (cycleMatrix n)) :
    2*Real.pi/(n : ℝ) ≤ |theta| := by
  rw [cycle_spectrum,← Complex.exp_nat_mul] at he
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp he
  have hi := congrArg Complex.im hk
  norm_num [Complex.mul_im,Complex.mul_re] at hi
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hkn : k ≠ 0 := by
    intro hz
    have h0 : (n : ℝ)*theta = 0 := by simpa [hz] using hi
    exact ht ((mul_eq_zero.mp h0).resolve_left hn.ne')
  have habs : (1 : ℝ) ≤ |(k : ℝ)| := by
    have h : (1 : ℤ) ≤ |k| := Int.one_le_abs hkn
    exact_mod_cast h
  have hmul : (n : ℝ) * |theta| = |(k : ℝ)| * (2*Real.pi) := by
    have h := congrArg abs hi
    simpa [abs_mul,abs_of_pos hn,abs_of_pos Real.pi_pos] using h
  apply (div_le_iff₀ hn).2
  nlinarith [Real.pi_pos]

/-- The positive spacing is itself a principal eigenphase, including the two-site case. -/
theorem cycle_gap_attained (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    0 < 2*Real.pi/(n : ℝ) ∧ 2*Real.pi/(n : ℝ) ≤ Real.pi ∧
    Complex.exp ((((2*Real.pi/(n : ℝ)) : ℝ) : ℂ)*Complex.I) ∈ spectrum ℂ (cycleMatrix n) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  refine ⟨by positivity,(div_le_iff₀ hp).2 ?_,?_⟩
  · have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  · rw [cycle_phases]
    refine ⟨⟨1,by omega⟩,?_⟩
    simp [modeValue]



end PMAction.CyclicSpectrum
