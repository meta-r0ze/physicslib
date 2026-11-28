import PMAction.CoherentComparisonRepair
import PMAction.LocalUnitary
import PMSubstrate.Impedance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Two-stream dispersion algebra, restored upstream

The determinant, trace and characteristic identities come from the retired
EP Dispersion module (7757004 parent). They apply to the existing coherent
comparator and its two-stream shift. They do not identify that block with
the full eight-component SplitUpdate, or with a walk on the 24 aligned roots.

The centered rest phase is arccos(cos theta). The principal branch has
maximum pi; the old x in [0,pi], theta=x/2 convention has maximum pi/2.
These are eigenphase bounds, not a maximum Hamiltonian energy. Centering
removes the scalar phase; a vacuum-relative energy needs the stated model.
Born flip probability is sin(theta)^2. Its ratio to theta tends to zero,
not one. The classical lazy-transfer bridge is in RestPhaseBridge.
-/
noncomputable section
namespace PMAction.TwoStreamDispersion
open Matrix PMAction

abbrev Directions := Unit ⊕ Unit

def converter (x : ℝ) : Matrix Directions Directions ℂ :=
  CoherentComparisonRepair.compare (InterferenceReadout.phase x)

def encounter (x : ℝ) : Matrix Directions Directions ℂ := converter x

def shiftDiag (k : ℝ) : Matrix Directions Directions ℂ :=
  diagonal fun d => match d with
    | Sum.inl _ => Complex.exp ((k : ℂ)*Complex.I)
    | Sum.inr _ => Complex.exp ((-(k : ℂ))*Complex.I)

def M (x k : ℝ) : Matrix Directions Directions ℂ := encounter x * shiftDiag k

/-- Diagonal entry `(inl, inl)`: `e^{ix/2} cos(x/2)`. -/
theorem encounter_inl_inl (x : ℝ) :
    encounter x (.inl ()) (.inl ()) =
      Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I) * ((Real.cos (x / 2) : ℝ) : ℂ) := by
  unfold encounter converter CoherentComparisonRepair.compare CoherentComparisonRepair.plus
    PMAction.InterferenceReadout.phase
  rw [Matrix.fromBlocks_apply₁₁]
  change (1/2 : ℂ) * (1 + Complex.exp ((x:ℂ)*Complex.I)) =
    Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I) * ((Real.cos (x / 2) : ℝ) : ℂ)
  rw [Complex.ofReal_cos]
  have hc : Complex.cos ((x/2:ℝ):ℂ) =
      (Complex.exp (((x/2:ℝ):ℂ)*Complex.I) + Complex.exp (-((x/2:ℝ):ℂ)*Complex.I))/2 := by
    have h := Complex.two_cos ((x/2:ℝ):ℂ)
    rw [← h]; ring
  rw [hc]
  have hx : Complex.exp ((x:ℂ)*Complex.I) =
      Complex.exp (((x/2:ℝ):ℂ)*Complex.I) * Complex.exp (((x/2:ℝ):ℂ)*Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hx]
  have hab : Complex.exp (((x/2:ℝ):ℂ)*Complex.I) * Complex.exp (-((x/2:ℝ):ℂ)*Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have h : ((x/2:ℝ):ℂ)*Complex.I + (-((x/2:ℝ):ℂ))*Complex.I = 0 := by ring
    rw [h, Complex.exp_zero]
  linear_combination (-1/2 : ℂ) * hab

/-- Off-diagonal entry `(inl, inr)`: `-i e^{ix/2} sin(x/2)`. -/
theorem encounter_inl_inr (x : ℝ) :
    encounter x (.inl ()) (.inr ()) =
      -Complex.I * Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I) * ((Real.sin (x / 2) : ℝ) : ℂ) := by
  unfold encounter converter CoherentComparisonRepair.compare CoherentComparisonRepair.minus
    PMAction.InterferenceReadout.phase
  rw [Matrix.fromBlocks_apply₁₂]
  change (1/2 : ℂ) * (1 - Complex.exp ((x:ℂ)*Complex.I)) =
    -Complex.I * Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I) * ((Real.sin (x / 2) : ℝ) : ℂ)
  rw [Complex.ofReal_sin]
  have hs : Complex.sin ((x/2:ℝ):ℂ) =
      (Complex.exp (-((x/2:ℝ):ℂ)*Complex.I) - Complex.exp (((x/2:ℝ):ℂ)*Complex.I)) * Complex.I / 2 := by
    have h := Complex.two_sin ((x/2:ℝ):ℂ)
    rw [← h]; ring
  rw [hs]
  have hx : Complex.exp ((x:ℂ)*Complex.I) =
      Complex.exp (((x/2:ℝ):ℂ)*Complex.I) * Complex.exp (((x/2:ℝ):ℂ)*Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hx]
  have hab : Complex.exp (((x/2:ℝ):ℂ)*Complex.I) * Complex.exp (-((x/2:ℝ):ℂ)*Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have h : ((x/2:ℝ):ℂ)*Complex.I + (-((x/2:ℝ):ℂ))*Complex.I = 0 := by ring
    rw [h, Complex.exp_zero]
  linear_combination ((1/2) * (1 - Complex.exp (((x/2:ℝ):ℂ)*Complex.I)^2)) * Complex.I_sq + (Complex.I^2/2) * hab

/-- Lower-left entry `(inr, inl)` equals the upper-right entry. -/
theorem encounter_inr_inl (x : ℝ) :
    encounter x (.inr ()) (.inl ()) = encounter x (.inl ()) (.inr ()) := rfl

/-- Lower-right entry `(inr, inr)` equals the upper-left entry. -/
theorem encounter_inr_inr (x : ℝ) :
    encounter x (.inr ()) (.inr ()) = encounter x (.inl ()) (.inl ()) := rfl

def e2 : Unit ⊕ Unit ≃ Fin 2 where
  toFun d := match d with | Sum.inl _ => 0 | Sum.inr _ => 1
  invFun i := if i = 0 then Sum.inl () else Sum.inr ()
  left_inv := by rintro (u | u) <;> simp
  right_inv := by intro i; fin_cases i <;> simp

@[simp] theorem e2_symm_zero : e2.symm 0 = Sum.inl () := rfl
@[simp] theorem e2_symm_one : e2.symm 1 = Sum.inr () := rfl

/-- Determinant of the certified encounter: `e^{ix}`. -/
theorem encounter_det (x : ℝ) : (encounter x).det = Complex.exp ((x:ℂ)*Complex.I) := by
  have h := Matrix.det_reindex_self e2 (encounter x)
  rw [← h]
  rw [Matrix.det_fin_two]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e2_symm_zero, e2_symm_one]
  rw [encounter_inr_inl, encounter_inr_inr, encounter_inl_inl, encounter_inl_inr]
  have hx : Complex.exp ((x:ℂ)*Complex.I) = Complex.exp (((x/2:ℝ):ℂ)*Complex.I) * Complex.exp (((x/2:ℝ):ℂ)*Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hx]
  have hcc : ((Real.cos (x/2):ℝ):ℂ)^2 + ((Real.sin (x/2):ℝ):ℂ)^2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, ← Complex.ofReal_one]
    congr 1
    exact Real.cos_sq_add_sin_sq (x/2)
  have hIsq : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination ((Complex.exp (((x/2:ℝ):ℂ)*Complex.I))^2) * hcc + (-((Complex.exp (((x/2:ℝ):ℂ)*Complex.I))^2 * ((Real.sin (x/2):ℝ):ℂ)^2)) * hIsq

/-- Determinant of the shift: `1`. -/
theorem shiftDiag_det (k : ℝ) : (shiftDiag k).det = 1 := by
  rw [shiftDiag, Matrix.det_diagonal]
  rw [Fintype.prod_sum_type]
  simp only [Fintype.prod_unique]
  have hk : Complex.exp ((k:ℂ)*Complex.I) * Complex.exp (-(k:ℂ)*Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have h : (k:ℂ)*Complex.I + (-(k:ℂ))*Complex.I = 0 := by ring
    rw [h, Complex.exp_zero]
  rw [hk]

/-- Determinant of the momentum block: `e^{ix}`. -/
theorem M_det (x k : ℝ) : (M x k).det = Complex.exp ((x:ℂ)*Complex.I) := by
  unfold M
  rw [Matrix.det_mul, shiftDiag_det, encounter_det, mul_one]

/-- Trace of the momentum block: `2 e^{ix/2} cos(x/2) cos k`. -/
theorem M_trace (x k : ℝ) :
    (M x k).trace = 2 * Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * ((Real.cos (x/2):ℝ):ℂ) * Complex.cos (k:ℂ) := by
  unfold M shiftDiag
  rw [Matrix.trace]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.diag]
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type]
  simp only [Fintype.sum_unique]
  simp
  rw [encounter_inr_inr, encounter_inl_inl]
  simp only [Complex.ofReal_cos]
  have hx2 : ((x/2:ℝ):ℂ) = (x:ℂ)/2 := by push_cast; ring
  rw [hx2]
  have hk : -(↑k * Complex.I) = (-↑k) * Complex.I := by ring
  rw [hk]
  have hc : Complex.exp ((k:ℂ)*Complex.I) + Complex.exp (-(k:ℂ)*Complex.I) = 2 * Complex.cos ((k:ℂ)) := by
    rw [← Complex.two_cos]
  linear_combination (Complex.exp ((x:ℂ)/2 * Complex.I) * Complex.cos ((x:ℂ)/2)) * hc

/-! ## Step 4: eigenvalue identity -/

/-- If `cos E = cos(x/2) cos k`, then `λ = e^{ix/2} e^{iE}` satisfies the
characteristic equation `λ² − trace(M) λ + det(M) = 0`. -/
theorem M_eigenvalue_plus (x k E : ℝ) (hE : Real.cos E = Real.cos (x/2) * Real.cos k) :
    (Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * Complex.exp ((E:ℂ) * Complex.I)) ^ 2 -
      (M x k).trace * (Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * Complex.exp ((E:ℂ) * Complex.I)) +
      (M x k).det = 0 := by
  rw [M_trace, M_det]
  have hc : ((Real.cos (x/2):ℝ):ℂ) * Complex.cos (k:ℂ) = Complex.cos ((E:ℂ)) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_mul, ← hE, Complex.ofReal_cos]
  have hsq : Complex.exp ((x:ℂ)*Complex.I) =
      Complex.exp (((x/2:ℝ):ℂ)*Complex.I) * Complex.exp (((x/2:ℝ):ℂ)*Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hsq]
  have htwo : Complex.exp ((E:ℂ)*Complex.I) + Complex.exp (-(↑E * Complex.I)) = 2 * Complex.cos ((E:ℂ)) := by
    have h := Complex.two_cos ((E:ℂ))
    rw [show (-↑E * Complex.I : ℂ) = -(↑E * Complex.I) by ring] at h
    rw [h]
  have hmul : Complex.exp ((E:ℂ)*Complex.I) * Complex.exp (-(↑E * Complex.I)) = 1 := by
    rw [← Complex.exp_add]
    have : (↑E * Complex.I : ℂ) + (-(↑E * Complex.I)) = 0 := by ring
    rw [this, Complex.exp_zero]
  have hassoc : ((Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * Complex.exp ((E:ℂ) * Complex.I)) ^ 2 -
      (2 * Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * ((Real.cos (x/2):ℝ):ℂ) * Complex.cos (k:ℂ)) *
        (Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * Complex.exp ((E:ℂ) * Complex.I)) +
      Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * Complex.exp (((x/2:ℝ):ℂ) * Complex.I)) =
      ((Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * Complex.exp ((E:ℂ) * Complex.I)) ^ 2 -
      (2 * Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * (((Real.cos (x/2):ℝ):ℂ) * Complex.cos (k:ℂ))) *
        (Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * Complex.exp ((E:ℂ) * Complex.I)) +
      Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * Complex.exp (((x/2:ℝ):ℂ) * Complex.I)) := by ring
  rw [hassoc, hc]
  linear_combination (Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * Complex.exp ((E:ℂ) * Complex.I)) * htwo +
    (-(Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * Complex.exp (((x/2:ℝ):ℂ) * Complex.I))) * hmul

/-- If `cos E = cos(x/2) cos k`, then `λ = e^{ix/2} e^{-iE}` satisfies the
characteristic equation `λ² − trace(M) λ + det(M) = 0`. -/
theorem M_eigenvalue_minus (x k E : ℝ) (hE : Real.cos E = Real.cos (x/2) * Real.cos k) :
    (Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * Complex.exp (-(↑E * Complex.I))) ^ 2 -
      (M x k).trace * (Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * Complex.exp (-(↑E * Complex.I))) +
      (M x k).det = 0 := by
  rw [M_trace, M_det]
  have hc : ((Real.cos (x/2):ℝ):ℂ) * Complex.cos (k:ℂ) = Complex.cos ((E:ℂ)) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_mul, ← hE, Complex.ofReal_cos]
  have hsq : Complex.exp ((x:ℂ)*Complex.I) =
      Complex.exp (((x/2:ℝ):ℂ)*Complex.I) * Complex.exp (((x/2:ℝ):ℂ)*Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hsq]
  have htwo : Complex.exp (-(↑E * Complex.I)) + Complex.exp ((E:ℂ)*Complex.I) = 2 * Complex.cos ((E:ℂ)) := by
    have h := Complex.two_cos ((E:ℂ))
    rw [show (-↑E * Complex.I : ℂ) = -(↑E * Complex.I) by ring] at h
    rw [h]; ring
  have hmul : Complex.exp (-(↑E * Complex.I)) * Complex.exp ((E:ℂ)*Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have : (-(↑E * Complex.I) : ℂ) + (↑E * Complex.I) = 0 := by ring
    rw [this, Complex.exp_zero]
  have hassoc : ((Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * Complex.exp (-(↑E * Complex.I))) ^ 2 -
      (2 * Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * ((Real.cos (x/2):ℝ):ℂ) * Complex.cos (k:ℂ)) *
        (Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * Complex.exp (-(↑E * Complex.I))) +
      Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * Complex.exp (((x/2:ℝ):ℂ) * Complex.I)) =
      ((Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * Complex.exp (-(↑E * Complex.I))) ^ 2 -
      (2 * Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * (((Real.cos (x/2):ℝ):ℂ) * Complex.cos (k:ℂ))) *
        (Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * Complex.exp (-(↑E * Complex.I))) +
      Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * Complex.exp (((x/2:ℝ):ℂ) * Complex.I)) := by ring
  rw [hassoc, hc]
  linear_combination (Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * Complex.exp (-(↑E * Complex.I))) * htwo +
    (-(Complex.exp (((x/2:ℝ):ℂ) * Complex.I) * Complex.exp (((x/2:ℝ):ℂ) * Complex.I))) * hmul


/-- The direction interchange, in the SAME chart as the existing comparator. -/
def flip : Matrix Directions Directions ℂ := fromBlocks 0 1 1 0

theorem flip_relations : flip.IsHermitian ∧ flip*flip=1 := by
  constructor <;> simp [flip,IsHermitian,fromBlocks_conjTranspose,fromBlocks_multiply,fromBlocks_one]

/-- The restored coin is exactly the existing involution rotation, with its
scalar phase retained. This is an operator identity, not a new walk model. -/
theorem encounter_rotation (x : ℝ) :
    encounter x = Complex.exp (((x/2 : ℝ) : ℂ)*Complex.I) •
      LocalUnitary.rotation flip (-(x/2)) := by
  ext (i | i) (j | j) <;> cases i <;> cases j <;>
    simp [encounter_inl_inl,encounter_inl_inr,encounter_inr_inl,encounter_inr_inr,
      LocalUnitary.rotation,flip,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
      fromBlocks_apply₂₁,fromBlocks_apply₂₂] <;> ring

/-- Principal centered rest eigenphase. No particle identity is assigned. -/
def restPhase (theta : ℝ) : ℝ := Real.arccos (Real.cos theta)

theorem rest_phase_eq (theta : ℝ) (h0 : 0 ≤ theta) (hpi : theta ≤ Real.pi) :
    restPhase theta = theta := Real.arccos_cos h0 hpi

theorem rest_dispersion (x E : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 2*Real.pi)
    (hE0 : 0 ≤ E) (hEpi : E ≤ Real.pi)
    (h : Real.cos E = Real.cos (x/2)*Real.cos 0) : E = x/2 := by
  simp only [Real.cos_zero,mul_one] at h
  exact Real.injOn_cos ⟨hE0,hEpi⟩ ⟨by linarith,by linarith⟩ h

theorem principal_period_max :
    (∀ theta, 43*restPhase theta ≤ PMSubstrate.capacityTerm PMSubstrate.baseline) ∧
    43*restPhase Real.pi = PMSubstrate.capacityTerm PMSubstrate.baseline := by
  constructor
  · intro theta
    have h := Real.arccos_le_pi (Real.cos theta)
    change 43*Real.arccos (Real.cos theta) ≤ Real.pi*43
    linarith
  · rw [rest_phase_eq _ Real.pi_pos.le le_rfl]
    norm_num [PMSubstrate.capacityTerm,PMSubstrate.baseline,mul_comm]

/-- The old restricted phase x in [0,pi] covers only half the principal range. -/
theorem old_period_max :
    (∀ x, 0 ≤ x → x ≤ Real.pi →
      43*restPhase (x/2) ≤ PMSubstrate.capacityTerm PMSubstrate.baseline/2) ∧
    43*restPhase (Real.pi/2) = PMSubstrate.capacityTerm PMSubstrate.baseline/2 := by
  constructor
  · intro x hx0 hx
    rw [rest_phase_eq _ (by linarith) (by linarith [Real.pi_pos])]
    change 43*(x/2) ≤ Real.pi*43/2
    linarith
  · rw [rest_phase_eq _ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    norm_num [PMSubstrate.capacityTerm,PMSubstrate.baseline]
    ring

def bornFlip (theta : ℝ) : ℝ :=
  Complex.normSq (LocalUnitary.rotation flip theta (.inr ()) (.inl ()))

theorem born_flip (theta : ℝ) : bornFlip theta = Real.sin theta ^ 2 := by
  have he : LocalUnitary.rotation flip theta (.inr ()) (.inl ()) =
      Complex.I*(Real.sin theta : ℂ) := by simp [LocalUnitary.rotation,flip]
  rw [bornFlip,he,Complex.normSq_mul,Complex.normSq_I,Complex.normSq_ofReal]
  ring

/-- On the old half-range, the real turn amplitude uniquely gives rest phase. -/
theorem rest_from_amplitude (theta : ℝ) (h0 : 0 ≤ theta) (hh : theta ≤ Real.pi/2) :
    restPhase theta = Real.arcsin (Real.sin theta) := by
  rw [rest_phase_eq theta h0 (by linarith [Real.pi_pos]),
    Real.arcsin_sin (by linarith [Real.pi_pos]) hh]

/-- A flip magnitude alone cannot select a phase across the full principal range. -/
theorem same_born_different_phase : bornFlip 0 = bornFlip Real.pi ∧
    restPhase 0 ≠ restPhase Real.pi := by
  constructor
  · simp [born_flip]
  · rw [rest_phase_eq 0 le_rfl Real.pi_pos.le,rest_phase_eq _ Real.pi_pos.le le_rfl]
    exact Ne.symm Real.pi_ne_zero

/-- Amplitude agrees to cubic error; probability does not agree to first order. -/
theorem amplitude_error (theta : ℝ) : |theta-Real.sin theta| ≤ |theta|^3/6 :=
  Real.abs_sub_sin_le theta

theorem born_ratio_zero :
    Filter.Tendsto (fun theta : ℝ => bornFlip theta/theta)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  have hs : Filter.Tendsto Real.sinc (nhdsWithin 0 {0}ᶜ) (nhds (Real.sinc 0)) :=
    (Real.continuous_sinc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have ht : Filter.Tendsto Real.sin (nhdsWithin 0 {0}ᶜ) (nhds (Real.sin 0)) :=
    (Real.continuous_sin.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have h := hs.mul ht
  simp only [Real.sinc_zero,Real.sin_zero,mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with theta ht
  have hn : theta ≠ 0 := by simpa using ht
  rw [born_flip,Real.sinc_of_ne_zero hn]
  ring

end PMAction.TwoStreamDispersion
