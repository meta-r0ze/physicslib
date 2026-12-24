import E8Action.Machine.RootReferencePreparation

/-!
# Uniform sampling does not supply a prepared reference

Two distinct interpretations are tested separately. A uniform incoherent
carrier mixture is fixed by every closed unitary carrier update. A coherent
constant-amplitude carrier state is fixed by every reconstructed involution
phase and their finite words. Neither supplies the known basis reference
under those respective contracts. This does not identify either interpretation
with the physical vacuum, exclude open preparation, or conflate sampling and coherence.
-/
noncomputable section
namespace E8Action.ReferenceSourceBoundary
open Matrix CommonResponse RootReferencePreparation
abbrev C := ActualRootRepair.C

def uniformMixture : Matrix C C ℂ := (1/8 : ℂ) • 1

def referenceProjector : Matrix C C ℂ :=
  vecMulVec (Pi.single recordLabel 1) (star (Pi.single recordLabel 1))

theorem mixture_trace : uniformMixture.trace = 1 := by
  simp [uniformMixture, trace_smul, trace_one, CarrierEvents.carrier_card]

/-- Arbitrary closed coherent controls do not purify a maximally mixed carrier source. -/
theorem mixture_invariant (U : Matrix C C ℂ) (hu : U ∈ unitary (Matrix C C ℂ)) :
    U * uniformMixture * Uᴴ = uniformMixture := by
  have hr : U*Uᴴ=1 := hu.2
  rw [uniformMixture, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hr]

/-- In the stated incoherent-source model, closed unitary control cannot increase
this diagonal reference weight. Measurement/conditioning is not included. -/
theorem reference_weight (U : Matrix C C ℂ) (hu : U ∈ unitary (Matrix C C ℂ)) :
    (U * uniformMixture * Uᴴ) recordLabel recordLabel = 1/8 := by
  rw [mixture_invariant U hu]
  simp [uniformMixture]

theorem mixture_ne_reference : uniformMixture ≠ referenceProjector := by
  intro h
  have hh := congrFun (congrFun h seedLabel) seedLabel
  norm_num [uniformMixture, referenceProjector, vecMulVec, distinct] at hh

theorem no_closed_mixed_source (U : Matrix C C ℂ) (hu : U ∈ unitary (Matrix C C ℂ)) :
    U * uniformMixture * Uᴴ ≠ referenceProjector := by
  rw [mixture_invariant U hu]
  exact mixture_ne_reference

section Fixed
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.Operator in
/-- Every vector fixed by the involution is fixed by its phase. -/
theorem phase_fixes (e : Equiv.Perm ι) (he : Function.Involutive e) (p t : ℝ)
    (v : ι → ℂ) (hp : e.permMatrix ℂ *ᵥ v = v) :
    RootTransferPhase.phase e p t *ᵥ v = v := by
  have hplus : InvolutionSpectral.plus (e.permMatrix ℂ) *ᵥ v = v := by
    rw [InvolutionSpectral.plus, smul_mulVec, add_mulVec, one_mulVec, hp]
    ext i
    simp
    ring
  have hminus : InvolutionSpectral.minus (e.permMatrix ℂ) *ᵥ v = 0 := by
    rw [InvolutionSpectral.minus, smul_mulVec, sub_mulVec, one_mulVec, hp, sub_self, smul_zero]
  rw [RootTransferPhase.phase_formula e he, add_mulVec, smul_mulVec, hplus, hminus]
  simp

theorem phase_fixes_uniform (e : Equiv.Perm ι) (he : Function.Involutive e) (p t : ℝ) :
    RootTransferPhase.phase e p t *ᵥ (fun _ : ι => (1 : ℂ)) = fun _ => 1 :=
  phase_fixes e he p t _ (by rw [Matrix.permMatrix_mulVec]; rfl)

/-- Common fixed vectors survive any ordering of the gates. -/
theorem word_fixes (gates : List (Matrix ι ι ℂ)) (v : ι → ℂ)
    (hg : ∀ A ∈ gates, A *ᵥ v = v) : gates.prod *ᵥ v = v := by
  induction gates with
  | nil => simp
  | cons A gates ih =>
    rw [List.prod_cons, ← mulVec_mulVec, ih (fun B hb => hg B (by simp [hb]))]
    exact hg A (by simp)

end Fixed

/-- Constant amplitudes cannot become a single prepared carrier through such
closed words, whatever nonzero common normalization is used. -/
theorem no_uniform_coherent_preparation (gates : List (Matrix C C ℂ))
    (hg : ∀ A ∈ gates, A *ᵥ (fun _ : C => (1 : ℂ)) = fun _ => 1)
    (s : ℂ) (hs : s ≠ 0) :
    gates.prod *ᵥ (fun _ : C => s) ≠ ActualRootRepair.pack 0 reference := by
  have he : (fun _ : C => s) = s • (fun _ : C => (1 : ℂ)) := by ext i; simp
  rw [he, Matrix.mulVec_smul, word_fixes gates _ hg, reference_basis]
  intro h
  have hh := congrFun h seedLabel
  simp [distinct] at hh
  exact hs hh

end E8Action.ReferenceSourceBoundary
