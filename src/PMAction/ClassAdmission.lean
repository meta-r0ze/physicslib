import PMAction.ConcreteFermion

/-! Permutation-invariant class admission and a common abstract spacetime
Hamiltonian. This does not identify internal carrier coordinates with spin.
Nonempty admission and class-symmetric prices remain explicit premises. -/

noncomputable section
namespace PMAction.ClassAdmission
open Matrix
abbrev Modes := Σ _ : Fin 3, ConcreteFermion.Sites
def observedGenerator (k : Fin 3 → ℝ) (δ : ℝ) : Matrix Modes Modes ℂ :=
 blockDiagonal' (fun _ : Fin 3 => ConcreteFermion.hamiltonian k δ)

def observedGenerator_line (v : Fin 3 → ℝ) (δ : ℝ) : Matrix Modes Modes ℂ :=
 blockDiagonal' (fun _ : Fin 3 => ConcreteFermion.lineHamiltonian v δ)

theorem observedGenerator_eq_line (k : Fin 3 → ℝ) (δ : ℝ) :
    observedGenerator k δ =
      observedGenerator_line (fun j => Real.sin (k j)) δ := by
  unfold observedGenerator observedGenerator_line
  rw [ConcreteFermion.hamiltonian_eq_line]

/-- **Class symmetry with the generic line.** -/
theorem observed_class_symmetric_line (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → ℝ) (δ : ℝ)
    (c d : Fin 3) (i j : ConcreteFermion.Sites) :
    observedGenerator_line v δ ⟨σ c, i⟩ ⟨σ d, j⟩ =
      observedGenerator_line v δ ⟨c, i⟩ ⟨d, j⟩ := by
  unfold observedGenerator_line
  by_cases h : c = d
  · subst h
    simp
  · simp [blockDiagonal'_apply, h, σ.injective.ne h]

/-- **Class symmetry of the observed vacuum.** -/
theorem observed_class_symmetric (σ : Equiv.Perm (Fin 3)) (k : Fin 3 → ℝ) (δ : ℝ)
    (c d : Fin 3) (i j : ConcreteFermion.Sites) :
    observedGenerator k δ ⟨σ c, i⟩ ⟨σ d, j⟩ = observedGenerator k δ ⟨c, i⟩ ⟨d, j⟩ := by
  rw [observedGenerator_eq_line]
  exact observed_class_symmetric_line σ (fun j => Real.sin (k j)) δ c d i j

/-- **The invariant sets of classes.** -/
theorem invariant_subsets :
    ∀ S : Finset (Fin 3), (∀ σ : Equiv.Perm (Fin 3), S.map σ.toEmbedding = S) →
      S = ∅ ∨ S = Finset.univ := by
  decide +kernel

/-- **All three classes are admitted.** -/
theorem all_classes_admitted (S : Finset (Fin 3))
    (hsym : ∀ σ : Equiv.Perm (Fin 3), S.map σ.toEmbedding = S) (hne : S.Nonempty) :
    S = Finset.univ := by
  rcases invariant_subsets S hsym with h | h
  · exact absurd h hne.ne_empty
  · exact h

end PMAction.ClassAdmission
