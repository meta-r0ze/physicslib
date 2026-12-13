import E8Action.WallSpectrumLink

/-! The wall Hamiltonian `WallDispersion.Hy` at unit link is the line Hamiltonian
`lineHamiltonian v δ` for every kinetic vector `v` (on the aligned-root line `v` is the root kinetic
vector, ParticleSubstrate `RootFermion.root_is_line`), with its branch and phase bridge. This does not
select detuning, link strengths or physical branch access. -/
noncomputable section
namespace E8Action.WallLatticeSpectrum
open Matrix E8Action E8Action.WallDispersion

lemma kinetic_identification (v : Fin 3 → ℝ) :
    WallExchange.K v=ConcreteFermion.kineticVector v := rfl

lemma hop_identification : WallExchange.hop=
    DomainWallSpectrum.hop ConcreteFermion.beta ConcreteFermion.gamma := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [WallExchange.hop,DomainWallSpectrum.hop,DomainWallSpectrum.plus,
      ConcreteFermion.beta,ConcreteFermion.gamma,mul_apply,vecMul,dotProduct,Fin.sum_univ_four]

lemma back_identification : WallExchange.back=
    DomainWallSpectrum.back ConcreteFermion.beta ConcreteFermion.gamma := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [WallExchange.back,DomainWallSpectrum.back,DomainWallSpectrum.minus,
      ConcreteFermion.beta,ConcreteFermion.gamma,mul_apply,vecMul,dotProduct,Fin.sum_univ_four]

/-- This is exactly the line Hamiltonian, not just a Hamiltonian with a similar dispersion
relation. -/
theorem line_hamiltonian (v : Fin 3 → ℝ) (δ : ℝ) :
    Hy v δ 1=ConcreteFermion.lineHamiltonian v δ := by
  simp only [Hy,ConcreteFermion.lineHamiltonian,DomainWallSpectrum.H,WallExchange.diag,
    kinetic_identification,hop_identification,back_identification,Complex.ofReal_one,one_smul]
  congr 1

/-- The exact one-flavor theorem applies at every kinetic vector for
which the light energy is positive. Its cardinality is a projector trace. -/
theorem line_branches (v : Fin 3 → ℝ) (δ y : ℝ) (hy : y ≠ 0)
    (hM : 0<msq3 v+lightGapSq δ y) :
    (∀ σ : ℂ, σ*σ=1 →
      Hy v δ y * R v δ y (rhoP δ y) (rhoM δ y) σ=
        (σ*(Real.sqrt (msq3 v+heavyGapSq δ y) : ℂ)) •
          R v δ y (rhoP δ y) (rhoM δ y) σ ∧
      (R v δ y (rhoP δ y) (rhoM δ y) σ).trace=2) ∧
    (∀ σ : ℂ, σ*σ=1 →
      Hy v δ y * R v δ y (rhoM δ y) (rhoP δ y) σ=
        (σ*(Real.sqrt (msq3 v+lightGapSq δ y) : ℂ)) •
          R v δ y (rhoM δ y) (rhoP δ y) σ ∧
      (R v δ y (rhoM δ y) (rhoP δ y) σ).trace=2) :=
  two_dirac_particles v δ y hy hM

/-- At a collinear kinetic vector `(s,0,0)`, the exact mass-squared half-phase error.
The domain `s>0` is explicit. -/
theorem half_phase_error (s δ yi yj t : ℝ) (hi : yi ≠ 0) (hj : yj ≠ 0)
    (hp : 0<s) :
    |t*(Eb ![s,0,0] δ (rhoM δ yi)-Eb ![s,0,0] δ (rhoM δ yj))/2-
      t*(lightGapSq δ yi-lightGapSq δ yj)/(4*s)| ≤
      |t| *(lightGapSq δ yi^2+lightGapSq δ yj^2)/(16*(s)^3) := by
  rw [(WallSpectrumLink.wall_energies (s) δ yi hi).2,
    (WallSpectrumLink.wall_energies (s) δ yj hj).2]
  have hmi := (branch_gap_squares δ yi hi).2.2.2
  have hmj := (branch_gap_squares δ yj hj).2.2.2
  convert RelativisticPhase.half_phase_error (s)
    (Real.sqrt (lightGapSq δ yi)) (Real.sqrt (lightGapSq δ yj)) t hp using 1 <;>
    simp only [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hmi,Real.sq_sqrt hmj]

end E8Action.WallLatticeSpectrum
