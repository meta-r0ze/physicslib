import E8Action.WallDispersion
import E8Action.RelativisticPhase

/-!
# The two-wall spectrum gives Paper IV's relativistic energies

Paper II's `WallDispersion.two_dirac_particles` shows that the eight-component one-flavor
two-wall Hamiltonian is exactly two Dirac particles. Their energies are `±√(|k|² + m±²)`, each with
two spin states, where `m₊² m₋² = δ⁴` and `m₊² + m₋² = y² + 2δ²`.

* `wall_energy_collinear`: for collinear momentum `k = (p, 0, 0)`, each branch energy is
  `RelativisticPhase.energy p m` with `m = √(m±²)`.
* `wall_seesaw`: the light mass is `m₋² = δ⁴/m₊²`.

Still inputs: which flavor link `y` (or matrix `Y`) is physical, the identification of
accessible states, and preparation and readout. The exact multi-flavor reduction is now in
`FlavorWallReduction`; the sine-momentum identification is in the `WallLatticeSpectrum` namespace below.
The nondegenerate-branch rank statement is checked in `WallRanks`.
-/

noncomputable section
namespace E8Action.WallSpectrumLink
open E8Action.WallDispersion

theorem wall_energy_collinear (p δ : ℝ) (b : ℝ) (hb : 0 ≤ δ ^ 2 + b) :
    Eb ![p, 0, 0] δ b = RelativisticPhase.energy p (Real.sqrt (δ ^ 2 + b)) := by
  simp only [Eb, RelativisticPhase.energy, msq3, Real.sq_sqrt hb]
  congr 1; simp; ring

theorem wall_energies (p δ y : ℝ) (hy : y ≠ 0) :
    Eb ![p, 0, 0] δ (rhoP δ y) = RelativisticPhase.energy p (Real.sqrt (heavyGapSq δ y)) ∧
      Eb ![p, 0, 0] δ (rhoM δ y) = RelativisticPhase.energy p (Real.sqrt (lightGapSq δ y)) := by
  obtain ⟨-, -, hP, hM⟩ := branch_gap_squares δ y hy
  exact ⟨wall_energy_collinear p δ _ hP.le, wall_energy_collinear p δ _ hM⟩

theorem wall_seesaw (δ y : ℝ) (hy : y ≠ 0) : lightGapSq δ y = δ ^ 4 / heavyGapSq δ y := by
  obtain ⟨h, -, hP, -⟩ := branch_gap_squares δ y hy
  rw [eq_div_iff hP.ne', mul_comm, h]

end E8Action.WallSpectrumLink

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
