import PMKAutomaton.SpinRootFamily
import PMAction.WallSeesaw
import PMAction.WallDispersion

/-!
# Chirality-graded outer walls

The canonical graded representation now lives in AlignedSpinLift. Odd
spin elements exchange the outer walls; even elements act within them.
SpinRootFamily uses this representation for its seed stabilizers, transport
and constant chirality-correlated wallFamily. This module checks locking,
domain-wall covariance and the directed hop's normalization boundary.

The action preserves wall-sign times chirality and is covariant for the
existing domain-wall Hamiltonian. K must transform with its spin action;
at K=0 this is invariance at every detuning. Generic block covariance needs
only the displayed intertwining relations. The four-spinor hop/back pair
is nilpotent and normalized. A single directed hop embedded on the eight
outer-wall components normalizes to diag(Pminus,Pplus), not to identity.
It is locally admitted by the relaxed projector law. The existing E8
seed stabilizers still obstruct its directed covariance (WallBridge).

The domain-wall rest spectrum is reused from DetuningGap and WallDispersion,
not inferred from that normalized family. With unit inter-wall link its
light mass is m = sqrt(delta^2+1/4)-1/2, so
m^2 = delta^2+1/2-sqrt(delta^2+1/4). There are four zero modes at delta=0.
The quantitative bounds delta^2/(1+delta^2) <= m <= delta^2 and
abs(m-delta^2) <= delta^4 give the quadratic small-detuning law.
WallSeesaw.light at unit link gives the leading Schur mass delta^2. The
exact finite-detuning mass and that leading Schur value are distinguished.
No physical detuning, occupied mode, scalar coupling, per-key splitting or
tick calibration is selected. This construction is for PositiveCover above
Gplus; no covariance claim for the reversing Gpm element is added.
-/
noncomputable section
namespace PMKAutomaton.GradedWalls
open Matrix PMAction ConcreteFermion AlignedSpinLift ClockSymmetry

/-- Outer-wall sign times spinor chirality. It is not either factor alone. -/
def locking : Matrix Sites Sites ℂ := fromBlocks gamma 0 0 (-gamma)

theorem graded_preserves_locking (p : PositiveCover) :
    (gradedDoubled p).val*locking = locking*(gradedDoubled p).val := by
  have hu := chiralityGrade_spec p
  change gradedMatrix (chiralityGrade p) p.val.2.val*locking =
    locking*gradedMatrix (chiralityGrade p) p.val.2.val
  cases h : chiralityGrade p <;> simp [HasGrade, h, gradeSign] at hu <;>
    simp [gradedMatrix, locking, fromBlocks_multiply, hu]

theorem zero_modes_locked (psi : Sites → ℂ) (h : hamiltonian 0 0 *ᵥ psi = 0) :
    locking *ᵥ psi = psi := by
  have hc := (kernel_coordinates psi).1 h
  ext s
  rcases s with i | i <;> fin_cases i <;>
    simp [locking, gamma, mulVec, dotProduct, Fin.sum_univ_four,
      hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]

/-- Generic block covariance. It needs only the displayed intertwining relations;
the Clifford/square hypotheses of hamiltonian_square are additional spectral data. -/
theorem hamiltonian_covariant (b : Bool) (U K K' B G : Spin) (delta : ℝ)
    (hk : U*K = K'*U) (hb : U*B = B*U)
    (hg : U*G = gradeSign b • (G*U)) :
    gradedMatrix b U * DomainWallSpectrum.H K B G delta =
      DomainWallSpectrum.H K' B G delta * gradedMatrix b U := by
  have hp : U*DomainWallSpectrum.plus G =
      (if b then DomainWallSpectrum.minus G else DomainWallSpectrum.plus G)*U := by
    cases b <;> simp [DomainWallSpectrum.plus, DomainWallSpectrum.minus, gradeSign,
      mul_add, add_mul, smul_add, sub_eq_add_neg, hg]
  have hm : U*DomainWallSpectrum.minus G =
      (if b then DomainWallSpectrum.plus G else DomainWallSpectrum.minus G)*U := by
    cases b <;> simp [DomainWallSpectrum.plus, DomainWallSpectrum.minus, gradeSign,
      mul_add, add_mul, smul_add, sub_eq_add_neg, hg]
  have hh : U*DomainWallSpectrum.hop B G =
      (if b then DomainWallSpectrum.back B G else DomainWallSpectrum.hop B G)*U := by
    simp only [DomainWallSpectrum.hop, mul_neg, ← Matrix.mul_assoc, hb]
    rw [Matrix.mul_assoc, hp]
    cases b
    · simp [Matrix.mul_assoc]
    · simp [DomainWallSpectrum.back, Matrix.mul_assoc]
  have ht : U*DomainWallSpectrum.back B G =
      (if b then DomainWallSpectrum.hop B G else DomainWallSpectrum.back B G)*U := by
    simp only [DomainWallSpectrum.back, mul_neg, ← Matrix.mul_assoc, hb]
    rw [Matrix.mul_assoc, hm]
    cases b
    · simp [Matrix.mul_assoc]
    · simp [DomainWallSpectrum.hop, Matrix.mul_assoc]
  have hd : U*(K+delta • B) = (K'+delta • B)*U := by
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, hk, hb]
  cases b <;> simp [gradedMatrix, DomainWallSpectrum.H, fromBlocks_multiply,
    hd, hh, ht] at *

theorem cover_hamiltonian_covariant (p : PositiveCover) (K : Spin) (delta : ℝ) :
    (gradedDoubled p).val * DomainWallSpectrum.H K beta gamma delta =
      DomainWallSpectrum.H (p.val.2.val*K*p.val.2.valᴴ) beta gamma delta * (gradedDoubled p).val := by
  apply hamiltonian_covariant
  · have h : p.val.2.valᴴ*p.val.2.val = 1 := p.val.2.property.1
    simp [Matrix.mul_assoc, h]
  · exact cover_fixes_beta p
  · exact chiralityGrade_spec p


/-- Actual clock geometry, not just a freely renamed momentum matrix. -/
theorem geometric_covariance (p : PositiveCover) (z : ClockRing.V) (delta : ℝ) :
    (gradedDoubled p).val * DomainWallSpectrum.H (clifford z) beta gamma delta =
      DomainWallSpectrum.H (clifford (p.val.1.val.val z)) beta gamma delta * (gradedDoubled p).val := by
  apply hamiltonian_covariant
  · exact p.property z
  · exact cover_fixes_beta p
  · exact chiralityGrade_spec p

/-- At zero momentum the graded positive-cover action is an exact symmetry. -/
theorem rest_covariant (p : PositiveCover) (delta : ℝ) :
    (gradedDoubled p).val * hamiltonian 0 delta = hamiltonian 0 delta * (gradedDoubled p).val := by
  simpa [hamiltonian, DomainWallSpectrum.momentum] using cover_hamiltonian_covariant p 0 delta

/-- The four-spinor pair in the existing domain-wall Hamiltonian. -/
theorem hop_pair_admissible :
    DomainWallSpectrum.hop beta gamma * DomainWallSpectrum.hop beta gamma = 0 ∧
    (DomainWallSpectrum.hop beta gamma)ᴴ = DomainWallSpectrum.back beta gamma ∧
    DomainWallSpectrum.hop beta gamma * DomainWallSpectrum.back beta gamma +
      DomainWallSpectrum.back beta gamma * DomainWallSpectrum.hop beta gamma = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [DomainWallSpectrum.hop, DomainWallSpectrum.plus, beta, gamma,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [DomainWallSpectrum.hop, DomainWallSpectrum.back, DomainWallSpectrum.plus,
        DomainWallSpectrum.minus, beta, gamma, conjTranspose_apply, Matrix.mul_apply,
        Matrix.vecMul, dotProduct, Fin.sum_univ_four]
  · have hh := DomainWallSpectrum.hop_relations beta gamma beta_square gamma_square beta_gamma
    rw [hh.1, hh.2.1, add_comm]
    exact DomainWallSpectrum.plus_add_minus gamma

theorem back_nilpotent :
    DomainWallSpectrum.back beta gamma * DomainWallSpectrum.back beta gamma = 0 := by
  have h := congrArg (fun A : Spin => Aᴴ) hop_pair_admissible.1
  simpa [conjTranspose_mul, hop_pair_admissible.2.1] using h

/-- Embedding just one directed hop into the eight-component outer-wall space. -/
def domainLink : SpinRootFamily.Mat := fromBlocks 0 (DomainWallSpectrum.hop beta gamma) 0 0

theorem domainLink_nilpotent : domainLink*domainLink = 0 := by
  simp [domainLink, fromBlocks_multiply]

theorem domainLink_normalization : domainLink*domainLinkᴴ + domainLinkᴴ*domainLink =
    fromBlocks (DomainWallSpectrum.minus gamma) 0 0 (DomainWallSpectrum.plus gamma) := by
  have hh := DomainWallSpectrum.hop_relations beta gamma beta_square gamma_square beta_gamma
  simp [domainLink, fromBlocks_conjTranspose, fromBlocks_multiply, hop_pair_admissible.2.1, hh.1, hh.2.1,
    ]
  ext (i | i) (j | j) <;> simp [fromBlocks]

theorem domainLink_not_normalized : domainLink*domainLinkᴴ + domainLinkᴴ*domainLink ≠ 1 := by
  rw [domainLink_normalization]
  intro h
  have he := congrArg (fun A : Matrix Sites Sites ℂ => A (.inl 0) (.inl 0)) h
  norm_num [DomainWallSpectrum.minus, gamma] at he

/-- Reuse the existing gap, not a new rest-mass definition. -/
theorem light_square_formula (delta : ℝ) :
    DetuningGap.lightGap delta ^ 2 = delta^2 + 1/2 - Real.sqrt (delta^2+1/4) := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ delta^2+1/4 by positivity)
  unfold DetuningGap.lightGap
  nlinarith

/-- Quantitative quadratic asymptotics: squeeze m between delta²/(1+delta²) and delta². -/
theorem light_quadratic_bounds (delta : ℝ) :
    delta^2/(1+delta^2) ≤ DetuningGap.lightGap delta ∧ DetuningGap.lightGap delta ≤ delta^2 := by
  have hm := DetuningGap.gap_le delta
  have hr := DetuningGap.gap_relation delta
  refine ⟨?_, hm.2⟩
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 1+delta^2)).2
  nlinarith

theorem light_quartic_error (delta : ℝ) :
    |DetuningGap.lightGap delta-delta^2| ≤ delta^4 := by
  have hm := DetuningGap.gap_le delta
  have hr := DetuningGap.gap_relation delta
  rw [abs_of_nonpos (sub_nonpos.mpr hm.2)]
  have hsq : DetuningGap.lightGap delta ^ 2 ≤ delta^4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm.2) (by nlinarith : 0 ≤ delta^2+DetuningGap.lightGap delta)]
  nlinarith

private theorem light_sq_unit (delta : ℝ) :
    WallDispersion.lightGapSq delta 1 = DetuningGap.lightGap delta ^ 2 := by
  have hr : WallDispersion.rr delta 1 = 2*Real.sqrt (delta^2+1/4) := by
    unfold WallDispersion.rr
    rw [show (1 : ℝ)^4+4*1^2*delta^2 = 4*(delta^2+1/4) by ring, Real.sqrt_mul (by norm_num)]
    norm_num
  rw [WallDispersion.lightGapSq, WallDispersion.rhoM, hr, light_square_formula]
  ring

set_option maxHeartbeats 2000000 in
private theorem unit_link_rest (delta : ℝ) : WallDispersion.Hy 0 delta 1 = hamiltonian 0 delta := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    norm_num [WallDispersion.Hy, WallExchange.diag, WallExchange.K, WallExchange.hop, WallExchange.back,
      hamiltonian, DomainWallSpectrum.H, DomainWallSpectrum.momentum, DomainWallSpectrum.hop,
      DomainWallSpectrum.back, DomainWallSpectrum.plus, DomainWallSpectrum.minus, beta, gamma,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]

/-- The light branch is an actual eigenvalue of the full eight-component rest Hamiltonian. -/
theorem light_eigenvalue (delta : ℝ) : ∃ psi : Sites → ℂ, psi ≠ 0 ∧
    hamiltonian 0 delta *ᵥ psi = (DetuningGap.lightGap delta : ℂ) • psi := by
  by_cases hz : delta = 0
  · subst delta
    let psi := zeroState (![1,0,0,0] : Fin 4 → ℂ)
    refine ⟨psi, ?_, ?_⟩
    · intro h
      have he := congrFun h (.inl 0)
      norm_num [psi, zeroState] at he
    · rw [DetuningGap.light_gap_zero]
      simp only [Complex.ofReal_zero, zero_smul, kernel_coordinates]
      norm_num [psi, zeroState]
  · have hm : 0 < DetuningGap.lightGap delta := by
      have hn := (DetuningGap.gap_le delta).1
      have hr := DetuningGap.gap_relation delta
      have hd : 0 < delta^2 := sq_pos_of_ne_zero hz
      nlinarith
    have hM : 0 < WallDispersion.msq3 0 + WallDispersion.lightGapSq delta 1 := by
      rw [light_sq_unit]
      simpa [WallDispersion.msq3] using sq_pos_of_pos hm
    obtain ⟨he, ht⟩ := (WallDispersion.two_dirac_particles 0 delta 1 (by norm_num) hM).2 1 (by norm_num)
    have ht' : (WallDispersion.R 0 delta 1 (WallDispersion.rhoM delta 1) (WallDispersion.rhoP delta 1) 1).trace ≠ 0 := by
      rw [ht]; norm_num
    obtain ⟨psi, hn, hev⟩ := WallDispersion.eigenvector_of_projector 0 delta 1 _ _ he ht'
    refine ⟨psi, hn, ?_⟩
    simpa [unit_link_rest, WallDispersion.msq3, light_sq_unit,
      Real.sqrt_sq (DetuningGap.gap_le delta).1] using hev

theorem light_squared_eigenvalue (delta : ℝ) : ∃ psi : Sites → ℂ, psi ≠ 0 ∧
    (hamiltonian 0 delta * hamiltonian 0 delta) *ᵥ psi =
      ((delta^2+1/2-Real.sqrt (delta^2+1/4) : ℝ) : ℂ) • psi := by
  obtain ⟨psi, hn, he⟩ := light_eigenvalue delta
  refine ⟨psi, hn, ?_⟩
  rw [← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, he, smul_smul]
  rw [← sq, ← Complex.ofReal_pow, light_square_formula]

/-- Four actual zero modes remain at zero detuning. -/
theorem zero_modes : DetuningGap.lightGap 0 = 0 ∧
    Module.finrank ℂ (LinearMap.ker (hamiltonian 0 0).mulVecLin) = 4 :=
  ⟨DetuningGap.light_gap_zero, zero_kernel_finrank⟩

/-- The existing zero-energy Schur complement has leading unit-link mass delta². -/
theorem seesaw_unit_link (delta : ℝ) :
    WallSeesaw.light delta (1 : Matrix (Fin 1) (Fin 1) ℂ) = (delta^2 : ℝ) • 1 := by
  simp [WallSeesaw.light]

/-- The explicit leading block is the already proved zero-energy Schur complement. -/
theorem unit_link_schur_block (delta : ℝ) :
    -(WallSeesaw.V delta * WallSeesaw.Ginv (1 : Matrix (Fin 1) (Fin 1) ℂ) *
      (WallSeesaw.V delta)ᴴ) =
      fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℂ) ((delta^2 : ℝ) • 1) ((delta^2 : ℝ) • 1) 0 := by
  simpa [WallSeesaw.light] using
    WallSeesaw.effective_light_block (1 : Matrix (Fin 1) (Fin 1) ℂ) delta

end PMKAutomaton.GradedWalls
