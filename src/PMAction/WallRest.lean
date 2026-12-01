import PMAction.RootLinkSymbol
import PMAction.WallSeesaw
import PMAction.WallDispersion
import PMAction.WallChiralCurrent
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Shared graded-wall Hamiltonian and rest-spectrum algebra

This module owns the generic block action, locking operator, domain-wall
hop and projector support, exact unit-link light spectrum, detuning bounds,
and conditional scaled generator. It uses the existing DomainWallSpectrum,
DetuningGap, WallDispersion and WallSeesaw results. It selects no root
geometry, carrier, flavour matrix, detuning, rate or occupied mode.

For positive R the scaled Hamiltonian has light branch R*lightGap(delta/R),
with leading value delta^2/R. The bounds state the branch and scale explicitly.
This is not an equality between a finite-tick unitary coin and a Hamiltonian.
-/
noncomputable section
namespace PMAction.WallRest
open Matrix ConcreteFermion

/-- Scalar sign of a chirality grade. -/
def gradeSign (b : Bool) : ℂ := if b then -1 else 1

/-- Exchange outer walls exactly when the spin part changes chirality. -/
def gradedMatrix (b : Bool) (U : Spin) : Matrix Sites Sites ℂ :=
  if b then fromBlocks 0 U U 0 else fromBlocks U 0 0 U

def gradedUnitary (b : Bool) (U : unitary Spin) : unitary (Matrix Sites Sites ℂ) :=
  ⟨gradedMatrix b U.val, by
    have hl : U.valᴴ*U.val = 1 := U.property.1
    have hr : U.val*U.valᴴ = 1 := U.property.2
    constructor
    · change (gradedMatrix b U.val)ᴴ*gradedMatrix b U.val = 1
      cases b <;> simp [gradedMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, hl, fromBlocks_one]
    · change gradedMatrix b U.val*(gradedMatrix b U.val)ᴴ = 1
      cases b <;> simp [gradedMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, hr, fromBlocks_one]⟩

/-- Outer-wall sign times spinor chirality. It is not either factor alone. -/
def locking : Matrix Sites Sites ℂ := fromBlocks gamma 0 0 (-gamma)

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
def domainLink : Matrix Sites Sites ℂ := fromBlocks 0 (DomainWallSpectrum.hop beta gamma) 0 0

theorem domainLink_nilpotent : domainLink*domainLink = 0 := by
  simp [domainLink, fromBlocks_multiply]

theorem domainLink_normalization : domainLink*domainLinkᴴ + domainLinkᴴ*domainLink =
    fromBlocks (DomainWallSpectrum.minus gamma) 0 0 (DomainWallSpectrum.plus gamma) := by
  have hh := DomainWallSpectrum.hop_relations beta gamma beta_square gamma_square beta_gamma
  simp [domainLink, fromBlocks_conjTranspose, fromBlocks_multiply, hop_pair_admissible.2.1, hh.1, hh.2.1,
    ]
  ext (i | i) (j | j) <;> simp [fromBlocks]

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

/-- Reindex a single spectator flavour, without adding any degrees of freedom. -/
def unitIndex : Sites → (Fin 4 × Unit) ⊕ (Fin 4 × Unit) :=
  Sum.map (fun i => (i,())) (fun i => (i,()))

def oneFlavorH2 (delta1 delta2 : ℝ) (Y : Matrix Unit Unit ℂ) : Matrix Sites Sites ℂ :=
  (WallExchange.H2 0 delta1 delta2 Y).submatrix unitIndex unitIndex

/-- All H2 links have zero same-chirality inter-wall matrix elements. -/
theorem h2_same_chirality_zero {f : Type*} [Fintype f] [DecidableEq f]
    (delta1 delta2 : ℝ) (Y : Matrix f f ℂ) (j k : f) :
    WallExchange.H2 0 delta1 delta2 Y (.inl (0,j)) (.inr (0,k)) = 0 := by
  simp [WallExchange.H2, WallExchange.hop]

/-- The directed domain-wall link meets the relaxed local admission law. -/
theorem directed_support : RootLinkSymbol.support domainLink =
    fromBlocks (DomainWallSpectrum.minus gamma) 0 0 (DomainWallSpectrum.plus gamma) :=
  domainLink_normalization

theorem directed_projector :
    RootLinkSymbol.support domainLink * RootLinkSymbol.support domainLink =
      RootLinkSymbol.support domainLink := by
  rw [directed_support]
  ext (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;>
    norm_num [DomainWallSpectrum.minus, DomainWallSpectrum.plus, gamma,
      Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four]

theorem directed_rank : Matrix.rank (RootLinkSymbol.support domainLink) = 4 := by
  let d : Sites → ℂ := Sum.elim (![0,0,1,1]) (![1,1,0,0])
  have hd : RootLinkSymbol.support domainLink = diagonal d := by
    rw [directed_support]
    ext (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;>
      norm_num [d, DomainWallSpectrum.minus, DomainWallSpectrum.plus, gamma]
  rw [hd, Matrix.rank_diagonal]
  rw [Fintype.card_subtype, Finset.card_filter]
  norm_num [d, Fintype.sum_sum_type, Fin.sum_univ_four]

theorem directed_ne_adjoint : domainLink ≠ domainLinkᴴ := by
  intro h
  have he := congrArg (fun A : Matrix Sites Sites ℂ => A (.inl 2) (.inr 0)) h
  norm_num [domainLink, DomainWallSpectrum.hop, DomainWallSpectrum.plus,
    beta, gamma, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four] at he

/-- Conditional Hamiltonian bridge, with the coin GENERATOR delta*beta8.
It is not an equality between a finite unitary coin and a Hamiltonian. -/
theorem directed_generator (R delta : ℝ) (hR : R ≠ 0) :
    (R : ℂ) • (domainLink+domainLinkᴴ) +
      (delta : ℂ) • VacuumSplit.beta8 =
      (R : ℂ) • DomainWallSpectrum.H 0 beta gamma (delta/R) := by
  have hd : (R : ℂ)*((delta/R : ℝ) : ℂ) = delta := by
    exact_mod_cast (mul_div_cancel₀ delta hR)
  push_cast at hd
  simp [domainLink, fromBlocks_conjTranspose, hop_pair_admissible.2.1,
    DomainWallSpectrum.H, VacuumSplit.beta8, smul_add, smul_smul, hd]
  ext (i|i) (j|j) <;> simp [fromBlocks, ← mul_assoc, hd]

/-- The conditional scaled Hamiltonian has the existing light eigenvalue.
This does not assert that the directed coefficient descends to a root Family. -/
theorem directed_light_eigenvalue (R delta : ℝ) (hR : 0 < R) :
    ∃ psi : Sites → ℂ, psi ≠ 0 ∧
      ((R : ℂ) • (domainLink+domainLinkᴴ) +
        (delta : ℂ) • VacuumSplit.beta8) *ᵥ psi =
        ((R*DetuningGap.lightGap (delta/R) : ℝ) : ℂ) • psi := by
  obtain ⟨psi, hn, he⟩ := light_eigenvalue (delta/R)
  refine ⟨psi, hn, ?_⟩
  rw [directed_generator R delta hR.ne']
  have hh : DomainWallSpectrum.H 0 beta gamma (delta/R) = hamiltonian 0 (delta/R) := by
    simp [hamiltonian, DomainWallSpectrum.momentum]
  rw [hh, Matrix.smul_mulVec, he, smul_smul, Complex.ofReal_mul]

/-- In the displayed scaled Hamiltonian the light branch is R*lightGap(delta/R).
Its quadratic bounds reuse DetuningGap; no R or delta is selected. -/
theorem directed_seesaw_bounds (R delta : ℝ) (hR : 0 < R) :
    delta^2/(R*(1+(delta/R)^2)) ≤ R*DetuningGap.lightGap (delta/R) ∧
      R*DetuningGap.lightGap (delta/R) ≤ delta^2/R := by
  have hg := DetuningGap.gap_le (delta/R)
  have he := DetuningGap.gap_relation (delta/R)
  have hq : (delta/R)^2/(1+(delta/R)^2) ≤ DetuningGap.lightGap (delta/R) := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<1+(delta/R)^2)).2
    nlinarith
  constructor
  · have h := mul_le_mul_of_nonneg_left hq hR.le
    convert h using 1 <;> field_simp <;> ring
  · have h := mul_le_mul_of_nonneg_left hg.2 hR.le
    convert h using 1 <;> field_simp <;> ring

/-- It is not a wall selector on all states: the first-wall coordinate 2
is retained by the chiral projector while its second-wall restriction is zero. -/
theorem outer_wall_not_chiral_sector :
    ∃ psi : Sites → ℂ, WallChiralCurrent.projector *ᵥ psi = psi ∧
      WallChiralCurrent.secondWall psi = 0 ∧ psi ≠ 0 := by
  let psi : Sites → ℂ := Sum.elim (![0,0,1,0] : Fin 4 → ℂ) (fun _ => 0)
  refine ⟨psi, ?_, ?_, ?_⟩
  · ext s
    rcases s with i | i <;> fin_cases i <;>
      norm_num [psi, WallChiralCurrent.projector, WallChiralCurrent.chirality, gamma,
        sub_mulVec, smul_mulVec, fromBlocks_mulVec, mulVec, dotProduct, Fin.sum_univ_four]
  · ext s
    rcases s with i | i <;> simp [psi, WallChiralCurrent.secondWall]
  · intro h
    have he := congrFun h (.inl 2)
    norm_num [psi] at he


end PMAction.WallRest
