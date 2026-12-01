import PMKAutomaton.SpinRootFamily
import PMAction.WallExchange
import PMKAutomaton.GradedWalls
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Projector links, the domain-wall generator, and the remaining stabilizer test

Root-link admission now requires Pi = c*c-adjoint+c-adjoint*c to be a
projector. The completed rotation fixes 1-Pi. The directed domain-wall link
A has Pi = diag(Pminus,Pplus), rank four, and is locally admitted. Full
normalization is only a special case; the earlier normalized-member
counterexample below still applies to that particular member.

The graded action sends A to A-adjoint for odd grade and fixes A for even
grade. This is a two-element transport orbit, not a directed coefficient
Family on the current E8 roots: generator 6 is odd and fixes all three
orbit seeds. Covariance there would require A=A-adjoint, which is false.
Thus projector admission alone does not make A a root-family member. No
new orientation label or changed root action is assumed to bypass this.

For a supplied generator, the exact conditional identity is
R*(A+A-adjoint)+delta*beta8 = R*H(0,beta,gamma,delta/R), for R nonzero.
The coin here means its GENERATOR delta*beta8, not a finite-tick unitary.
For positive R the existing light branch is R*lightGap(delta/R). Its bounds
are delta^2/(R*(1+(delta/R)^2)) <= m <= delta^2/R. They give the quadratic
seesaw scaling at fixed positive R. These are reused domain-wall results,
not a theorem that the arbitrary palindromic coin product is this evolution.

No Y or generation-index map is derived. The three root-orbit rates and
the unitary on-site path remain supplied. A native beta attempt probability
is not equated to a classical turn workload. The economy selection and the
multi-flavour seesaw remain conditional on their domain-wall inputs; no
kappa_O or per-key coupling is selected. The physical directed-pair action,
kinetic law, occupied mode, schedule and calibration remain open.
-/
noncomputable section
namespace PMKAutomaton.WallBridge
open Matrix PMAction ConcreteFermion SpinRootFamily

/-- The actual generic form, with the canonical graded seed transport. -/
theorem rest_product (F : Family) (rate : Root → ℝ) (coin : ℝ → Mat) (t : ℝ) :
    symbol F (fun _ => 1) (fun _ => by simp) rate coin t =
      (AlignedRootWalk.order.map fun r => AlignedWalk.rotate
        (RootLinkSymbol.hop (F.link r) (F.nilpotent r) (F.support_projector r) 1 (by simp))
        (rate r*(t/2))).prod * coin t *
      (AlignedRootWalk.order.reverse.map fun r => AlignedWalk.rotate
        (RootLinkSymbol.hop (F.link r) (F.nilpotent r) (F.support_projector r) 1 (by simp))
        (rate r*(t/2))).prod := rest_matrix F rate coin t

/-- The three orbit rates only weight one common generator in this member. -/
theorem constant_rest (a : Fin 3 → ℝ) (t : ℝ) :
    symbol wallFamily (fun _ => 1) (fun _ => by simp)
      (fun r => a (AlignedRootWalk.rootKind r)) (fun _ => 1) t =
      LocalUnitary.rotation wallInvolution ((6*a 0+6*a 1+12*a 2)*t) := by
  rw [wall_rest, rate_sum]

/-- Reindex a single spectator flavour, without adding any degrees of freedom. -/
def unitIndex : Sites → (Fin 4 × Unit) ⊕ (Fin 4 × Unit) :=
  Sum.map (fun i => (i,())) (fun i => (i,()))

def oneFlavorH2 (delta1 delta2 : ℝ) (Y : Matrix Unit Unit ℂ) : Mat :=
  (WallExchange.H2 0 delta1 delta2 Y).submatrix unitIndex unitIndex

/-- All H2 links have zero same-chirality inter-wall matrix elements. -/
theorem h2_same_chirality_zero {f : Type*} [Fintype f] [DecidableEq f]
    (delta1 delta2 : ℝ) (Y : Matrix f f ℂ) (j k : f) :
    WallExchange.H2 0 delta1 delta2 Y (.inl (0,j)) (.inr (0,k)) = 0 := by
  simp [WallExchange.H2, WallExchange.hop]

/-- The generator of an admitted constant-family rest path is outside H2,
even allowing arbitrary detunings, link and scalar energy offset. -/
theorem weighted_generator_not_h2 (r : ℝ) (hr : r ≠ 0) (offset : ℂ)
    (delta1 delta2 : ℝ) (Y : Matrix Unit Unit ℂ) :
    (r : ℂ) • wallInvolution ≠ offset • (1 : Mat) + oneFlavorH2 delta1 delta2 Y := by
  intro h
  have he := congrArg (fun A : Mat => A (.inl 0) (.inr 0)) h
  have hz : (r : ℂ) = 0 := by
    simpa [wallInvolution_blocks, oneFlavorH2, unitIndex, WallExchange.H2,
      WallExchange.hop] using he
  exact hr (Complex.ofReal_eq_zero.mp hz)

/-- Literal finite-tick equality fails already for the admitted idle unitary. -/
theorem idle_rest_not_h2 (delta1 delta2 : ℝ) (Y : Matrix Unit Unit ℂ) (t : ℝ) :
    symbol wallFamily (fun _ => 1) (fun _ => by simp)
      (fun _ => 0) (fun _ => 1) t ≠ oneFlavorH2 delta1 delta2 Y := by
  rw [wall_zero_rates]
  intro h
  have he := congrArg (fun A : Mat => A (.inl 0) (.inl 0)) h
  norm_num [oneFlavorH2, unitIndex, WallExchange.H2, WallExchange.diag,
    WallExchange.K, beta] at he

/-- The directed domain-wall link meets the relaxed local admission law. -/
theorem directed_support : RootLinkSymbol.support GradedWalls.domainLink =
    fromBlocks (DomainWallSpectrum.minus gamma) 0 0 (DomainWallSpectrum.plus gamma) :=
  GradedWalls.domainLink_normalization

theorem directed_projector :
    RootLinkSymbol.support GradedWalls.domainLink * RootLinkSymbol.support GradedWalls.domainLink =
      RootLinkSymbol.support GradedWalls.domainLink := by
  rw [directed_support]
  ext (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;>
    norm_num [DomainWallSpectrum.minus, DomainWallSpectrum.plus, gamma,
      Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four]

theorem directed_rank : Matrix.rank (RootLinkSymbol.support GradedWalls.domainLink) = 4 := by
  let d : Sites → ℂ := Sum.elim (![0,0,1,1]) (![1,1,0,0])
  have hd : RootLinkSymbol.support GradedWalls.domainLink = diagonal d := by
    rw [directed_support]
    ext (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;>
      norm_num [d, DomainWallSpectrum.minus, DomainWallSpectrum.plus, gamma]
  rw [hd, Matrix.rank_diagonal]
  rw [Fintype.card_subtype, Finset.card_filter]
  norm_num [d, Fintype.sum_sum_type, Fin.sum_univ_four]

/-- The actual graded transport shape is a two-element orbit {A,A-adjoint}.
This is not a constant covariant directed coefficient on the existing roots. -/
theorem directed_conjugation (p : AlignedSpinLift.PositiveCover) :
    conjugate p GradedWalls.domainLink =
      if AlignedSpinLift.chiralityGrade p then GradedWalls.domainLinkᴴ else GradedWalls.domainLink := by
  have hu := AlignedSpinLift.chiralityGrade_spec p
  have hp : p.val.2.val*DomainWallSpectrum.plus gamma =
      (if AlignedSpinLift.chiralityGrade p then DomainWallSpectrum.minus gamma else DomainWallSpectrum.plus gamma)*p.val.2.val := by
    cases h : AlignedSpinLift.chiralityGrade p <;>
      simp [AlignedSpinLift.HasGrade, h, AlignedSpinLift.gradeSign] at hu <;>
      simp [DomainWallSpectrum.plus, DomainWallSpectrum.minus, mul_add, add_mul,
        sub_eq_add_neg, smul_add, hu]
  have hb := AlignedSpinLift.cover_fixes_beta p
  have hh : p.val.2.val*DomainWallSpectrum.hop beta gamma =
      (if AlignedSpinLift.chiralityGrade p then DomainWallSpectrum.back beta gamma
        else DomainWallSpectrum.hop beta gamma)*p.val.2.val := by
    simp only [DomainWallSpectrum.hop, mul_neg, ← Matrix.mul_assoc, hb]
    rw [Matrix.mul_assoc, hp]
    cases AlignedSpinLift.chiralityGrade p <;>
      simp [DomainWallSpectrum.back, DomainWallSpectrum.hop, Matrix.mul_assoc]
  have hr : p.val.2.val*p.val.2.valᴴ=1 := p.val.2.property.2
  change AlignedSpinLift.gradedMatrix (AlignedSpinLift.chiralityGrade p) p.val.2.val *
    GradedWalls.domainLink * (AlignedSpinLift.gradedMatrix (AlignedSpinLift.chiralityGrade p) p.val.2.val)ᴴ = _
  cases h : AlignedSpinLift.chiralityGrade p <;> simp [h] at hh <;>
    simp [AlignedSpinLift.gradedMatrix, GradedWalls.domainLink, fromBlocks_conjTranspose,
      fromBlocks_multiply, ← Matrix.mul_assoc, hh, Matrix.mul_assoc, hr,
      GradedWalls.hop_pair_admissible.2.1]

theorem directed_ne_adjoint : GradedWalls.domainLink ≠ GradedWalls.domainLinkᴴ := by
  intro h
  have he := congrArg (fun A : Mat => A (.inl 2) (.inr 0)) h
  norm_num [GradedWalls.domainLink, DomainWallSpectrum.hop, DomainWallSpectrum.plus,
    beta, gamma, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four] at he

/-- The existing odd generator fixes every chosen root-orbit seed. -/
theorem odd_seed_stabilizer : ∀ i : Fin 3,
    AlignedSpinLift.generatorCover 6 • AlignedRootWalk.seed i = AlignedRootWalk.seed i := by
  change ∀ i : Fin 3, AlignedRootWalk.rootAction (ClockSymmetry.positiveGenerator 6)
    (AlignedRootWalk.seed i) = AlignedRootWalk.seed i
  decide +kernel

/-- Relaxing normalization does NOT make A a member of the current covariant
root family: its odd seed stabilizer would equate A and its adjoint. -/
theorem directed_not_root_seed (F : Family) (i : Fin 3) :
    F.link (AlignedRootWalk.seed i) ≠ GradedWalls.domainLink := by
  intro he
  have hc := F.covariant (AlignedSpinLift.generatorCover 6) (AlignedRootWalk.seed i)
  rw [odd_seed_stabilizer, he, directed_conjugation, AlignedSpinLift.generator_grade] at hc
  exact directed_ne_adjoint hc

/-- Conditional Hamiltonian bridge, with the coin GENERATOR delta*beta8.
It is not an equality between a finite unitary coin and a Hamiltonian. -/
theorem directed_generator (R delta : ℝ) (hR : R ≠ 0) :
    (R : ℂ) • (GradedWalls.domainLink+GradedWalls.domainLinkᴴ) +
      (delta : ℂ) • VacuumSplit.beta8 =
      (R : ℂ) • DomainWallSpectrum.H 0 beta gamma (delta/R) := by
  have hd : (R : ℂ)*((delta/R : ℝ) : ℂ) = delta := by
    exact_mod_cast (mul_div_cancel₀ delta hR)
  push_cast at hd
  simp [GradedWalls.domainLink, fromBlocks_conjTranspose, GradedWalls.hop_pair_admissible.2.1,
    DomainWallSpectrum.H, VacuumSplit.beta8, smul_add, smul_smul, hd]
  ext (i|i) (j|j) <;> simp [fromBlocks, ← mul_assoc, hd]

/-- The conditional scaled Hamiltonian has the existing light eigenvalue.
This does not assert that the directed coefficient descends to a root Family. -/
theorem directed_light_eigenvalue (R delta : ℝ) (hR : 0 < R) :
    ∃ psi : Sites → ℂ, psi ≠ 0 ∧
      ((R : ℂ) • (GradedWalls.domainLink+GradedWalls.domainLinkᴴ) +
        (delta : ℂ) • VacuumSplit.beta8) *ᵥ psi =
        ((R*DetuningGap.lightGap (delta/R) : ℝ) : ℂ) • psi := by
  obtain ⟨psi, hn, he⟩ := GradedWalls.light_eigenvalue (delta/R)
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

end PMKAutomaton.WallBridge
