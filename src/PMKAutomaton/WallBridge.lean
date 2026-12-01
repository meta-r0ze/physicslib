import PMKAutomaton.SpinRootFamily
import PMAction.WallExchange
import PMAction.WallRest

/-!
# Projector links, the domain-wall generator, and the remaining stabilizer test

PMAction.WallRest owns the generic local-link and scaled-Hamiltonian algebra.
This module supplies the E8 root-stabilizer test and orbit-rate bridge.

Root-link admission now requires Pi = c*c-adjoint+c-adjoint*c to be a
projector. The completed rotation fixes 1-Pi. The directed domain-wall link
A has Pi = diag(Pminus,Pplus), rank four, and is locally admitted. Full
normalization is only a special case; the earlier normalized-member
counterexample below still applies to that particular member.

The graded action sends A to A-adjoint for odd grade and fixes A for even
grade. This is a two-element transport orbit, not a directed coefficient
Family on the current E8 roots: generator 6 is odd and fixes all three
orbit seeds. Covariance there would require A=A-adjoint, which is false.
Transport extends this obstruction to every root coefficient, not just
the chosen seeds. Thus projector admission alone does not make A a
root-family member. No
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
open Matrix PMAction ConcreteFermion SpinRootFamily WallRest

/-- The three orbit rates only weight one common generator in this member. -/
theorem constant_rest (a : Fin 3 → ℝ) (t : ℝ) :
    symbol wallFamily (fun _ => 1) (fun _ => by simp)
      (fun r => a (AlignedRootWalk.rootKind r)) (fun _ => 1) t =
      LocalUnitary.rotation wallInvolution ((6*a 0+6*a 1+12*a 2)*t) := by
  rw [wall_rest, rate_sum]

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

/-- The actual graded transport shape is a two-element orbit {A,A-adjoint}.
This is not a constant covariant directed coefficient on the existing roots. -/
theorem directed_conjugation (p : AlignedSpinLift.PositiveCover) :
    conjugate p WallRest.domainLink =
      if AlignedSpinLift.chiralityGrade p then WallRest.domainLinkᴴ else WallRest.domainLink := by
  have hu := AlignedSpinLift.chiralityGrade_spec p
  have hp : p.val.2.val*DomainWallSpectrum.plus gamma =
      (if AlignedSpinLift.chiralityGrade p then DomainWallSpectrum.minus gamma else DomainWallSpectrum.plus gamma)*p.val.2.val := by
    cases h : AlignedSpinLift.chiralityGrade p <;>
      simp [AlignedSpinLift.HasGrade, h, PMAction.WallRest.gradeSign] at hu <;>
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
  change PMAction.WallRest.gradedMatrix (AlignedSpinLift.chiralityGrade p) p.val.2.val *
    WallRest.domainLink * (PMAction.WallRest.gradedMatrix (AlignedSpinLift.chiralityGrade p) p.val.2.val)ᴴ = _
  cases h : AlignedSpinLift.chiralityGrade p <;> simp [h] at hh <;>
    simp [PMAction.WallRest.gradedMatrix, WallRest.domainLink, fromBlocks_conjTranspose,
      fromBlocks_multiply, ← Matrix.mul_assoc, hh, Matrix.mul_assoc, hr,
      WallRest.hop_pair_admissible.2.1]

/-- The existing odd generator fixes every chosen root-orbit seed. -/
theorem odd_seed_stabilizer : ∀ i : Fin 3,
    AlignedSpinLift.generatorCover 6 • AlignedRootWalk.seed i = AlignedRootWalk.seed i := by
  change ∀ i : Fin 3, AlignedRootWalk.rootAction (ClockSymmetry.positiveGenerator 6)
    (AlignedRootWalk.seed i) = AlignedRootWalk.seed i
  decide +kernel

/-- Relaxing normalization does NOT make A a member of the current covariant
root family: its odd seed stabilizer would equate A and its adjoint. -/
theorem directed_not_root_seed (F : Family) (i : Fin 3) :
    F.link (AlignedRootWalk.seed i) ≠ WallRest.domainLink := by
  intro he
  have hc := F.covariant (AlignedSpinLift.generatorCover 6) (AlignedRootWalk.seed i)
  rw [odd_seed_stabilizer, he, directed_conjugation, AlignedSpinLift.generator_grade] at hc
  exact directed_ne_adjoint hc

/-- The adjoint direction has the same seed-stabilizer obstruction. -/
theorem directed_adjoint_not_root_seed (F : Family) (i : Fin 3) :
    F.link (AlignedRootWalk.seed i) ≠ WallRest.domainLinkᴴ := by
  intro he
  have hc := F.covariant (AlignedSpinLift.generatorCover 6) (AlignedRootWalk.seed i)
  rw [odd_seed_stabilizer, he, conjugate_adjoint, directed_conjugation,
    AlignedSpinLift.generator_grade] at hc
  apply directed_ne_adjoint
  simpa [AlignedSpinLift.generatorGrade] using hc.symm

/-- Transport of the three seeds cannot produce A at any root. -/
theorem directed_not_root_member (F : Family) (r : Root) : F.link r ≠ WallRest.domainLink := by
  intro he
  have hc := F.covariant (transporter r) (AlignedRootWalk.seed (AlignedRootWalk.rootKind r))
  rw [transporter_spec, he] at hc
  have hs := congrArg (conjugate (transporter r)⁻¹) hc
  rw [← conjugate_comp, inv_mul_cancel, conjugate_one, directed_conjugation] at hs
  cases h : AlignedSpinLift.chiralityGrade (transporter r)⁻¹
  · simp only [h, Bool.false_eq_true, ite_false] at hs
    exact directed_not_root_seed F _ hs.symm
  · simp only [h, ite_true] at hs
    exact directed_adjoint_not_root_seed F _ hs.symm

end PMKAutomaton.WallBridge
