import ParticleSubstrate.WallBridge

/-!
# Within-wall root links: the kinetic placement obstruction

The requested identical wall blocks are fromBlocks L 0 0 L, with L
preserving gamma chirality. The E8 seed stabilizers force every such
covariant nilpotent coefficient to be zero. The proof uses covariance,
chirality preservation and nilpotence; it does not use the support-projector field. Projector relaxation therefore
does not remove the obstruction.

This is a Nielsen–Ninomiya-type obstruction for this precise covariant,
chirality-preserving nilpotent ansatz, not the general no-go theorem. The
lattice answer is a Wilson-type link, already defined in E8Action:
LocalUnitary.coefficient j = (beta + i alpha j)/2. That coefficient does
not preserve gamma chirality; ParticleSubstrate must import it rather than redefine it.

For the forward/backward seeds, generators 6 and 0 suffice. For the silent
seed, generators 6 and 1 suffice. Their certified spin products fix a
normal commutant inside each gamma block. A normal nilpotent matrix is
zero. Existing seed transport then gives zero at every root.

The zero Family is explicitly constructed and satisfies the literal
within-wall, nilpotence and projector equations. Its Fourier/kinetic sum
vanishes at every momentum and every orbit rate, not only at rest when
a0=a1. Thus its cancellation supplies no moving kinetic model. No
nonzero family of the requested form exists in the current representation.

This is the stop condition for the proposed physical construction. The
on-site exponential, nontrivial kinetic dispersion, cyclic generation
identification and Economy zero-mode labels are not derived here. In
particular no reference-background or charged-lepton identification is
inferred. The existing E8Action mass results remain conditional on their
own Hamiltonian/flavor inputs. Excluding one directed root hop does not
by itself prove a unique on-site physical placement.
-/
noncomputable section
namespace ParticleSubstrate.CoinWall
open Matrix E8Action ConcreteFermion SpinRootFamily AlignedSpinLift
open scoped Kronecker ComplexOrder

/-- Pointwise within-wall placement, with gamma chirality preservation stated separately. -/
def WithinWalls (F : Family) (L : Root → Spin) : Prop :=
  ∀ r, F.link r = fromBlocks (L r) 0 0 (L r) ∧ L r*gamma=gamma*L r

private def seedTurn (i : Fin 3) : Spin :=
  if i=2 then alpha 0*alpha 1-alpha 0*alpha 2 else 1-alpha 0*alpha 1

set_option maxHeartbeats 4000000 in
private theorem pair_scaled (i : Fin 3) :
    (Real.sqrt 2 : ℂ) • (generatorMatrix 6*generatorMatrix (if i=2 then 1 else 0)) = seedTurn i := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2))
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [seedTurn, generatorMatrix, normal, PinAction.reflection, PinAction.spatial,
      beta, gamma, alpha, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_four] <;> field_simp [hs] <;> ring

private theorem normal_nil_zero (L : Spin) (h0 : L*L=0) (hn : L*Lᴴ=Lᴴ*L) : L=0 := by
  have hh : (Lᴴ*L)*(Lᴴ*L)=0 := by
    calc
      _ = Lᴴ*(L*Lᴴ)*L := by noncomm_ring
      _ = Lᴴ*(Lᴴ*L)*L := by rw [hn]
      _ = (L*L)ᴴ*(L*L) := by rw [conjTranspose_mul]; noncomm_ring
      _ = 0 := by rw [h0]; simp
  have hz : Lᴴ*L=0 := Matrix.conjTranspose_mul_self_eq_zero.mp (by simpa using hh)
  exact Matrix.conjTranspose_mul_self_eq_zero.mp hz

private theorem chiral_cross_zero (L : Spin) (hg : L*gamma=gamma*L) :
    ∀ i j : Fin 4, (i.val < 2 ∧ 2 ≤ j.val) ∨ (2 ≤ i.val ∧ j.val < 2) → L i j=0 := by
  intro i j h
  have he := congrArg (fun A : Spin => A i j) hg
  fin_cases i <;> fin_cases j <;> norm_num at h
  all_goals
    norm_num [gamma, Matrix.mul_apply, Fin.sum_univ_four] at he
    first
    | exact (show ∀ z : ℂ, -z=z → z=0 from fun z h => by linear_combination (-1/2 : ℂ)*h) _ he
    | exact (show ∀ z : ℂ, z= -z → z=0 from fun z h => by linear_combination (1/2 : ℂ)*h) _ he

/-- The two possible little-group commutants are normal inside each chiral block. -/
private theorem chiral_commutant_normal (L : Spin) (i : Fin 3)
    (hg : L*gamma=gamma*L) (hq : L*seedTurn i=seedTurn i*L) : L*Lᴴ=Lᴴ*L := by
  have hx := chiral_cross_zero L hg
  fin_cases i
  all_goals
    have h01 := congrArg (fun A : Spin => A 0 1) hq
    have h10 := congrArg (fun A : Spin => A 1 0) hq
    have h23 := congrArg (fun A : Spin => A 2 3) hq
    have h32 := congrArg (fun A : Spin => A 3 2) hq
    have h00 := congrArg (fun A : Spin => A 0 0) hq
    have h22 := congrArg (fun A : Spin => A 2 2) hq
    norm_num [seedTurn, alpha, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four] at h01 h10 h23 h32 h00 h22
  case «0» =>
    have hz01 : L 0 1=0 := by
      have hi : Complex.I*L 0 1=0 := by
        linear_combination (1/2 : ℂ)*h01
      exact (mul_eq_zero.mp hi).resolve_left Complex.I_ne_zero
    have hz10 : L 1 0=0 := by
      have hi : Complex.I*L 1 0=0 := by
        first | linear_combination (1/2 : ℂ)*h10 | linear_combination (-1/2 : ℂ)*h10
      exact (mul_eq_zero.mp hi).resolve_left Complex.I_ne_zero
    have hz23 : L 2 3=0 := by
      have hi : Complex.I*L 2 3=0 := by
        linear_combination (1/2 : ℂ)*h23
      exact (mul_eq_zero.mp hi).resolve_left Complex.I_ne_zero
    have hz32 : L 3 2=0 := by
      have hi : Complex.I*L 3 2=0 := by
        first | linear_combination (1/2 : ℂ)*h32 | linear_combination (-1/2 : ℂ)*h32
      exact (mul_eq_zero.mp hi).resolve_left Complex.I_ne_zero
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_four,
        hx 0 2 (by decide), hx 0 3 (by decide), hx 1 2 (by decide), hx 1 3 (by decide),
        hx 2 0 (by decide), hx 2 1 (by decide), hx 3 0 (by decide), hx 3 1 (by decide),
        hz01,hz10,hz23,hz32,mul_comm]
  case «1» =>
    have hz01 : L 0 1=0 := by
      have hi : Complex.I*L 0 1=0 := by
        linear_combination (1/2 : ℂ)*h01
      exact (mul_eq_zero.mp hi).resolve_left Complex.I_ne_zero
    have hz10 : L 1 0=0 := by
      have hi : Complex.I*L 1 0=0 := by
        first | linear_combination (1/2 : ℂ)*h10 | linear_combination (-1/2 : ℂ)*h10
      exact (mul_eq_zero.mp hi).resolve_left Complex.I_ne_zero
    have hz23 : L 2 3=0 := by
      have hi : Complex.I*L 2 3=0 := by
        linear_combination (1/2 : ℂ)*h23
      exact (mul_eq_zero.mp hi).resolve_left Complex.I_ne_zero
    have hz32 : L 3 2=0 := by
      have hi : Complex.I*L 3 2=0 := by
        first | linear_combination (1/2 : ℂ)*h32 | linear_combination (-1/2 : ℂ)*h32
      exact (mul_eq_zero.mp hi).resolve_left Complex.I_ne_zero
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_four,
        hx 0 2 (by decide), hx 0 3 (by decide), hx 1 2 (by decide), hx 1 3 (by decide),
        hx 2 0 (by decide), hx 2 1 (by decide), hx 3 0 (by decide), hx 3 1 (by decide),
        hz01,hz10,hz23,hz32,mul_comm]
  case «2» =>
    have hz10 : L 1 0 = -L 0 1 := by first | linear_combination h00 | linear_combination -h00
    have hz11 : L 1 1 = L 0 0-2*Complex.I*L 0 1 := by linear_combination -h01
    have hz32 : L 3 2 = -L 2 3 := by first | linear_combination h22 | linear_combination -h22
    have hz33 : L 3 3 = L 2 2-2*Complex.I*L 2 3 := by linear_combination -h23
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_four,
        hx 0 2 (by decide), hx 0 3 (by decide), hx 1 2 (by decide), hx 1 3 (by decide),
        hx 2 0 (by decide), hx 2 1 (by decide), hx 3 0 (by decide), hx 3 1 (by decide),
        hz10,hz11,hz32,hz33,map_sub,map_mul,map_neg,map_ofNat,RCLike.star_def,Complex.conj_I] <;> ring

private theorem chiral_nil_commutant_zero (L : Spin) (i : Fin 3)
    (hg : L*gamma=gamma*L) (hq : L*seedTurn i=seedTurn i*L) (hn : L*L=0) : L=0 :=
  normal_nil_zero L hn (chiral_commutant_normal L i hg hq)

/-- A second certified odd seed stabilizer, paired with generator 6. -/
private theorem second_seed_stabilizer : ∀ i : Fin 3,
    AlignedSpinLift.generatorCover (if i=2 then 1 else 0) • AlignedRootWalk.seed i =
      AlignedRootWalk.seed i := by
  change ∀ i : Fin 3, AlignedRootWalk.rootAction
    (ClockSymmetry.positiveGenerator (if i=2 then 1 else 0)) (AlignedRootWalk.seed i) =
      AlignedRootWalk.seed i
  decide +kernel

private theorem diagonal_seed_commutes (F : Family) (L : Root → Spin) (hw : WithinWalls F L)
    (i : Fin 3) (g : Fin 7)
    (hfix : AlignedSpinLift.generatorCover g • AlignedRootWalk.seed i=AlignedRootWalk.seed i) :
    L (AlignedRootWalk.seed i)*AlignedSpinLift.generatorMatrix g =
      AlignedSpinLift.generatorMatrix g*L (AlignedRootWalk.seed i) := by
  let p := AlignedSpinLift.generatorCover g
  have hc := F.covariant p (AlignedRootWalk.seed i)
  rw [hfix, (hw _).1] at hc
  have hu : (AlignedSpinLift.representation p).valᴴ*(AlignedSpinLift.representation p).val=1 :=
    (AlignedSpinLift.representation p).property.1
  have he := congrArg (fun A : Mat => A*(AlignedSpinLift.representation p).val) hc
  simp only [conjugate, Matrix.mul_assoc, hu, mul_one] at he
  change fromBlocks (L (AlignedRootWalk.seed i)) 0 0 (L (AlignedRootWalk.seed i)) *
      WallRest.gradedMatrix (AlignedSpinLift.chiralityGrade p) (AlignedSpinLift.generatorMatrix g) =
    WallRest.gradedMatrix (AlignedSpinLift.chiralityGrade p) (AlignedSpinLift.generatorMatrix g) *
      fromBlocks (L (AlignedRootWalk.seed i)) 0 0 (L (AlignedRootWalk.seed i)) at he
  cases h : AlignedSpinLift.chiralityGrade p
  · simpa [WallRest.gradedMatrix, h, fromBlocks_multiply] using congrArg Matrix.toBlocks₁₁ he
  · simpa [WallRest.gradedMatrix, h, fromBlocks_multiply] using congrArg Matrix.toBlocks₁₂ he

/-- The actual little-group stabilizers force every identical, chirality-preserving
within-wall nilpotent root coefficient to vanish. Projector relaxation does not avoid this. -/
theorem within_walls_only_zero (F : Family) (L : Root → Spin) (hw : WithinWalls F L) :
    ∀ r, F.link r=0 := by
  have hz : ∀ i : Fin 3, L (AlignedRootWalk.seed i)=0 := by
    intro i
    have h6 := diagonal_seed_commutes F L hw i 6 (WallBridge.odd_seed_stabilizer i)
    have hg := diagonal_seed_commutes F L hw i (if i=2 then 1 else 0) (second_seed_stabilizer i)
    have hp : L (AlignedRootWalk.seed i)*
        (AlignedSpinLift.generatorMatrix 6*AlignedSpinLift.generatorMatrix (if i=2 then 1 else 0)) =
      (AlignedSpinLift.generatorMatrix 6*AlignedSpinLift.generatorMatrix (if i=2 then 1 else 0))*
        L (AlignedRootWalk.seed i) := by
      rw [← Matrix.mul_assoc, h6, Matrix.mul_assoc, hg, ← Matrix.mul_assoc]
    have hq : L (AlignedRootWalk.seed i)*seedTurn i=seedTurn i*L (AlignedRootWalk.seed i) := by
      rw [← pair_scaled]
      simpa only [Matrix.mul_smul, Matrix.smul_mul] using
        congrArg (fun A : Spin => (Real.sqrt 2 : ℂ) • A) hp
    have hn := F.nilpotent (AlignedRootWalk.seed i)
    rw [(hw _).1] at hn
    have hn' : L (AlignedRootWalk.seed i)*L (AlignedRootWalk.seed i)=0 := by
      ext a b
      have he := congrArg (fun A : Mat => A (.inl a) (.inl b)) hn
      simpa [fromBlocks_multiply] using he
    exact chiral_nil_commutant_zero _ i (hw _).2 hq hn'
  have hseed : ∀ i : Fin 3, F.link (AlignedRootWalk.seed i)=0 := by
    intro i
    rw [(hw _).1, hz i]
    ext (a|a) (b|b) <;> rfl
  intro r
  have h := F.covariant (transporter r) (AlignedRootWalk.seed (AlignedRootWalk.rootKind r))
  rw [transporter_spec, hseed, conjugate_zero] at h
  exact h

/-- The proposed moving within-wall family has no nonzero coefficient. -/
theorem no_nonzero_within_walls :
    ¬ ∃ (F : Family) (L : Root → Spin), WithinWalls F L ∧ ∃ r, F.link r ≠ 0 := by
  rintro ⟨F,L,hw,r,hr⟩
  exact hr (within_walls_only_zero F L hw r)

/-- The relaxed link law admits the zero family. This is not a moving kinetic model. -/
def zeroFamily : Family where
  link _ := 0
  covariant _ _ := by simp [conjugate]
  nilpotent _ := by simp
  support_projector _ := by simp [RootLinkSymbol.support]

theorem zero_within_walls : WithinWalls zeroFamily (fun _ => 0) := by
  intro r
  constructor
  · ext (i|i) (j|j) <;> rfl
  · simp

/-- Every root-symbol sum vanishes, at all momenta and all rates.
In particular this includes rest phases and the a0=a1 reversal subspace. -/
theorem root_symbol_sum_zero (F : Family) (L : Root → Spin) (hw : WithinWalls F L)
    (rate : Root → ℝ) (phase : Root → ℂ) :
    (AlignedRootWalk.order.map fun r => (rate r : ℂ) •
      RootLinkSymbol.matrix (F.link r) (phase r)).sum = 0 := by
  simp [RootLinkSymbol.matrix, within_walls_only_zero F L hw]

/-- Exact factor statement, stronger than cancellation of the first-order rest sum.
Every completed root factor is identity, so the ordered symbol is the supplied coin. -/
theorem symbol_is_onsite (F : Family) (L : Root → Spin) (hw : WithinWalls F L)
    (phase : Root → ℂ) (hp : ∀ r, phase r*star (phase r)=1)
    (rate : Root → ℝ) (coin : ℝ → Mat) (t : ℝ) :
    symbol F phase hp rate coin t = coin t := by
  simp [symbol, RootLinkSymbol.symbol, AlignedWalk.tick, AlignedWalk.word,
    AlignedWalk.rotate, RootLinkSymbol.hop, RootLinkSymbol.matrix,
    within_walls_only_zero F L hw, ConfinedCarrier.axisStep]

/-- The full finite walk has no spatial transport either: only the on-site matrix remains. -/
theorem walk_is_onsite (F : Family) (L : Root → Spin) (hw : WithinWalls F L)
    (q : ℕ) [NeZero q] (rate : Root → ℝ) (coin : ℝ → Mat) (t : ℝ) :
    walk F q rate coin t = (1 : Matrix (AlignedRootWalk.Site q) _ ℂ) ⊗ₖ coin t := by
  simp [walk, AlignedRootWalk.walk, AlignedRootWalk.hop, RootLinkSymbol.periodicHop,
    AlignedWalk.tick, AlignedWalk.word, AlignedWalk.rotate, RootLinkSymbol.hop,
    RootLinkSymbol.matrix, within_walls_only_zero F L hw, ConfinedCarrier.axisStep]

end ParticleSubstrate.CoinWall
