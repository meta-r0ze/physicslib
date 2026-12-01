import PMKAutomaton.SpinRootFamily
import PMAction.WallSeesaw
import PMAction.WallDispersion

/-!
# Chirality-graded outer walls

Generators 0,1,2,6 of Gplus flip gamma chirality; generators 3,4,5 act as
identity on this spin factor. Pin reversal also flips gamma. Every element
of PositiveCover has one unique chirality grade, unchanged by a scalar unit
phase. The grade is a homomorphism. gradedDoubled exchanges the outer walls
for odd grade and otherwise uses the old diagonal action. It is a genuine
unitary representation of the existing cover.

The new action preserves wall-sign times chirality and is covariant for the
existing domain-wall Hamiltonian. K must transform with its spin action;
at K=0 this is invariance at every detuning. Generic block covariance needs
only the displayed intertwining relations, so it also holds with all the
Clifford hypotheses of DomainWallSpectrum.hamiltonian_square. The old
diagonal doubling fails for generator 6 already at zero momentum and zero
detuning. The old modules are deliberately left unchanged.

Under graded conjugation wallLink is exchanged with its adjoint by odd
elements. Thus its old constant family is not covariant. The four-spinor
hop/back pair is nilpotent and normalized, but a single directed hop on
the eight outer-wall components is only normalized to diag(Pminus,Pplus),
not to identity. It is not an admitted eight-component directed link.
Admissible graded families still have three root-orbit seeds, with graded
stabilizer constraints and the original nilpotence and normalization laws.
canonicalFamily exhibits a different, normalized constant member; it does
not select a physical link, kinetic law or scalar vertex.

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

/-- Scalar sign of a chirality grade. -/
def gradeSign (b : Bool) : ℂ := if b then -1 else 1

def HasGrade (b : Bool) (U : Spin) : Prop := U*gamma = gradeSign b • (gamma*U)

theorem sign_xor (b c : Bool) : gradeSign (Bool.xor b c) = gradeSign c*gradeSign b := by
  cases b <;> cases c <;> norm_num [gradeSign]

theorem reflection_chirality (v : Fin 3 → ℝ) :
    PinAction.reflection v * gamma = -(gamma*PinAction.reflection v) := by
  have hs : PinAction.spatial v*gamma = gamma*PinAction.spatial v := by
    simp only [PinAction.spatial, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, alpha_gamma]
  have hgb : gamma*beta = -(beta*gamma) := by rw [beta_gamma]; simp
  unfold PinAction.reflection
  calc
    _ = beta*(gamma*(PinAction.spatial v*gamma)) := by noncomm_ring
    _ = beta*((gamma*gamma)*PinAction.spatial v) := by rw [hs, Matrix.mul_assoc]
    _ = beta*PinAction.spatial v := by rw [gamma_square, one_mul]
    _ = -((-(beta*gamma))*gamma*PinAction.spatial v) := by
      simp [neg_mul, Matrix.mul_assoc, gamma_square]
    _ = _ := by rw [← hgb]; noncomm_ring

theorem reversal_chirality : PinAction.reversal*gamma = -(gamma*PinAction.reversal) := by
  have hgb : gamma*beta = -(beta*gamma) := by rw [beta_gamma]; simp
  simp [PinAction.reversal, ← Matrix.mul_assoc, hgb]

/-- Only the four generators acting by a spacetime reflection have odd grade. -/
def generatorGrade (g : Fin 7) : Bool := decide (g.val < 3 ∨ g = 6)

theorem generator_chirality (g : Fin 7) :
    (g.val < 3 ∨ g = 6 → generatorMatrix g*gamma = -(gamma*generatorMatrix g)) ∧
    (¬(g.val < 3 ∨ g = 6) → generatorMatrix g = 1) := by
  constructor
  · intro h
    simp only [generatorMatrix, h, ite_true]
    exact reflection_chirality _
  · intro h
    simp [generatorMatrix, h]

theorem generator_hasGrade (g : Fin 7) : HasGrade (generatorGrade g) (generatorMatrix g) := by
  by_cases h : g.val < 3 ∨ g = 6
  · simpa [HasGrade, generatorGrade, h, gradeSign] using (generator_chirality g).1 h
  · simp [HasGrade, generatorGrade, h, gradeSign, (generator_chirality g).2 h]

theorem hasGrade_one : HasGrade false (1 : Spin) := by simp [HasGrade, gradeSign]

theorem hasGrade_mul {b c : Bool} {U V : Spin} (hu : HasGrade b U) (hv : HasGrade c V) :
    HasGrade (Bool.xor b c) (U*V) := by
  unfold HasGrade at *
  calc
    (U*V)*gamma = U*(V*gamma) := Matrix.mul_assoc _ _ _
    _ = gradeSign c • ((U*gamma)*V) := by rw [hv, Matrix.mul_smul, ← Matrix.mul_assoc]
    _ = (gradeSign c*gradeSign b) • (gamma*(U*V)) := by
      rw [hu, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    _ = _ := by rw [sign_xor]

theorem hasGrade_smul {b : Bool} {U : Spin} (h : HasGrade b U) (z : ℂ) : HasGrade b (z • U) := by
  unfold HasGrade at h ⊢
  simp only [Matrix.smul_mul, Matrix.mul_smul, h, smul_comm z (gradeSign b)]

/-- Grade is unique on unitaries, so a projective phase cannot change it. -/
theorem grade_unique (U : unitary Spin) {b c : Bool} (hb : HasGrade b U.val) (hc : HasGrade c U.val) : b = c := by
  have he := congrArg (fun A : Spin => A*U.valᴴ) (hb.symm.trans hc)
  have hu : U.val*U.valᴴ = 1 := U.property.2
  simp only [Matrix.smul_mul, Matrix.mul_assoc, hu, mul_one] at he
  have hs : gradeSign b = gradeSign c := by
    have ht := congrArg (fun A : Spin => A 0 0) he
    simpa [gamma] using ht
  cases b <;> cases c <;> first | rfl | norm_num [gradeSign] at hs

theorem phase_does_not_change_grade (U V : unitary Spin) (z : ℂ) (hz : U.val = z • V.val)
    {b c : Bool} (hu : HasGrade b U.val) (hv : HasGrade c V.val) : b = c := by
  apply grade_unique U hu
  rw [hz]
  exact hasGrade_smul hv z

def wordGrade : List (Fin 7) → Bool
  | [] => false
  | g::gs => Bool.xor (generatorGrade g) (wordGrade gs)

theorem word_hasGrade (gs : List (Fin 7)) : HasGrade (wordGrade gs) (wordMatrix gs) := by
  induction gs with
  | nil => exact hasGrade_one
  | cons g gs ih => exact hasGrade_mul (generator_hasGrade g) ih

private theorem cover_word_phase (p : PositiveCover) :
    ∃ gs : List (Fin 7), ∃ z : ℂ, z*star z = 1 ∧ p.val.2.val = z • wordMatrix gs := by
  obtain ⟨gs, hg⟩ := positive_generators_exhaustive p.val.1
  have hw : Implements (includePositive p.val.1) (wordMatrix gs) := by
    rw [← hg]
    exact word_implements gs
  obtain ⟨z, hz, he⟩ := implementer_phase p.val.2 ⟨wordMatrix gs, word_unitary gs⟩ p.property hw
  exact ⟨gs, z, hz, he⟩

theorem cover_hasGrade (p : PositiveCover) : ∃ b, HasGrade b p.val.2.val := by
  obtain ⟨gs, z, _, he⟩ := cover_word_phase p
  refine ⟨wordGrade gs, ?_⟩
  rw [he]
  exact hasGrade_smul (word_hasGrade gs) z

def chiralityGrade (p : PositiveCover) : Bool := Classical.choose (cover_hasGrade p)

theorem chiralityGrade_spec (p : PositiveCover) : HasGrade (chiralityGrade p) p.val.2.val :=
  Classical.choose_spec (cover_hasGrade p)

theorem chiralityGrade_one : chiralityGrade 1 = false :=
  grade_unique (1 : unitary Spin) (chiralityGrade_spec 1) hasGrade_one

theorem chiralityGrade_mul (p q : PositiveCover) :
    chiralityGrade (p*q) = Bool.xor (chiralityGrade p) (chiralityGrade q) :=
  grade_unique (p*q).val.2 (chiralityGrade_spec (p*q))
    (hasGrade_mul (chiralityGrade_spec p) (chiralityGrade_spec q))

/-- The same grade as a bundled homomorphism to the multiplicative form of Z/2. -/
def gradeHom : PositiveCover →* Multiplicative (ZMod 2) where
  toFun p := Multiplicative.ofAdd (if chiralityGrade p then 1 else 0)
  map_one' := by simp [chiralityGrade_one]
  map_mul' p q := by
    change Multiplicative.ofAdd (if chiralityGrade (p*q) then (1 : ZMod 2) else 0) =
      Multiplicative.ofAdd ((if chiralityGrade p then 1 else 0)+(if chiralityGrade q then 1 else 0))
    rw [chiralityGrade_mul]
    cases chiralityGrade p <;> cases chiralityGrade q <;> decide +kernel

/-- Explicit generator in the existing cover, with the displayed spin implementer. -/
def generatorCover (g : Fin 7) : PositiveCover :=
  ⟨(positiveGenerator g, ⟨generatorMatrix g, generator_unitary g⟩), generator_implements g⟩

theorem generator_grade (g : Fin 7) : chiralityGrade (generatorCover g) = generatorGrade g :=
  grade_unique (generatorCover g).val.2 (chiralityGrade_spec _) (generator_hasGrade g)

private theorem generator_beta (g : Fin 7) : generatorMatrix g*beta = beta*generatorMatrix g := by
  unfold generatorMatrix
  split_ifs
  · exact PinAction.fixes_beta _
  · simp

private theorem word_beta (gs : List (Fin 7)) : wordMatrix gs*beta = beta*wordMatrix gs := by
  induction gs with
  | nil => simp [wordMatrix]
  | cons g gs ih =>
    change (generatorMatrix g*wordMatrix gs)*beta = beta*(generatorMatrix g*wordMatrix gs)
    rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, generator_beta, Matrix.mul_assoc]

theorem cover_fixes_beta (p : PositiveCover) : p.val.2.val*beta = beta*p.val.2.val := by
  obtain ⟨gs, z, _, he⟩ := cover_word_phase p
  rw [he]
  simp only [Matrix.smul_mul, Matrix.mul_smul, word_beta]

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

/-- A genuine unitary representation of PositiveCover, not just a projective section. -/
def gradedDoubled : PositiveCover →* unitary (Matrix Sites Sites ℂ) where
  toFun p := gradedUnitary (chiralityGrade p) p.val.2
  map_one' := by
    apply Subtype.ext
    simp [gradedUnitary, gradedMatrix, chiralityGrade_one, fromBlocks_one]
  map_mul' p q := by
    apply Subtype.ext
    change gradedMatrix (chiralityGrade (p*q)) (p.val.2.val*q.val.2.val) =
      gradedMatrix (chiralityGrade p) p.val.2.val*gradedMatrix (chiralityGrade q) q.val.2.val
    rw [chiralityGrade_mul]
    cases chiralityGrade p <;> cases chiralityGrade q <;> simp [gradedMatrix, fromBlocks_multiply]

/-- Outer-wall sign times spinor chirality. It is not either factor alone. -/
def locking : Matrix Sites Sites ℂ := fromBlocks gamma 0 0 (-gamma)

theorem graded_preserves_locking (p : PositiveCover) :
    (gradedDoubled p).val*locking = locking*(gradedDoubled p).val := by
  have hu := chiralityGrade_spec p
  change gradedMatrix (chiralityGrade p) p.val.2.val*locking =
    locking*gradedMatrix (chiralityGrade p) p.val.2.val
  cases h : chiralityGrade p <;> simp [HasGrade, h, gradeSign] at hu <;>
    simp [gradedMatrix, locking, fromBlocks_multiply, hu]

theorem doubled_odd_flips_locking (p : PositiveCover) (hp : chiralityGrade p = true) :
    (doubled p.val.2).val*locking = -(locking*(doubled p.val.2).val) := by
  have hu := chiralityGrade_spec p
  simp [HasGrade, hp, gradeSign] at hu
  simp [doubled, locking, fromBlocks_multiply, hu, fromBlocks_neg]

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

set_option maxHeartbeats 2000000 in
/-- The old doubling fails for the displayed reflection generator 6, already at rest. -/
theorem doubled_reflection_fails :
    (doubled ⟨generatorMatrix 6, generator_unitary 6⟩).val * hamiltonian 0 0 ≠
      hamiltonian 0 0 * (doubled ⟨generatorMatrix 6, generator_unitary 6⟩).val := by
  intro h
  have he := congrArg (fun A : Matrix Sites Sites ℂ => A (.inl 0) (.inr 1)) h
  norm_num [doubled, generatorMatrix, normal, PinAction.reflection, PinAction.spatial,
    hamiltonian, DomainWallSpectrum.H, DomainWallSpectrum.momentum, DomainWallSpectrum.hop,
    DomainWallSpectrum.back, DomainWallSpectrum.plus, DomainWallSpectrum.minus,
    beta, gamma, alpha, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
    Fin.sum_univ_three, Fin.sum_univ_four] at he

/-- Conjugation by the new genuine representation. -/
def conjugate (p : PositiveCover) (A : SpinRootFamily.Mat) : SpinRootFamily.Mat :=
  (gradedDoubled p).val*A*(gradedDoubled p).valᴴ

theorem wallLink_conjugation (p : PositiveCover) :
    conjugate p SpinRootFamily.wallLink =
      if chiralityGrade p then SpinRootFamily.wallLinkᴴ else SpinRootFamily.wallLink := by
  have hr : p.val.2.val*p.val.2.valᴴ = 1 := p.val.2.property.2
  change gradedMatrix (chiralityGrade p) p.val.2.val * SpinRootFamily.wallLink *
    (gradedMatrix (chiralityGrade p) p.val.2.val)ᴴ = _
  cases chiralityGrade p <;> simp [gradedMatrix, SpinRootFamily.wallLink,
    fromBlocks_conjTranspose, fromBlocks_multiply, hr]

theorem wallLink_not_covariant :
    conjugate (generatorCover 6) SpinRootFamily.wallLink ≠ SpinRootFamily.wallLink := by
  rw [wallLink_conjugation, generator_grade]
  change SpinRootFamily.wallLinkᴴ ≠ SpinRootFamily.wallLink
  intro h
  have he := congrArg (fun A : Matrix Sites Sites ℂ => A (.inl 0) (.inr 0)) h
  norm_num [SpinRootFamily.wallLink, conjTranspose_apply] at he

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

/-- Same three root orbits; covariance now uses the graded cover action. -/
structure Family where
  link : AlignedRootWalk.Root → SpinRootFamily.Mat
  covariant : ∀ p r, link (p • r) = conjugate p (link r)
  nilpotent : ∀ r, link r*link r = 0
  normalized : ∀ r, link r*(link r)ᴴ + (link r)ᴴ*link r = 1

/-- The seed stabilizers, nilpotence and normalization are retained, with the new action. -/
structure Seeds where
  value : Fin 3 → SpinRootFamily.Mat
  stable : ∀ i p, p • AlignedRootWalk.seed i = AlignedRootWalk.seed i →
    conjugate p (value i) = value i
  nilpotent : ∀ i, value i*value i = 0
  normalized : ∀ i, value i*(value i)ᴴ + (value i)ᴴ*value i = 1

def seedData (F : Family) : Seeds where
  value i := F.link (AlignedRootWalk.seed i)
  stable i p hp := by rw [← F.covariant, hp]
  nilpotent i := F.nilpotent _
  normalized i := F.normalized _

/-- Every admissible family is controlled by three stabilizer-compatible seeds. -/
theorem family_three_seeds (F : Family) (r : AlignedRootWalk.Root) :
    ∃ p : PositiveCover, p • AlignedRootWalk.seed (AlignedRootWalk.rootKind r) = r ∧
      F.link r = conjugate p ((seedData F).value (AlignedRootWalk.rootKind r)) := by
  obtain ⟨g, hg⟩ := AlignedRootWalk.orbit_hit r
  refine ⟨lift g, hg, ?_⟩
  change F.link r = conjugate (lift g) (F.link (AlignedRootWalk.seed (AlignedRootWalk.rootKind r)))
  rw [← F.covariant, lift_action, hg]

/-- A normalized nilpotent constant link DOES exist for the graded action.
Its two directions are correlated with spinor chirality. It is not domainLink. -/
def canonicalLink : SpinRootFamily.Mat :=
  fromBlocks 0 (DomainWallSpectrum.plus gamma) (DomainWallSpectrum.minus gamma) 0

private theorem plus_diag : DomainWallSpectrum.plus gamma = diagonal (![1,1,0,0] : Fin 4 → ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [DomainWallSpectrum.plus, gamma]

private theorem minus_diag : DomainWallSpectrum.minus gamma = diagonal (![0,0,1,1] : Fin 4 → ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [DomainWallSpectrum.minus, gamma]

theorem canonicalLink_nilpotent : canonicalLink*canonicalLink = 0 := by
  simp [canonicalLink, fromBlocks_multiply, plus_diag, minus_diag, -diagonal_mul_diagonal]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> norm_num

theorem canonicalLink_normalized : canonicalLink*canonicalLinkᴴ + canonicalLinkᴴ*canonicalLink = 1 := by
  simp [canonicalLink, fromBlocks_conjTranspose, fromBlocks_multiply, plus_diag, minus_diag, -diagonal_mul_diagonal]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> norm_num

theorem canonicalLink_covariant (p : PositiveCover) : conjugate p canonicalLink = canonicalLink := by
  have hu := chiralityGrade_spec p
  have hp : p.val.2.val*DomainWallSpectrum.plus gamma =
      (if chiralityGrade p then DomainWallSpectrum.minus gamma else DomainWallSpectrum.plus gamma)*p.val.2.val := by
    cases h : chiralityGrade p <;>
      simp [HasGrade, h, gradeSign] at hu <;>
      simp [DomainWallSpectrum.plus, DomainWallSpectrum.minus,
        mul_add, add_mul, smul_add, sub_eq_add_neg, hu]
  have hm : p.val.2.val*DomainWallSpectrum.minus gamma =
      (if chiralityGrade p then DomainWallSpectrum.plus gamma else DomainWallSpectrum.minus gamma)*p.val.2.val := by
    cases h : chiralityGrade p <;>
      simp [HasGrade, h, gradeSign] at hu <;>
      simp [DomainWallSpectrum.plus, DomainWallSpectrum.minus,
        mul_add, add_mul, smul_add, sub_eq_add_neg, hu]
  have hr : p.val.2.val*p.val.2.valᴴ = 1 := p.val.2.property.2
  have he : gradedMatrix (chiralityGrade p) p.val.2.val*canonicalLink =
      canonicalLink*gradedMatrix (chiralityGrade p) p.val.2.val := by
    cases h : chiralityGrade p <;> simp [h] at hp hm <;>
      simp [gradedMatrix, canonicalLink, fromBlocks_multiply, hp, hm]
  change gradedMatrix (chiralityGrade p) p.val.2.val*canonicalLink*
    (gradedMatrix (chiralityGrade p) p.val.2.val)ᴴ = _
  rw [he, Matrix.mul_assoc]
  have hunit : gradedMatrix (chiralityGrade p) p.val.2.val *
      (gradedMatrix (chiralityGrade p) p.val.2.val)ᴴ = 1 := (gradedDoubled p).property.2
  rw [hunit, mul_one]

def canonicalFamily : Family where
  link _ := canonicalLink
  covariant p _ := (canonicalLink_covariant p).symm
  nilpotent _ := canonicalLink_nilpotent
  normalized _ := canonicalLink_normalized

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
