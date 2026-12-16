import ParticleSubstrate.AlignedSpinLift
import E8Action.RootLinkSymbol

/-!
# All covariant projector-supported root links for the constructed spin action

The parameters are three two-wall seed matrices. Each seed commutes with
its actual point stabilizer in the spin cover. Each is nilpotent and its
support c*c-adjoint+c-adjoint*c is a projector. Transport gives all links.
The construction and recovery theorems give the whole family, not a selected
member. There are also three invariant real rotation rates and an on-site
unitary path. No turn rate, occupied sector, vacuum or factor order is selected.

The completed rotation fixes the support complement. Full normalization
is the support=1 corollary, not an admission condition. The whole tick is unitary. Palindromic order gives inverse-time symmetry
when the on-site path has that property. It does not make an arbitrary
fixed order invariant under a permutation of noncommuting factors.
-/
noncomputable section
namespace ParticleSubstrate.SpinRootFamily
open Matrix E8Action.ClockRing E8Action.ClockAlignment ClockSymmetry AlignedSpinLift E8Action
open E8Action.ConcreteFermion E8Action.WallRest
open scoped Kronecker
abbrev Root := AlignedRootWalk.Root
abbrev Mat := Matrix Sites Sites ℂ

def conjugate (p : PositiveCover) (A : Mat) : Mat :=
  (representation p).val*A*(representation p).valᴴ

theorem conjugate_one (A : Mat) : conjugate 1 A=A := by simp [conjugate]

theorem conjugate_comp (p q : PositiveCover) (A : Mat) :
    conjugate (p*q) A=conjugate p (conjugate q A) := by
  unfold conjugate
  rw [map_mul]
  change ((representation p).val*(representation q).val)*A*
    ((representation p).val*(representation q).val)ᴴ=_
  rw [conjTranspose_mul]
  noncomm_ring

theorem conjugate_mul (p : PositiveCover) (A B : Mat) :
    conjugate p (A*B)=conjugate p A*conjugate p B := by
  have h : (representation p).valᴴ*(representation p).val=1 := (representation p).property.1
  simp only [conjugate]
  calc
    _ = ((representation p).val*A)*
      ((representation p).valᴴ*(representation p).val)*(B*(representation p).valᴴ) := by
        rw [h]; noncomm_ring
    _ = _ := by noncomm_ring

theorem conjugate_adjoint (p : PositiveCover) (A : Mat) :
    conjugate p Aᴴ=(conjugate p A)ᴴ := by simp [conjugate,Matrix.mul_assoc]

theorem conjugate_zero (p : PositiveCover) : conjugate p (0 : Mat)=0 := by simp [conjugate]
theorem conjugate_identity (p : PositiveCover) : conjugate p (1 : Mat)=1 := by
  have h : (representation p).val*(representation p).valᴴ=1 := (representation p).property.2
  simpa [conjugate] using h

theorem conjugate_add (p : PositiveCover) (A B : Mat) :
    conjugate p (A+B)=conjugate p A+conjugate p B := by simp [conjugate,mul_add,add_mul]

theorem seed_kind : ∀ i, AlignedRootWalk.rootKind (AlignedRootWalk.seed i)=i := by decide +kernel

def transporter (r : Root) : PositiveCover :=
  lift (Classical.choose (AlignedRootWalk.orbit_hit r))

theorem transporter_spec (r : Root) :
    transporter r • AlignedRootWalk.seed (AlignedRootWalk.rootKind r)=r :=
  Classical.choose_spec (AlignedRootWalk.orbit_hit r)

theorem kind_invariant (p : PositiveCover) (r : Root) :
    AlignedRootWalk.rootKind (p • r)=AlignedRootWalk.rootKind r :=
  AlignedRootWalk.root_kind_invariant p.val.1 r

structure Seeds where
  value : Fin 3 → Mat
  stable : ∀ i p, p • AlignedRootWalk.seed i=AlignedRootWalk.seed i →
    conjugate p (value i)=value i
  nilpotent : ∀ i, value i*value i=0
  support_projector : ∀ i, RootLinkSymbol.support (value i)*RootLinkSymbol.support (value i)=RootLinkSymbol.support (value i)

def realize (C : Seeds) (r : Root) : Mat :=
  conjugate (transporter r) (C.value (AlignedRootWalk.rootKind r))

theorem realize_seed (C : Seeds) (i : Fin 3) : realize C (AlignedRootWalk.seed i)=C.value i := by
  unfold realize
  rw [seed_kind]
  apply C.stable
  have h := transporter_spec (AlignedRootWalk.seed i)
  simpa only [seed_kind] using h

theorem realize_covariant (C : Seeds) (p : PositiveCover) (r : Root) :
    realize C (p • r)=conjugate p (realize C r) := by
  let t := transporter r
  let q := transporter (p • r)
  have ht : t • AlignedRootWalk.seed (AlignedRootWalk.rootKind r)=r := transporter_spec r
  have hq : q • AlignedRootWalk.seed (AlignedRootWalk.rootKind r)=p • r := by
    have h := transporter_spec (p • r)
    simpa only [kind_invariant] using h
  have hfix : (q⁻¹*p*t) • AlignedRootWalk.seed (AlignedRootWalk.rootKind r)=
      AlignedRootWalk.seed (AlignedRootWalk.rootKind r) := by
    rw [mul_smul,mul_smul,ht,← hq,inv_smul_smul]
  have he := congrArg (conjugate q) (C.stable (AlignedRootWalk.rootKind r) (q⁻¹*p*t) hfix)
  rw [← conjugate_comp,show q*(q⁻¹*p*t)=p*t by group,conjugate_comp] at he
  simpa only [realize,kind_invariant] using he.symm

theorem realize_nilpotent (C : Seeds) (r : Root) : realize C r*realize C r=0 := by
  rw [realize,← conjugate_mul,C.nilpotent,conjugate_zero]

theorem realize_support_projector (C : Seeds) (r : Root) :
    RootLinkSymbol.support (realize C r)*RootLinkSymbol.support (realize C r)=
      RootLinkSymbol.support (realize C r) := by
  simp only [RootLinkSymbol.support, realize, ← conjugate_adjoint, ← conjugate_mul, ← conjugate_add]
  change conjugate (transporter r) (RootLinkSymbol.support (C.value (AlignedRootWalk.rootKind r))*
    RootLinkSymbol.support (C.value (AlignedRootWalk.rootKind r))) = _
  rw [C.support_projector]
  rfl

structure Family where
  link : Root → Mat
  covariant : ∀ p r, link (p • r)=conjugate p (link r)
  nilpotent : ∀ r, link r*link r=0
  support_projector : ∀ r, RootLinkSymbol.support (link r)*RootLinkSymbol.support (link r)=RootLinkSymbol.support (link r)

def fromSeeds (C : Seeds) : Family :=
  ⟨realize C,realize_covariant C,realize_nilpotent C,realize_support_projector C⟩

def seedData (F : Family) : Seeds where
  value i := F.link (AlignedRootWalk.seed i)
  stable i p hp := by
    have h := F.covariant p (AlignedRootWalk.seed i)
    rw [hp] at h
    exact h.symm
  nilpotent i := F.nilpotent _
  support_projector i := F.support_projector _

/-- Every covariant link family is obtained from exactly its three stabilizer-invariant seeds. -/
theorem full_family (F : Family) (r : Root) : realize (seedData F) r=F.link r := by
  have h := F.covariant (transporter r) (AlignedRootWalk.seed (AlignedRootWalk.rootKind r))
  rw [transporter_spec] at h
  exact h.symm

theorem seed_parameters_injective (C D : Seeds)
    (h : ∀ r, realize C r=realize D r) : C.value=D.value := by
  funext i
  simpa only [realize_seed] using h (AlignedRootWalk.seed i)

/-- The generic root assembly is now instantiated with the constructed spin coefficient family. -/
def walk (F : Family) (q : ℕ) [NeZero q] (rate : Root → ℝ)
    (coin : ℝ → Mat) (t : ℝ) :=
  AlignedRootWalk.walk q F.link F.nilpotent F.support_projector rate (fun s => (1 : Matrix (AlignedRootWalk.Site q) _ ℂ) ⊗ₖ coin s) t

theorem walk_unitary (F : Family) (q : ℕ) [NeZero q] (rate : Root → ℝ)
    (coin : ℝ → Mat) (hc : ∀ t, coin t ∈ unitary Mat) (t : ℝ) :
    walk F q rate coin t ∈ unitary _ :=
  AlignedRootWalk.walk_unitary q F.link F.nilpotent F.support_projector rate _ (fun s => by
    have hl : (coin s)ᴴ*coin s=1 := (hc s).1
    have hr : coin s*(coin s)ᴴ=1 := (hc s).2
    constructor
    · change ((1 : Matrix (AlignedRootWalk.Site q) _ ℂ) ⊗ₖ coin s)ᴴ*
        ((1 : Matrix (AlignedRootWalk.Site q) _ ℂ) ⊗ₖ coin s)=1
      simp [conjTranspose_kronecker,← mul_kronecker_mul,hl]
    · change ((1 : Matrix (AlignedRootWalk.Site q) _ ℂ) ⊗ₖ coin s)*
        ((1 : Matrix (AlignedRootWalk.Site q) _ ℂ) ⊗ₖ coin s)ᴴ=1
      simp [conjTranspose_kronecker,← mul_kronecker_mul,hr]) t


/-- Momentum is a supplied lattice character; no physical time slice is chosen. -/
def symbol (F : Family) (phase : Root → ℂ) (hp : ∀ r, phase r*star (phase r)=1)
    (rate : Root → ℝ) (coin : ℝ → Mat) (t : ℝ) : Mat :=
  RootLinkSymbol.symbol F.link F.nilpotent F.support_projector phase hp rate AlignedRootWalk.order coin t

theorem symbol_unitary (F : Family) (phase : Root → ℂ) (hp : ∀ r, phase r*star (phase r)=1)
    (rate : Root → ℝ) (coin : ℝ → Mat) (hc : ∀ t, coin t ∈ unitary Mat) (t : ℝ) :
    symbol F phase hp rate coin t ∈ unitary Mat :=
  RootLinkSymbol.symbol_unitary _ _ _ _ _ _ _ _ hc t

theorem symbol_reverse (F : Family) (phase : Root → ℂ) (hp : ∀ r, phase r*star (phase r)=1)
    (rate : Root → ℝ) (coin : ℝ → Mat) (hc : ∀ t, (coin t)ᴴ=coin (-t)) (t : ℝ) :
    (symbol F phase hp rate coin t)ᴴ=symbol F phase hp rate coin (-t) :=
  RootLinkSymbol.symbol_reverse _ _ _ _ _ _ _ _ hc t

/-- The general rest-phase formula is a matrix product, not a universal scalar angle. -/
theorem rest_matrix (F : Family) (rate : Root → ℝ) (coin : ℝ → Mat) (t : ℝ) :
    symbol F (fun _ => 1) (fun _ => by simp) rate coin t=
      (AlignedRootWalk.order.map fun r => AlignedWalk.rotate
        (RootLinkSymbol.hop (F.link r) (F.nilpotent r) (F.support_projector r) 1 (by simp))
        (rate r*(t/2))).prod * coin t *
      (AlignedRootWalk.order.reverse.map fun r => AlignedWalk.rotate
        (RootLinkSymbol.hop (F.link r) (F.nilpotent r) (F.support_projector r) 1 (by simp))
        (rate r*(t/2))).prod :=
  RootLinkSymbol.rest_formula _ _ _ _ _ _ _

/-- Principal phase of a rest eigenvalue relative to a supplied vacuum eigenvalue. -/
theorem rest_phase_bound (z zvac : ℂ) :
    43*AlignedRestPhase.eigenphase (z*star zvac) ≤ E8Substrate.capacityTerm E8Substrate.baseline :=
  AlignedRestPhase.line_phase_bound _

/-- A normalized nilpotent constant link for the canonical graded action.
Its opposite wall transfers select complementary spinor chiralities. -/
def wallLink : Mat :=
  fromBlocks 0 (DomainWallSpectrum.plus gamma) (DomainWallSpectrum.minus gamma) 0

private theorem plus_diag : DomainWallSpectrum.plus gamma = diagonal (![1,1,0,0] : Fin 4 → ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [DomainWallSpectrum.plus, gamma]

private theorem minus_diag : DomainWallSpectrum.minus gamma = diagonal (![0,0,1,1] : Fin 4 → ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [DomainWallSpectrum.minus, gamma]

theorem wallLink_nilpotent : wallLink*wallLink = 0 := by
  simp [wallLink, fromBlocks_multiply, plus_diag, minus_diag, -diagonal_mul_diagonal]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> norm_num

theorem wallLink_normalized : wallLink*wallLinkᴴ + wallLinkᴴ*wallLink = 1 := by
  simp [wallLink, fromBlocks_conjTranspose, fromBlocks_multiply, plus_diag, minus_diag, -diagonal_mul_diagonal]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> norm_num

theorem wallLink_covariant (p : PositiveCover) : conjugate p wallLink = wallLink := by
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
  have he : gradedMatrix (chiralityGrade p) p.val.2.val*wallLink =
      wallLink*gradedMatrix (chiralityGrade p) p.val.2.val := by
    cases h : chiralityGrade p <;> simp [h] at hp hm <;>
      simp [gradedMatrix, wallLink, fromBlocks_multiply, hp, hm]
  change gradedMatrix (chiralityGrade p) p.val.2.val*wallLink*
    (gradedMatrix (chiralityGrade p) p.val.2.val)ᴴ = _
  rw [he, Matrix.mul_assoc]
  have hunit : gradedMatrix (chiralityGrade p) p.val.2.val *
      (gradedMatrix (chiralityGrade p) p.val.2.val)ᴴ = 1 := (gradedDoubled p).property.2
  rw [hunit, mul_one]

def wallFamily : Family where
  link _ := wallLink
  covariant p _ := (wallLink_covariant p).symm
  nilpotent _ := wallLink_nilpotent
  support_projector _ := by unfold RootLinkSymbol.support; rw [wallLink_normalized]; simp

def wallInvolution : Mat := wallLink+wallLinkᴴ

theorem wallInvolution_blocks : wallInvolution = fromBlocks (0 : Spin) 1 1 0 := by
  simp [wallInvolution, wallLink, fromBlocks_conjTranspose, plus_diag, minus_diag]
  ext (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;> norm_num

theorem wallInvolution_square : wallInvolution*wallInvolution=1 := by
  simpa [wallInvolution,RootLinkSymbol.matrix] using
    (RootLinkSymbol.square wallLink wallLink_nilpotent 1 (by simp)).trans wallLink_normalized

/-- The two half-passes at zero momentum have equal rotation angles.
Keep the coin between them until commutation has been proved. -/
theorem wall_rest_coin (rate : Root → ℝ) (coin : ℝ → Mat) (t : ℝ) :
    symbol wallFamily (fun _ => 1) (fun _ => by simp) rate coin t =
      let A := LocalUnitary.rotation wallInvolution ((AlignedRootWalk.order.map rate).sum*(t/2))
      A * coin t * A := by
  have hf (r : Root) (s : ℝ) :
      AlignedWalk.rotate (RootLinkSymbol.hop (wallFamily.link r) (wallFamily.nilpotent r)
        (wallFamily.support_projector r) 1 (by simp)) s = LocalUnitary.rotation wallInvolution s := by
    rw [RootLinkSymbol.factor_normalized _ _ _
      (show RootLinkSymbol.support (wallFamily.link r)=1 from wallLink_normalized)]
    simp [RootLinkSymbol.matrix, wallFamily, wallInvolution]
  rw [rest_matrix]
  simp only [hf]
  change (AlignedRootWalk.order.map fun r => LocalUnitary.rotation wallInvolution
    (rate r*(t/2))).prod * coin t *
    (AlignedRootWalk.order.reverse.map fun r => LocalUnitary.rotation wallInvolution
    (rate r*(t/2))).prod=_
  rw [AlignedRestPhase.rotation_word _ wallInvolution_square,
    AlignedRestPhase.rotation_word _ wallInvolution_square]
  simp only [List.map_reverse,List.sum_reverse]

/-- A concrete rest formula within the family; its real angle is still free. -/
theorem wall_rest (rate : Root → ℝ) (t : ℝ) :
    symbol wallFamily (fun _ => 1) (fun _ => by simp) rate (fun _ => 1) t=
      LocalUnitary.rotation wallInvolution ((AlignedRootWalk.order.map rate).sum*t) := by
  rw [wall_rest_coin]
  dsimp only
  rw [mul_one]
  rw [RotationAlgebra.rotation_add _ wallInvolution_square]
  congr 1
  ring

/-- The invariant angle budget has exactly the existing 6/6/12 multiplicities. -/
theorem orbit_word : AlignedRootWalk.order.map AlignedRootWalk.rootKind=
    List.replicate 6 0 ++ List.replicate 6 1 ++ List.replicate 12 2 := by decide +kernel

theorem rate_sum (a : Fin 3 → ℝ) :
    (AlignedRootWalk.order.map fun r => a (AlignedRootWalk.rootKind r)).sum=
      6*a 0+6*a 1+12*a 2 := by
  have h := congrArg (fun xs : List (Fin 3) => (xs.map a).sum) orbit_word
  simp [List.map_map] at h
  change (AlignedRootWalk.order.map (a ∘ AlignedRootWalk.rootKind)).sum=_
  rw [h]
  ring



/-- An actual normalized, full-clock-covariant eight-component member has one-tick return. -/
theorem wall_zero_rates (phase : Root → ℂ) (hp : ∀ r, phase r*star (phase r)=1) (t : ℝ) :
    symbol wallFamily phase hp (fun _ => 0) (fun _ => 1) t=1 :=
  RootLinkSymbol.symbol_rate_zero _ _ _ _ _ _ _

def wallPlus (v : Fin 4 → ℂ) : Sites → ℂ := Sum.elim v v

theorem wallPlus_eigen (v : Fin 4 → ℂ) : wallInvolution*ᵥwallPlus v=wallPlus v := by
  rw [wallInvolution_blocks]
  simp [wallPlus,fromBlocks_mulVec]

/-- Exact rest eigenphase in the explicit member; no physical vacuum is identified. -/
theorem wall_rest_eigenphase (rate : Root → ℝ) (t : ℝ) (v : Fin 4 → ℂ) :
    symbol wallFamily (fun _ => 1) (fun _ => by simp) rate (fun _ => 1) t*ᵥwallPlus v=
      Complex.exp ((((AlignedRootWalk.order.map rate).sum*t : ℝ) : ℂ)*Complex.I) • wallPlus v := by
  rw [wall_rest]
  simp only [LocalUnitary.rotation,add_mulVec,smul_mulVec,one_mulVec,wallPlus_eigen,
    ← add_smul,Complex.exp_ofReal_mul_I]
  congr 1
  ring

/-- Time reversal is central lattice negation in the certified Gpm generators. -/
theorem negative_roots : ∀ r : Root, -r.val ∈ spacetimeRoots.toFinset := by decide +kernel

def negative (r : Root) : Root := ⟨-r.val,negative_roots r⟩

def reversalMatrix : Mat :=
  (gradedUnitary true ⟨PinAction.reversal,PinAction.reversal_unitary⟩).val

/-- These 24 matrix equations are the extra linear restriction for the Gpm reversal. -/
def ReversalCompatible (F : Family) : Prop :=
  ∀ r, F.link (negative r)=reversalMatrix*F.link r*reversalMatrixᴴ

def wordCover (gs : List (Fin 7)) : PositiveCover :=
  ⟨(wordElement gs,⟨wordMatrix gs,word_unitary gs⟩),word_implements gs⟩

def lineWordRoot (t : Bool) (gs : List (Fin 7)) (r : Root) : Root :=
  if t then negative (wordCover gs • r) else wordCover gs • r

def lineWordMatrix (t : Bool) (gs : List (Fin 7)) : Mat :=
  if t then reversalMatrix*(representation (wordCover gs)).val else (representation (wordCover gs)).val

/-- Covariance under every word of the actual Gpm generators. -/
theorem line_word_covariant (F : Family) (hF : ReversalCompatible F)
    (t : Bool) (gs : List (Fin 7)) (r : Root) :
    F.link (lineWordRoot t gs r)=lineWordMatrix t gs*F.link r*(lineWordMatrix t gs)ᴴ := by
  cases t
  · exact F.covariant (wordCover gs) r
  · simp only [lineWordRoot,lineWordMatrix,ite_true]
    rw [hF,F.covariant]
    simp only [conjugate,conjTranspose_mul,Matrix.mul_assoc]

/-- The words above are the root action of the existing group, not a new symmetry group. -/
theorem line_word_root (t : Bool) (gs : List (Fin 7)) (r : Root) :
    (lineWordRoot t gs r).val=
      (if t then reversingElement*includePositive (wordElement gs)
        else includePositive (wordElement gs)).val.val r.val := by
  cases t
  · rfl
  · change -((wordElement gs).val.val r.val)=
      reversingWeyl.val ((wordElement gs).val.val r.val)
    rw [reversing_neg]

/-- Every Gpm element has a covariant word implementer for a reversal-compatible family. -/
theorem full_clock_covariance (F : Family) (hF : ReversalCompatible F) (w : Gpm) :
    ∃ (t : Bool) (gs : List (Fin 7)),
      w=(if t then reversingElement*includePositive (wordElement gs)
        else includePositive (wordElement gs)) ∧
      ∀ r, F.link (lineWordRoot t gs r)=lineWordMatrix t gs*F.link r*(lineWordMatrix t gs)ᴴ := by
  obtain ⟨t,gs,hw⟩ := line_generators_exhaustive w
  exact ⟨t,gs,hw,line_word_covariant F hF t gs⟩


/-- The word's spin implementer on four components, before the existing wall doubling. -/
def lineSpin (t : Bool) (gs : List (Fin 7)) : unitary Spin :=
  if t then ⟨PinAction.reversal*wordMatrix gs,
    (unitary _).mul_mem PinAction.reversal_unitary (word_unitary gs)⟩
  else ⟨wordMatrix gs,word_unitary gs⟩

theorem lineSpin_implements (t : Bool) (gs : List (Fin 7)) :
    Implements (if t then reversingElement*includePositive (wordElement gs)
      else includePositive (wordElement gs)) (lineSpin t gs).val := by
  cases t
  · exact word_implements gs
  · exact implements_mul reversal_implements (word_implements gs)

/-- Grade of the full-line word, including its possible reversing factor. -/
def lineGrade (t : Bool) (gs : List (Fin 7)) : Bool :=
  Bool.xor t (chiralityGrade (wordCover gs))

theorem lineSpin_graded (t : Bool) (gs : List (Fin 7)) :
    (gradedUnitary (lineGrade t gs) (lineSpin t gs)).val = lineWordMatrix t gs := by
  cases t
  · change gradedMatrix (Bool.xor false (chiralityGrade (wordCover gs))) (wordMatrix gs) =
      gradedMatrix (chiralityGrade (wordCover gs)) (wordMatrix gs)
    cases chiralityGrade (wordCover gs) <;> rfl
  · change gradedMatrix (Bool.xor true (chiralityGrade (wordCover gs)))
        (PinAction.reversal*wordMatrix gs) =
      gradedMatrix true PinAction.reversal *
        gradedMatrix (chiralityGrade (wordCover gs)) (wordMatrix gs)
    cases chiralityGrade (wordCover gs) <;> simp [gradedMatrix, fromBlocks_multiply]

/-- Covariance for the projective section, using the same grade as its word.
A scalar projective phase does not alter this wall exchange. -/
theorem full_clock_spin_covariance (F : Family) (hF : ReversalCompatible F)
    (w : Gpm) (t : Bool) (gs : List (Fin 7))
    (hw : w=(if t then reversingElement*includePositive (wordElement gs)
      else includePositive (wordElement gs))) (r : Root) :
    F.link (lineWordRoot t gs r)=
      (gradedUnitary (lineGrade t gs) (spin w)).val*F.link r*
        (gradedUnitary (lineGrade t gs) (spin w)).valᴴ := by
  have hi : Implements w (lineSpin t gs).val := by rw [hw]; exact lineSpin_implements t gs
  obtain ⟨z,hz,he⟩ := implementer_phase (lineSpin t gs) (spin w) hi (spin_implements w)
  have hd : lineWordMatrix t gs=z • (gradedUnitary (lineGrade t gs) (spin w)).val := by
    rw [← lineSpin_graded]
    change gradedMatrix (lineGrade t gs) (lineSpin t gs).val =
      z • gradedMatrix (lineGrade t gs) (spin w).val
    rw [he]
    cases lineGrade t gs <;> ext (i|i) (j|j) <;> simp [gradedMatrix]
  have hz' : star z*z=1 := by simpa only [mul_comm] using hz
  rw [line_word_covariant F hF,hd]
  simp only [conjTranspose_smul,smul_mul_assoc,mul_smul_comm,smul_smul,hz',one_smul]

theorem wallFamily_reversal : ReversalCompatible wallFamily := by
  intro r
  change wallLink = gradedMatrix true PinAction.reversal * wallLink *
    (gradedMatrix true PinAction.reversal)ᴴ
  have hu := reversal_chirality
  have hp : PinAction.reversal*DomainWallSpectrum.plus gamma =
      DomainWallSpectrum.minus gamma*PinAction.reversal := by
    simp [DomainWallSpectrum.plus, DomainWallSpectrum.minus, mul_add, add_mul,
      sub_eq_add_neg, hu]
  have hm : PinAction.reversal*DomainWallSpectrum.minus gamma =
      DomainWallSpectrum.plus gamma*PinAction.reversal := by
    simp [DomainWallSpectrum.plus, DomainWallSpectrum.minus, mul_add, add_mul,
      sub_eq_add_neg, hu]
  have hc : gradedMatrix true PinAction.reversal*wallLink =
      wallLink*gradedMatrix true PinAction.reversal := by
    simp [gradedMatrix, wallLink, fromBlocks_multiply, hp, hm]
  rw [hc, Matrix.mul_assoc]
  have hr : gradedMatrix true PinAction.reversal*(gradedMatrix true PinAction.reversal)ᴴ = 1 :=
    (gradedUnitary true ⟨PinAction.reversal,PinAction.reversal_unitary⟩).property.2
  rw [hr, mul_one]

/-- Restrict the complete three-seed family by precisely the reversal equations. -/
theorem reversal_seed_classification (F : Family) (hF : ReversalCompatible F) :
    ∃ C : Seeds, ReversalCompatible (fromSeeds C) ∧ ∀ r, realize C r=F.link r := by
  refine ⟨seedData F,?_,full_family F⟩
  intro r
  change realize (seedData F) (negative r)=
    reversalMatrix*realize (seedData F) r*reversalMatrixᴴ
  simp only [full_family]
  exact hF r

theorem negative_kind : ∀ r : Root, AlignedRootWalk.rootKind (negative r)=
    (![1,0,2] : Fin 3 → Fin 3) (AlignedRootWalk.rootKind r) := by decide +kernel

/-- Gplus has three scalar rates; the full line stabilizer identifies forward and backward rates. -/
theorem reversal_rates (a : Fin 3 → ℝ) :
    (∀ r, a (AlignedRootWalk.rootKind (negative r))=a (AlignedRootWalk.rootKind r)) ↔ a 0=a 1 := by
  constructor
  · intro h
    have he := h (AlignedRootWalk.seed 0)
    simpa only [negative_kind,seed_kind,Matrix.cons_val_zero] using he.symm
  · intro h r
    rw [negative_kind]
    generalize AlignedRootWalk.rootKind r=k
    fin_cases k <;> simp [h]

end ParticleSubstrate.SpinRootFamily
