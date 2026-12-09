import Mathlib.LinearAlgebra.Matrix.Kronecker
import PMKAutomaton.Machine.OddCarrierPhase
import PMAction.InvolutionSpectral
import PMAction.LocalUnitary
import PMKAutomaton.Machine.NativeCarrierProtocol
import PMAction.PathError
import PMAction.IterationError
import PMAction.MatrixEvolutionSlope
import PMAction.SplitUpdate
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.CStarAlgebra.Matrix
import PMAction.FixedSpace
import PMAction.WallCoin
import PMAction.EnergyCounts
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Analytic.IsolatedZeros
import PMAction.EllipticLocal
import Mathlib.Topology.Order.Compact
import PMAction.RectangularEvolution
import PMAction.RotationAlgebra
import PMAction.SpatialContinuum

/-! Generic observation, internal carrier-coordinate parity certificates,
record-port readout and clock scheduling. Carrier coordinates are not spacetime
Dirac components. Physical spin/type/generation placement is KA TypedModes;
root-word durations here are certificates, not minimum prices. -/

/-!
# Observed operators along an isometric readout

For an isometry `E` (`Eᴴ E = 1`), `Obs E A B` says that the large operator `A` maps the
coordinate image to itself as `B` does (`A E = E B`) and that the coordinate readout
`Eᴴ` sees `A` as `B` (`Eᴴ A = B Eᴴ`). The second condition is the derived "no-feedback"
statement: unobserved amplitudes never leak into the readout.

`of_commute` is the key reduction: an intertwiner that commutes with the projector
`E Eᴴ` is automatically observed. The class is closed under the operations used to
build updates: products, sums, scalars, adjoints, exponentials and site-local tensoring.
-/
noncomputable section
namespace PMAction.NativeObservation
open Matrix
open scoped Kronecker

variable {a b : Type*} [Fintype a] [Fintype b]

def Obs (E : Matrix a b ℂ) (A : Matrix a a ℂ) (B : Matrix b b ℂ) : Prop :=
  A * E = E * B ∧ Eᴴ * A = B * Eᴴ

variable {E : Matrix a b ℂ}

theorem of_commute [DecidableEq b] (hE : Eᴴ * E = 1) {A : Matrix a a ℂ} {B : Matrix b b ℂ}
    (h : A * E = E * B) (hc : A * (E * Eᴴ) = (E * Eᴴ) * A) : Obs E A B := by
  refine ⟨h, ?_⟩
  calc Eᴴ * A = (Eᴴ * E) * Eᴴ * A := by rw [hE, Matrix.one_mul]
    _ = Eᴴ * ((E * Eᴴ) * A) := by simp only [Matrix.mul_assoc]
    _ = Eᴴ * (A * (E * Eᴴ)) := by rw [hc]
    _ = Eᴴ * (E * B) * Eᴴ := by rw [← h]; simp only [Matrix.mul_assoc]
    _ = B * Eᴴ := by rw [← Matrix.mul_assoc, hE, Matrix.one_mul]

theorem commutes {A : Matrix a a ℂ} {B : Matrix b b ℂ} (h : Obs E A B) :
    A * (E * Eᴴ) = (E * Eᴴ) * A := by
  rw [← Matrix.mul_assoc, h.1, Matrix.mul_assoc, ← h.2, Matrix.mul_assoc]

theorem one [DecidableEq a] [DecidableEq b] : Obs E 1 1 := ⟨by simp, by simp⟩

theorem mul {A A' : Matrix a a ℂ} {B B' : Matrix b b ℂ} (h : Obs E A B) (h' : Obs E A' B') :
    Obs E (A * A') (B * B') := by
  constructor
  · rw [Matrix.mul_assoc, h'.1, ← Matrix.mul_assoc, h.1, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, h.2, Matrix.mul_assoc, h'.2, Matrix.mul_assoc]

theorem add {A A' : Matrix a a ℂ} {B B' : Matrix b b ℂ} (h : Obs E A B) (h' : Obs E A' B') :
    Obs E (A + A') (B + B') :=
  ⟨by rw [Matrix.add_mul, Matrix.mul_add, h.1, h'.1],
   by rw [Matrix.mul_add, Matrix.add_mul, h.2, h'.2]⟩

theorem smul (z : ℂ) {A : Matrix a a ℂ} {B : Matrix b b ℂ} (h : Obs E A B) :
    Obs E (z • A) (z • B) :=
  ⟨by rw [Matrix.smul_mul, Matrix.mul_smul, h.1], by rw [Matrix.mul_smul, Matrix.smul_mul, h.2]⟩

theorem neg {A : Matrix a a ℂ} {B : Matrix b b ℂ} (h : Obs E A B) : Obs E (-A) (-B) := by
  simpa using smul (-1) h

theorem sub {A A' : Matrix a a ℂ} {B B' : Matrix b b ℂ} (h : Obs E A B) (h' : Obs E A' B') :
    Obs E (A - A') (B - B') := by
  simpa [sub_eq_add_neg] using add h (neg h')

theorem pow [DecidableEq a] [DecidableEq b] {A : Matrix a a ℂ} {B : Matrix b b ℂ} (h : Obs E A B) (m : ℕ) :
    Obs E (A ^ m) (B ^ m) := by
  induction m with
  | zero => simpa using (one : Obs E 1 1)
  | succ m ih => rw [pow_succ, pow_succ]; exact mul ih h

theorem star {A : Matrix a a ℂ} {B : Matrix b b ℂ} (h : Obs E A B) : Obs E Aᴴ Bᴴ := by
  constructor
  · have := congrArg conjTranspose h.2
    simpa [conjTranspose_mul] using this
  · have := congrArg conjTranspose h.1
    simpa [conjTranspose_mul] using this

theorem exp [DecidableEq a] [DecidableEq b] {A : Matrix a a ℂ} {B : Matrix b b ℂ} (h : Obs E A B) (z : ℂ) :
    Obs E (NormedSpace.exp (z • A)) (NormedSpace.exp (z • B)) := by
  constructor
  · exact RectangularEvolution.scaled A B E h.1 z
  · exact (RectangularEvolution.scaled B A Eᴴ h.2.symm z).symm

/-- Hermitian part of an observed operator, observed as the Hermitian target. -/
theorem herm {A : Matrix a a ℂ} {B : Matrix b b ℂ} (h : Obs E A B) (hB : B.IsHermitian) :
    Obs E ((1 / 2 : ℂ) • (A + Aᴴ)) B := by
  have := smul (1 / 2 : ℂ) (add h (star h))
  rw [hB.eq, ← two_smul ℂ B, smul_smul] at this
  simpa using this

/-- Block-diagonal readout. -/
theorem blocks [DecidableEq a] [DecidableEq b] {A11 A12 A21 A22 : Matrix a a ℂ} {B11 B12 B21 B22 : Matrix b b ℂ}
    (h11 : Obs E A11 B11) (h12 : Obs E A12 B12) (h21 : Obs E A21 B21) (h22 : Obs E A22 B22) :
    Obs (fromBlocks E 0 0 E) (fromBlocks A11 A12 A21 A22) (fromBlocks B11 B12 B21 B22) := by
  constructor
  · simp [fromBlocks_multiply, h11.1, h12.1, h21.1, h22.1]
  · simp [fromBlocks_conjTranspose, fromBlocks_multiply, h11.2, h12.2, h21.2, h22.2]

theorem zero : Obs E (0 : Matrix a a ℂ) (0 : Matrix b b ℂ) := ⟨by simp, by simp⟩

/-- Site-local operators: a spatial matrix tensored with an observed internal one. -/
theorem kron [DecidableEq a] [DecidableEq b] {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℂ)
    {A : Matrix a a ℂ} {B : Matrix b b ℂ} (h : Obs E A B) :
    Obs ((1 : Matrix X X ℂ) ⊗ₖ E) (P ⊗ₖ A) (P ⊗ₖ B) := by
  constructor
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, h.1, Matrix.mul_one, Matrix.one_mul]
  · rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      h.2, Matrix.mul_one, Matrix.one_mul]

omit [Fintype b] in
theorem isometry_kron [DecidableEq b] {X : Type*} [Fintype X] [DecidableEq X] (hE : Eᴴ * E = 1) :
    ((1 : Matrix X X ℂ) ⊗ₖ E)ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ E) = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hE,
    one_kronecker_one]

/-- Observed evolution of every initial amplitude: readout commutes with the dynamics. -/
theorem readout {A : Matrix a a ℂ} {B : Matrix b b ℂ} (h : Obs E A B) (ψ : a → ℂ) :
    Eᴴ *ᵥ (A *ᵥ ψ) = B *ᵥ (Eᴴ *ᵥ ψ) := by
  rw [mulVec_mulVec, h.2, ← mulVec_mulVec]

/-- For an involution, the exponential is the closed-form rotation. -/
theorem exp_involution [DecidableEq b] (G : Matrix b b ℂ) (hG : G * G = 1) (τ : ℝ) :
    NormedSpace.exp ((Complex.I * τ) • G) = LocalUnitary.rotation G τ := by
  have hd : G = InvolutionSpectral.plus G - InvolutionSpectral.minus G := by
    simp only [InvolutionSpectral.plus, InvolutionSpectral.minus, ← smul_sub]
    rw [show (1 + G - (1 - G) : Matrix b b ℂ) = (2 : ℂ) • G by module, smul_smul]; norm_num
  have hs : (Complex.I * τ) • G = (Complex.I * τ) • InvolutionSpectral.plus G +
      (-(Complex.I * τ)) • InvolutionSpectral.minus G := by
    conv_lhs => rw [hd]
    rw [smul_sub, neg_smul, sub_eq_add_neg]
  rw [hs, InvolutionSpectral.exp_sectors G hG]
  have e1 : Complex.exp (Complex.I * τ) = Real.cos τ + Complex.I * Real.sin τ := by
    rw [mul_comm, Complex.exp_mul_I]; push_cast; ring
  have e2 : Complex.exp (-(Complex.I * τ)) = Real.cos τ - Complex.I * Real.sin τ := by
    rw [show -(Complex.I * τ) = ((-τ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  rw [e1, e2]
  simp only [LocalUnitary.rotation, InvolutionSpectral.plus, InvolutionSpectral.minus]
  module

/-- Exponentials of `-i t` times a Hermitian matrix are unitary, on any finite index type. -/
theorem exp_unitary [DecidableEq a] (A : Matrix a a ℂ) (ha : A.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) ∈ unitary (Matrix a a ℂ) := by
  have hs : ((-Complex.I * (t : ℂ)) • A)ᴴ = -((-Complex.I * (t : ℂ)) • A) := by
    simp only [conjTranspose_neg, conjTranspose_smul, ha.eq, RCLike.star_def, map_mul,
      Complex.conj_I, Complex.conj_ofReal, neg_neg, neg_smul, neg_mul]
  have he : (NormedSpace.exp ((-Complex.I * (t : ℂ)) • A))ᴴ =
      NormedSpace.exp (-((-Complex.I * (t : ℂ)) • A)) := by
    rw [← Matrix.exp_conjTranspose, hs]
  constructor
  · change (NormedSpace.exp _)ᴴ * NormedSpace.exp _ = 1
    rw [he, ← Matrix.exp_add_of_commute _ _ (Commute.refl ((-Complex.I * (t : ℂ)) • A)).neg_left]
    simp
  · change NormedSpace.exp _ * (NormedSpace.exp _)ᴴ = 1
    rw [he, ← Matrix.exp_add_of_commute _ _ (Commute.refl ((-Complex.I * (t : ℂ)) • A)).neg_right]
    simp

end PMAction.NativeObservation

/-! Internal parity and coordinate observation only. No native Dirac
Hamiltonian or internal-axis spin placement is retained. -/
noncomputable section
namespace PMAction.NativeSector
open Matrix CarrierEvents CarrierParity NativeObservation

/-! ## Parity commutation of native permutations -/

lemma lookup_antipode : ∀ (c : Fin 3) (g : Fin 6) (v : Carrier c),
    CarrierWeyl.lookup c g (antipode c v) = antipode c (CarrierWeyl.lookup c g v) := by
  decide +kernel

lemma event_antipode : ∀ (c : Fin 3) (j : Fin 4) (v : Carrier c),
    OrthogonalRootPhase.event c j (antipode c v) = antipode c (OrthogonalRootPhase.event c j v) := by
  decide +kernel

/-- Antipodal parity matrix of one carrier class. -/
abbrev N (c : Fin 3) : Matrix (Carrier c) (Carrier c) ℂ := (antipode c).permMatrix ℂ

lemma perm_commute (c : Fin 3) (σ : Equiv.Perm (Carrier c))
    (h : ∀ v, σ (antipode c v) = antipode c (σ v)) :
    σ.permMatrix ℂ * N c = N c * σ.permMatrix ℂ := by
  have he : antipode c * σ = σ * antipode c := by
    ext v; simp [Equiv.Perm.mul_apply, h]
  rw [N, ← Matrix.permMatrix_mul, ← Matrix.permMatrix_mul, he]

lemma phase_commute (c : Fin 3) (j : Fin 4) (p t : ℝ) :
    RootTransferPhase.phase (OrthogonalRootPhase.event c j) p t * N c =
      N c * RootTransferPhase.phase (OrthogonalRootPhase.event c j) p t := by
  have hc := perm_commute c _ (event_antipode c j)
  rw [RootTransferPhase.phase_formula _ (OrthogonalRootPhase.event_involutive c j)]
  simp only [InvolutionSpectral.plus, InvolutionSpectral.minus, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, hc]

/-- Products of matrices commuting with `N` commute with `N`. -/
lemma comm_mul {c : Fin 3} {A B : Matrix (Carrier c) (Carrier c) ℂ}
    (ha : A * N c = N c * A) (hb : B * N c = N c * B) : (A * B) * N c = N c * (A * B) := by
  rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]

lemma phaseI_commute (c : Fin 3) (p : ℝ) : OddCarrierPhase.phaseI c p * N c =
    N c * OddCarrierPhase.phaseI c p := by
  unfold OddCarrierPhase.phaseI OrthogonalRootPhase.phase
  exact comm_mul (comm_mul (comm_mul (phase_commute c 0 _ _) (phase_commute c 1 _ _))
    (phase_commute c 2 _ _)) (phase_commute c 3 _ _)

lemma lookup_commute (c : Fin 3) (g : Fin 6) :
    (CarrierWeyl.lookup c g).permMatrix ℂ * N c = N c * (CarrierWeyl.lookup c g).permMatrix ℂ :=
  perm_commute c _ (lookup_antipode c g)

/-! ## Observation at carrier level -/

lemma proj_eq (c : Fin 3) : embedding c * (embedding c)ᴴ = (1/2 : ℂ) • (1 - N c) :=
  projector c

lemma obs_of (c : Fin 3) {A : Matrix (Carrier c) (Carrier c) ℂ} {B : Matrix (Fin 4) (Fin 4) ℂ}
    (h : A * embedding c = embedding c * B) (hc : A * N c = N c * A) :
    Obs (embedding c) A B := by
  apply of_commute (isometry c) h
  rw [proj_eq]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, hc]

end PMAction.NativeSector

namespace PMAction.Records
open Matrix CarrierEvents NativeObservation
open scoped Kronecker

abbrev C := ActualRootRepair.C
abbrev Ports := ActualRootRepair.Ports

def swapIdx : Ports → Ports := Sum.map (fun i : Fin 2 => 1 - i) (fun i : Fin 2 => 1 - i)

lemma antipode_label : ∀ j : Ports,
    CarrierParity.antipode 0 (ActualRootRepair.label j) = ActualRootRepair.label (swapIdx j) := by
  decide +kernel

/-- Coordinates of the four moving labels: live on axis 0, record on axis 1. -/
lemma label_vector : ∀ (j : Ports) (i : Fin 4), vector (ActualRootRepair.label j) i =
    (match j with
      | .inl a => if i = 0 then (if a = 0 then 2 else -2) else 0
      | .inr a => if i = 1 then (if a = 0 then 2 else -2) else 0) := by
  decide +kernel

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
lemma portStep_swap (o : X) (e : Equiv.Perm X) (x : X) (j : Ports) :
    NativeCarrierProtocol.portStep o e (x, swapIdx j) =
      ((NativeCarrierProtocol.portStep o e (x, j)).1,
        swapIdx (NativeCarrierProtocol.portStep o e (x, j)).2) := by
  rcases j with j | j <;> by_cases h : x = o <;>
    simp [NativeCarrierProtocol.portStep, NativeCarrierProtocol.couple,
      NativeCarrierProtocol.stream, swapIdx, h]

/-- Sitewise antipodal inversion. -/
def antipodeSite : Equiv.Perm (X × C) := Equiv.prodCongrRight fun _ => CarrierParity.antipode 0

omit [Fintype X] in
/-- **The native reference lookup commutes with antipodal parity.** -/
theorem lookup_antipode (o : X) (e : Equiv.Perm X) (q : X × C) :
    NativeCarrierProtocol.lookup o e (antipodeSite q) =
      antipodeSite (NativeCarrierProtocol.lookup o e q) := by
  rcases q with ⟨x, v⟩
  by_cases hv : v ∈ Set.range ActualRootRepair.label
  · obtain ⟨j, rfl⟩ := hv
    simp only [antipodeSite, Equiv.prodCongrRight_apply, antipode_label]
    rw [NativeCarrierProtocol.lookup_label, NativeCarrierProtocol.lookup_label, portStep_swap]
    simp [antipode_label]
  · have hv' : CarrierParity.antipode 0 v ∉ Set.range ActualRootRepair.label := by
      rintro ⟨j, hj⟩
      apply hv
      refine ⟨swapIdx j, ?_⟩
      rw [← antipode_label, hj, CarrierParity.antipode_involutive]
    simp only [antipodeSite, Equiv.prodCongrRight_apply]
    rw [NativeCarrierProtocol.lookup_unused o e x _ hv', NativeCarrierProtocol.lookup_unused o e x _ hv]
    rfl

/-- Sitewise vector-class readout embedding. -/
def emb : Matrix (X × C) (X × Fin 4) ℂ := (1 : Matrix X X ℂ) ⊗ₖ CarrierParity.embedding 0

lemma emb_proj : emb (X := X) * (emb (X := X))ᴴ =
    (1 / 2 : ℂ) • (1 - (antipodeSite (X := X)).permMatrix ℂ) := by
  have hp : (antipodeSite (X := X)).permMatrix ℂ =
      (1 : Matrix X X ℂ) ⊗ₖ (CarrierParity.antipode 0).permMatrix ℂ := by
    ext ⟨x, v⟩ ⟨y, w⟩
    simp [antipodeSite, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, one_apply,
      Equiv.toPEquiv_apply, Prod.ext_iff, kroneckerMap_apply]
    by_cases h : x = y <;> simp [h, eq_comm]
  rw [hp, emb, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
    CarrierParity.projector]
  ext ⟨x, v⟩ ⟨y, w⟩
  simp only [kroneckerMap_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  by_cases h : x = y <;> by_cases h' : v = w <;> simp [one_apply, h, h']

/-- **Records are observed.** The coordinate readout sees the native reference lookup as
its own compression; no unobserved amplitude feeds the readout. -/
theorem reference_obs (o : X) (e : Equiv.Perm X) :
    Obs (emb (X := X)) ((NativeCarrierProtocol.lookup o e).permMatrix ℂ)
      ((emb (X := X))ᴴ * (NativeCarrierProtocol.lookup o e).permMatrix ℂ * emb (X := X)) := by
  have hiso : (emb (X := X))ᴴ * emb (X := X) = 1 := isometry_kron (X := X) (CarrierParity.isometry 0)
  have hc : (NativeCarrierProtocol.lookup o e).permMatrix ℂ * (antipodeSite (X := X)).permMatrix ℂ =
      (antipodeSite (X := X)).permMatrix ℂ * (NativeCarrierProtocol.lookup o e).permMatrix ℂ := by
    rw [← Matrix.permMatrix_mul, ← Matrix.permMatrix_mul]
    congr 1
    exact Equiv.ext fun q => by simp only [Equiv.Perm.mul_apply, lookup_antipode]
  have hcomm : (NativeCarrierProtocol.lookup o e).permMatrix ℂ * (emb * (emb (X := X))ᴴ) =
      (emb * (emb (X := X))ᴴ) * (NativeCarrierProtocol.lookup o e).permMatrix ℂ := by
    rw [emb_proj]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, hc]
  refine of_commute hiso ?_ hcomm
  symm
  calc emb * ((emb (X := X))ᴴ * (NativeCarrierProtocol.lookup o e).permMatrix ℂ * emb (X := X))
      = (emb * (emb (X := X))ᴴ) * (NativeCarrierProtocol.lookup o e).permMatrix ℂ * emb (X := X) := by
        simp only [Matrix.mul_assoc]
    _ = (NativeCarrierProtocol.lookup o e).permMatrix ℂ * (emb * ((emb (X := X))ᴴ * emb (X := X))) := by
        rw [← hcomm]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hiso, Matrix.mul_one]

/-- Live and record contrasts. -/
def contrast (live record : X → Fin 2 → ℂ) : X × Fin 4 → ℂ := fun q =>
  ((2 : ℂ) * CarrierParity.scale) *
    (if q.2 = 0 then live q.1 0 - live q.1 1 else if q.2 = 1 then record q.1 0 - record q.1 1 else 0)

lemma emb_readout (f : X × C → ℂ) (x : X) (i : Fin 4) :
    ((emb (X := X))ᴴ *ᵥ f) (x, i) = ∑ v, star (CarrierParity.embedding 0 v i) * f (x, v) := by
  simp only [emb, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
    conjTranspose_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [one_apply, hy]
  · simp

/-- **The readout of a reference field is its live/record contrast.** -/
theorem readout_field (live record : X → Fin 2 → ℂ) :
    (emb (X := X))ᴴ *ᵥ RootCarrierWalk.field live record = contrast live record := by
  ext ⟨x, i⟩
  rw [emb_readout]
  have hsum : (∑ v : C, star (CarrierParity.embedding 0 v i) *
        ActualRootRepair.pack (live x) (record x) v) =
      ∑ j : Ports, star (CarrierParity.embedding 0 (ActualRootRepair.label j) i) *
        Sum.elim (live x) (record x) j := by
    simp only [ActualRootRepair.pack, ActualRootRepair.embedding, mulVec, dotProduct,
      ite_mul, one_mul, zero_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (ActualRootRepair.label j)]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  change (∑ v : C, star (CarrierParity.embedding 0 v i) *
    ActualRootRepair.pack (live x) (record x) v) = _
  rw [hsum]
  simp only [CarrierParity.embedding, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Fin.sum_univ_two, label_vector, contrast]
  fin_cases i <;> simp [CarrierParity.scale] <;> ring

/-- **Observed reference step.** The contrasts evolve by the same two-stream rule, with the
record contrast exchanged into the live contrast at the coupling site. -/
theorem observed_step (o : X) (e : Equiv.Perm X) (live record : X → Fin 2 → ℂ) :
    (emb (X := X))ᴴ *ᵥ ((NativeCarrierProtocol.lookup o e).permMatrix ℂ *ᵥ
        RootCarrierWalk.field live record) =
      contrast (fun x => if x = o then record (e x) else live (e⁻¹ x))
        (fun x => if x = o then live (e⁻¹ x) else record (e x)) := by
  rw [NativeCarrierProtocol.field_step, readout_field]

end PMAction.Records

/-!
# One clock for the native update

A four-phase clock register schedules the four native factors of one split tick:
the three directional exponentials and the on-site coin. The clocked operator applies
the factor indexed by the clock phase and advances the clock. Every four clock events
return the clock to phase zero and apply exactly one native tick, independent of the
state. With the native observation theorems, the readout at every clock phase follows
the concrete clocked split. Which clock events carry a physical price is not inferred.
-/
noncomputable section
namespace PMAction.Clock
open Matrix

variable {a : Type*} [Fintype a] [DecidableEq a]

/-- Clock-controlled schedule: apply `F j` at phase `j`, then advance to `j + 1`. -/
def clocked (F : Fin 4 → Matrix a a ℂ) : Matrix (Fin 4 × a) (Fin 4 × a) ℂ :=
  fun q r => if q.1 = r.1 + 1 then F r.1 q.2 r.2 else 0

/-- A state held at clock phase `j`. -/
def held (j : Fin 4) (ψ : a → ℂ) : Fin 4 × a → ℂ := fun q => if q.1 = j then ψ q.2 else 0

omit [DecidableEq a] in
theorem step (F : Fin 4 → Matrix a a ℂ) (j : Fin 4) (ψ : a → ℂ) :
    clocked F *ᵥ held j ψ = held (j + 1) (F j *ᵥ ψ) := by
  ext ⟨i, x⟩
  simp only [mulVec, dotProduct, clocked, held, Fintype.sum_prod_type, ite_mul, zero_mul,
    mul_ite, mul_zero]
  rw [Finset.sum_eq_single j]
  · by_cases h : i = j + 1 <;> simp [h]
  · intro k _ hk; simp [hk]
  · simp

/-- Native tick from four clock events. -/
def tick (F : Fin 4 → Matrix a a ℂ) : Matrix a a ℂ := F 3 * F 2 * F 1 * F 0

theorem cycle (F : Fin 4 → Matrix a a ℂ) (ψ : a → ℂ) :
    (clocked F) ^ 4 *ᵥ held 0 ψ = held 0 (tick F *ᵥ ψ) := by
  simp only [pow_succ, pow_zero, Matrix.one_mul, ← mulVec_mulVec, step]
  simp only [tick, ← mulVec_mulVec]
  congr 1

/-- **Clock calibration.** `4m` clock events from phase zero are `m` ticks, for every state. -/
theorem ticks (F : Fin 4 → Matrix a a ℂ) (m : ℕ) (ψ : a → ℂ) :
    (clocked F) ^ (4 * m) *ᵥ held 0 ψ = held 0 ((tick F) ^ m *ᵥ ψ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 4 * (m + 1) = 4 + 4 * m by ring, pow_add, ← mulVec_mulVec, ih, cycle,
      pow_succ', ← mulVec_mulVec]

omit [DecidableEq a] in
/-- **Observed clock.** If each native factor is observed as a concrete factor, the readout
of the clocked native schedule follows the clocked concrete schedule at every event. -/
theorem observed {b : Type*} [Fintype b] [DecidableEq b] (E : Matrix a b ℂ)
    (F : Fin 4 → Matrix a a ℂ) (f : Fin 4 → Matrix b b ℂ)
    (h : ∀ j, NativeObservation.Obs E (F j) (f j)) (j : Fin 4) (ψ : a → ℂ) :
    held (j + 1) (Eᴴ *ᵥ (F j *ᵥ ψ)) = clocked f *ᵥ held j (Eᴴ *ᵥ ψ) := by
  rw [step, NativeObservation.readout (h j)]

end PMAction.Clock
