import E8Action.SplitUpdate
import E8Action.LinkEvolution
import E8Substrate.Lattices

/-!
# A finite root-kernel constraint interface for generator selection

This is an algebraic envelope, not a selected physical generator. The caller
supplies a finite region in the lattice, the allowed roots, the sector
readout, invariant configuration data, charge and a unitary symmetry action.
ParticleSubstrate owns the aligned placement. E8Constants owns the physical
reference and charge representation. E8Action cannot import either layer.
The six forward, six backward and twelve silent roots can enter as the root
set after the existing geometry is supplied. No new placement is chosen here.

Coefficients have one matrix for each sector relation, invariant datum and
allowed root, plus an on-site matrix. Only the values sampled by the finite
kernel matter. Hermiticity, charge commutation and Closure covariance are
explicit linear constraints on that kernel. Root-sector conservation and
locality follow from the supplied root geometry. A Hermitian kernel has the
existing exact unitary transport. This does not equate that exponential with
one finite split tick or prove finite propagation of the exponential.

Clock, reference and neither name relations to the two retained breakers.
They are not native carrier-class indices. Coefficients may depend on this
relation. The physical invariant data and spin/payload representation of the
clock-fixing group are still needed to instantiate the envelope. Existence
of a nonzero physically admitted kernel is not asserted by this interface.

The homogeneous constraints admit zero and real rescaling. A required
nonzero workload or a fixed transport normalization is extra admission data;
it cannot be silently inferred from locality or unitarity.
-/
noncomputable section
namespace E8Action.GeneratorConstraints
open Matrix ConcreteFermion

inductive BreakerRelation
  | clock | reference | neither
  deriving DecidableEq, Repr

instance : Fintype BreakerRelation where
  elems := {.clock, .reference, .neither}
  complete := by intro k; cases k <;> simp

abbrev Index (X I : Type*) := X × I

/-- Inputs to the matrix constraint problem. Their physical identification
is not part of this structure. -/
structure Data (X I B G : Type*) [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Monoid G] where
  roots : Finset (Fin 8 → ℤ)
  position : X → Fin 8 → ℤ
  position_injective : Function.Injective position
  roots_norm : ∀ r ∈ roots, E8Substrate.Lattices.pairing r r = 2
  sector : X → BreakerRelation
  root_keeps_sector : ∀ x y, position y - position x ∈ roots → sector x = sector y
  invariantData : X → X → B
  symmetry : G →* unitary (Matrix (Index X I) (Index X I) ℂ)
  charge : Matrix (Index X I) (Index X I) ℂ
  siteAction : G →* Equiv.Perm X
  sector_invariant : ∀ g x, sector (siteAction g x) = sector x
  data_invariant : ∀ g x y,
    invariantData (siteAction g x) (siteAction g y) = invariantData x y
  root_neighbourhood_invariant : ∀ g x y,
    (x = y ∨ position y - position x ∈ roots) ↔
    (siteAction g x = siteAction g y ∨
      position (siteAction g y) - position (siteAction g x) ∈ roots)
  symmetry_positions : ∀ g x y i j, x ≠ siteAction g y →
    (symmetry g).val (x,i) (y,j) = 0

variable {X I B G : Type*} [Fintype X] [DecidableEq X]
  [Fintype I] [DecidableEq I] [Monoid G]

/-- A finite root alphabet and an on-site slot, on a supplied internal space. -/
abbrev Coefficients (D : Data X I B G) :=
  BreakerRelation → B → Option ↥D.roots → Matrix I I ℂ

def assemble (D : Data X I B G) (A : Coefficients D) : Matrix (Index X I) (Index X I) ℂ :=
  fun x y => if x.1 = y.1 then
    A (D.sector x.1) (D.invariantData x.1 y.1) none x.2 y.2
  else ∑ r : ↥D.roots,
    if D.position y.1 - D.position x.1 = r.val then
      A (D.sector x.1) (D.invariantData x.1 y.1) (some r) x.2 y.2 else 0

/-- Root support on any finite spin/payload space. -/
theorem assembled_local (D : Data X I B G) (A : Coefficients D) :
    ∀ x y i j, ¬(x = y ∨ D.position y - D.position x ∈ D.roots) →
      assemble D A (x,i) (y,j) = 0 := by
  intro x y i j hn
  have hxy : x ≠ y := fun h => hn (Or.inl h)
  simp only [assemble, ite_eq_right hxy]
  apply Finset.sum_eq_zero
  intro r _
  have hr : D.position y - D.position x ≠ r.val := fun h =>
    hn (Or.inr (h.symm ▸ r.property))
  simp [hr]

/-- At eight internal components this is the existing split support predicate. -/
theorem split_supported (D : Data X ConcreteFermion.Sites B G) (A : Coefficients D) :
    SplitUpdate.Supported
      (fun x y => x = y ∨ D.position y - D.position x ∈ D.roots) (assemble D A) :=
  assembled_local D A

theorem assembled_preserves_sector (D : Data X I B G) (A : Coefficients D)
    (x y : X) (h : D.sector x ≠ D.sector y) (i j : I) :
    assemble D A (x,i) (y,j) = 0 := by
  apply assembled_local D A x y i j
  rintro (rfl | hr)
  · exact h rfl
  · exact h (D.root_keeps_sector x y hr)

/-- Algebraic admission only. Physical configuration admission is separate. -/
structure Admissible (D : Data X I B G) (H : Matrix (Index X I) (Index X I) ℂ) : Prop where
  coefficients : ∃ A : Coefficients D, assemble D A = H
  hermitian : H.IsHermitian
  charge : D.charge * H = H * D.charge
  closure : ∀ g, (D.symmetry g).val * H = H * (D.symmetry g).val

theorem admissible_local (D : Data X I B G) {H : Matrix (Index X I) (Index X I) ℂ}
    (h : Admissible D H) :
    ∀ x y i j, ¬(x = y ∨ D.position y - D.position x ∈ D.roots) →
      H (x,i) (y,j) = 0 := by
  obtain ⟨A, rfl⟩ := h.coefficients
  exact assembled_local D A

theorem admissible_preserves_sector (D : Data X I B G)
    {H : Matrix (Index X I) (Index X I) ℂ} (h : Admissible D H)
    (x y : X) (hne : D.sector x ≠ D.sector y) (i j : I) : H (x,i) (y,j) = 0 := by
  obtain ⟨A, rfl⟩ := h.coefficients
  exact assembled_preserves_sector D A x y hne i j

theorem assemble_zero (D : Data X I B G) : assemble D (fun _ _ _ => 0) = 0 := by
  ext x y
  simp [assemble]

theorem assemble_scale (D : Data X I B G) (A : Coefficients D) (t : ℝ) :
    assemble D (fun k b r => (t : ℂ) • A k b r) = (t : ℂ) • assemble D A := by
  ext x y
  simp [assemble, Finset.mul_sum, mul_ite]

theorem zero_admissible (D : Data X I B G) : Admissible D 0 := by
  refine ⟨⟨fun _ _ _ => 0, assemble_zero D⟩, isHermitian_zero, ?_, ?_⟩ <;> simp

theorem scale_admissible (D : Data X I B G) {H : Matrix (Index X I) (Index X I) ℂ}
    (h : Admissible D H) (t : ℝ) : Admissible D ((t : ℂ) • H) := by
  obtain ⟨A, hA⟩ := h.coefficients
  refine ⟨⟨fun k b r => (t : ℂ) • A k b r, ?_⟩, ?_, ?_, ?_⟩
  · rw [assemble_scale, hA]
  · simp [IsHermitian, conjTranspose_smul, h.hermitian.eq]
  · simp only [Matrix.mul_smul, Matrix.smul_mul, h.charge]
  · intro g
    simp only [Matrix.mul_smul, Matrix.smul_mul, h.closure g]

theorem exact_transport_unitary (D : Data X I B G)
    {H : Matrix (Index X I) (Index X I) ℂ} (h : Admissible D H) (t : ℝ) :
    HermitianTransport.transport h.hermitian t ∈ unitary (Matrix (Index X I) (Index X I) ℂ) :=
  HermitianTransport.transport_unitary h.hermitian t

/-- A commuting charge or symmetry also commutes with exact transport. -/
theorem exact_transport_commutes {H C : Matrix (Index X I) (Index X I) ℂ}
    (h : H.IsHermitian) (hc : C * H = H * C) (t : ℝ) :
    C * HermitianTransport.transport h t = HermitianTransport.transport h t * C := by
  rw [LinkEvolution.transport_eq_exp]
  have he : Commute C (((t : ℂ)*Complex.I) • H) := by
    change C * _ = _ * C
    simp only [Matrix.mul_smul, Matrix.smul_mul, hc]
  exact he.exp_right

/-- The projector is a sector readout, not a particle identification. -/
def sectorProjector (D : Data X I B G) (k : BreakerRelation) :
    Matrix (Index X I) (Index X I) ℂ := diagonal fun x => if D.sector x.1 = k then 1 else 0

theorem sector_commutes (D : Data X I B G) {H : Matrix (Index X I) (Index X I) ℂ}
    (h : Admissible D H) (k : BreakerRelation) :
    sectorProjector D k * H = H * sectorProjector D k := by
  ext x y
  by_cases hs : D.sector x.1 = D.sector y.1
  · simp only [sectorProjector, diagonal_mul, mul_diagonal, hs]
    split_ifs <;> simp
  · have hz := admissible_preserves_sector D h x.1 y.1 hs x.2 y.2
    simp [sectorProjector, diagonal_mul, mul_diagonal, hz]

theorem exact_sector_conserved (D : Data X I B G)
    {H : Matrix (Index X I) (Index X I) ℂ} (h : Admissible D H)
    (k : BreakerRelation) (t : ℝ) :
    sectorProjector D k * HermitianTransport.transport h.hermitian t =
      HermitianTransport.transport h.hermitian t * sectorProjector D k :=
  exact_transport_commutes h.hermitian (sector_commutes D h k) t

end E8Action.GeneratorConstraints
