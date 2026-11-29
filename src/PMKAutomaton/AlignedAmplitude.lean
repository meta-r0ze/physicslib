import PMKAutomaton.ClockSymmetry
import PMAction.SplitUpdate
import PMKAutomaton.Machine.CarrierVacuumSector

/-!
# What the aligned root geometry supplies to an amplitude walk

The forward roots project to the six cubic neighbours. The silent roots
have two nonzero spatial coordinates. These facts do not specify spinor
coefficients, an on-site factor, or the order of the three split factors.
The existing odd-carrier realization contains the Clifford links through
its certified embedding. Its phase and sector admission remain inputs.
Closure makes scalar weights equal on each orbit. It does not identify
those weights with the Clifford matrices of SplitUpdate.

The scalar equal-weight average of all 24 roots fails a necessary unitary
symbol test. This refutes that bare scalar identification, not a matrix
lift, a continuous generator, or a product of several root steps.

The stencil below is a general finite sum, with arbitrary matrix weights.
It is an interface for conservation proofs, not a selected physical rule.
Generation is conserved for every choice of these weights. A payload
observable is conserved if each weight commutes with it. Physical electric
charge still needs an admitted payload representation and its commutators.
-/
noncomputable section
namespace PMKAutomaton.AlignedAmplitude
open Matrix ClockRing ClockAlignment ClockTickWeights ClockSymmetry

/-- Twice the spatial unit neighbour at a forward clock step. -/
def forwardChart (j : Fin 3) (negative : Bool) : V :=
  (Pi.single (0 : Fin 8) (2 : ℤ)) +
    Pi.single (⟨j.val+1, by omega⟩ : Fin 8) (if negative then -2 else 2)

theorem forward_cubic_neighbours :
    forwardRoots.toFinset.image chart =
      Finset.univ.image (fun p : Fin 3 × Bool => forwardChart p.1 p.2) := by
  decide +kernel

theorem backward_cubic_neighbours :
    backwardRoots.toFinset.image chart =
      Finset.univ.image (fun p : Fin 3 × Bool => -forwardChart p.1 p.2) := by
  decide +kernel

theorem root_spatial_coordinates : ∀ r ∈ spacetimeRoots, ∀ j : Fin 3,
    chart r (⟨j.val+1, by omega⟩ : Fin 8) = 0 ∨
    chart r (⟨j.val+1, by omega⟩ : Fin 8) = 2 ∨
    chart r (⟨j.val+1, by omega⟩ : Fin 8) = -2 := by
  decide +kernel

/-- Equal scalar weights do not supply the split's matrix coefficients. -/
theorem split_coefficient_not_scalar (j : Fin 3) :
    ¬ ∃ q : ℂ, PMAction.SplitUpdate.coefficient j = q • 1 := by
  rintro ⟨q, h⟩
  have he := congrArg (fun M : Matrix PMAction.ConcreteFermion.Sites
    PMAction.ConcreteFermion.Sites ℂ => M (.inl 0) (.inl 2)) h
  fin_cases j <;>
    norm_num [PMAction.SplitUpdate.coefficient, PMAction.LocalUnitary.coefficient,
      PMAction.ConcreteFermion.beta, PMAction.ConcreteFermion.alpha] at he

/-- The product of the three forward Clifford links has a nonzero entry.
This is a coefficient fact; identifying tick boundaries still needs a map. -/
theorem split_triple_link_nonzero :
    PMAction.SplitUpdate.coefficient 0 * PMAction.SplitUpdate.coefficient 1 *
      PMAction.SplitUpdate.coefficient 2 ≠ 0 := by
  intro h
  have he := congrArg (fun M : Matrix PMAction.ConcreteFermion.Sites
    PMAction.ConcreteFermion.Sites ℂ => (M (.inl 0) (.inl 0)).re) h
  norm_num [PMAction.SplitUpdate.coefficient, PMAction.LocalUnitary.coefficient,
    PMAction.ConcreteFermion.beta, PMAction.ConcreteFermion.alpha,
    Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four] at he

/-- The existing odd-carrier realization contains each Clifford link.
This uses its coherent phase and odd-sector admission. It does not identify
that internal carrier operation with a particular spacetime translation. -/
theorem native_coefficient_intertwining (c : Fin 3) (p : ℝ)
    (hp : 0 < p) (hp1 : p < 1/2) (j : Fin 3) :
    ((1/2 : ℂ) • PMAction.CarrierVacuumSector.beta c +
      (Complex.I/2) • PMAction.CarrierVacuumSector.alpha c p j) *
        PMAction.CarrierParity.embedding c =
      PMAction.CarrierParity.embedding c * PMAction.LocalUnitary.coefficient j := by
  simp only [PMAction.LocalUnitary.coefficient, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul,
    PMAction.CarrierVacuumSector.beta_intertwining,
    PMAction.CarrierVacuumSector.alpha_intertwining c p hp hp1 j]

/-- A root step never changes all three spatial coordinates at once. -/
theorem no_root_spatial_corner : ∀ r ∈ spacetimeRoots,
    chart r 1 = 0 ∨ chart r 2 = 0 ∨ chart r 3 = 0 := by
  decide +kernel

theorem silent_spatial_support : ∀ r ∈ sliceRoots,
    chart r 0 = 0 ∧
      ((Finset.univ : Finset (Fin 3)).filter fun j => chart r (⟨j.val+1, by omega⟩ : Fin 8) ≠ 0).card = 2 := by
  decide +kernel

/-- The parity character at spatial momentum pi on the first spatial axis. -/
def paritySymbol (r : V) : ℚ := if chart r 1 = 0 then 1 else -1

theorem scalar_average_parity_zero :
    (∑ r ∈ spacetimeRoots.toFinset, paritySymbol r) / 24 = 0 := by
  decide +kernel

/-- A scalar unitary symbol has norm one. This symbol is zero instead. -/
theorem scalar_average_not_unitary :
    let u : ℂ := ((∑ r ∈ spacetimeRoots.toFinset, paritySymbol r) / 24 : ℚ)
    star u * u ≠ 1 := by
  dsimp
  rw [scalar_average_parity_zero]
  norm_num

/-- A root-supported amplitude sum on the existing integral E8 coordinates. -/
def stencil {ι : Type*} [Fintype ι] (A : V → Matrix ι ι ℂ)
    (ψ : V → ι → ℂ) (z : V) : ι → ℂ :=
  ∑ r ∈ spacetimeRoots.toFinset, A r *ᵥ ψ (z - r)

theorem root_translate_key (z r : V) (hr : r ∈ spacetimeRoots) :
    glueKey (z - r) = glueKey z := by
  have h := glueKey_add (z-r) r
  rw [sub_add_cancel, sector_root_keys.1 r hr, add_zero] at h
  exact h.symm

/-- Generation conservation extends linearly, without selecting amplitudes. -/
theorem stencil_preserves_generation {ι : Type*} [Fintype ι]
    (A : V → Matrix ι ι ℂ) (ψ : V → ι → ℂ) (k : ZMod 2 × ZMod 2)
    (hψ : ∀ z, glueKey z ≠ k → ψ z = 0) :
    ∀ z, glueKey z ≠ k → stencil A ψ z = 0 := by
  intro z hz
  apply Finset.sum_eq_zero
  intro r hr
  have hk := root_translate_key z r (List.mem_toFinset.mp hr)
  rw [hψ (z-r) (by rwa [hk]), mulVec_zero]

/-- A constant payload commutes with the sum if it commutes with every link. -/
theorem stencil_payload_commutes {ι : Type*} [Fintype ι]
    (A : V → Matrix ι ι ℂ) (C : Matrix ι ι ℂ)
    (hC : ∀ r ∈ spacetimeRoots, C * A r = A r * C)
    (ψ : V → ι → ℂ) (z : V) :
    C *ᵥ stencil A ψ z = stencil A (fun x => C *ᵥ ψ x) z := by
  simp only [stencil, mulVec_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [mulVec_mulVec, hC r (List.mem_toFinset.mp hr), ← mulVec_mulVec]

end PMKAutomaton.AlignedAmplitude
