import PMAction.AlignedWalk
import PMAction.NativeFlavourWall
import PMElementaryParticles.CarrierChannels
import Mathlib.Data.Matrix.Basis

/-!
# Electric charge on an independent channel payload

The diagonal reads CarrierChannels.electric. No literal charge table is
introduced. Free Clifford links act on spin and leave this payload fixed;
both directed free links commute with electric charge. For a supplied wall
link Y, the exact constraint is Y_ab=0 whenever Q_a differs from Q_b.
Because this charge observable is Hermitian, one directed commutator implies
the adjoint one. This instantiates the existing payload-symmetry criterion.

A neutrino-to-electron payload entry violates it. An isolated charged-current
transition is not a charge-conserving free link. WeakVertex supplies its spin
current, not a new identification of a charged boson state in this payload.
The independent-payload construction does not identify the native spin/wall
labels with physical channel labels; that state admission remains separate.
-/
noncomputable section
namespace PMElementaryParticles.WalkCharge
open Matrix PMAction PMConstants.PacketGaugeActions
open scoped Kronecker

/-- The canonical rational carrier charge, cast to the amplitude field. -/
def charge : Matrix Channels Channels ℂ := diagonal fun c => (CarrierChannels.electric c : ℂ)

theorem charge_hermitian : charge.IsHermitian := by
  simp [Matrix.IsHermitian, charge, diagonal_conjTranspose]

/-- Exact family of allowed payload matrices, with no coefficient chosen. -/
theorem charge_blocks (Y : Matrix Channels Channels ℂ) :
    charge*Y=Y*charge ↔
      ∀ a b, ((CarrierChannels.electric a-CarrierChannels.electric b : ℚ) : ℂ)*Y a b=0 := by
  constructor
  · intro h a b
    have he := congrArg (fun M : Matrix Channels Channels ℂ => M a b) h
    simp only [charge, diagonal_mul, mul_diagonal] at he
    push_cast
    linear_combination he
  · intro h
    ext a b
    have he := h a b
    simp only [charge, diagonal_mul, mul_diagonal]
    push_cast at he
    linear_combination he

theorem adjoint_charge (Y : Matrix Channels Channels ℂ) (h : charge*Y=Y*charge) :
    charge*Yᴴ=Yᴴ*charge := by
  have he := congrArg conjTranspose h
  simpa only [conjTranspose_mul, charge_hermitian.eq] using he.symm

theorem wall_charge_iff (Y : Matrix Channels Channels ℂ) (k : Fin 3 → ℝ) (d1 d2 : ℝ) :
    WallExchange.payloadAction charge*WallExchange.H2 k d1 d2 Y =
      WallExchange.H2 k d1 d2 Y*WallExchange.payloadAction charge ↔ charge*Y=Y*charge := by
  rw [WallExchange.payload_symmetry_iff]
  exact ⟨And.left,fun h => ⟨h,adjoint_charge Y h⟩⟩

/-- Both directed free Clifford links preserve the independent channel payload. -/
theorem free_links (j : Fin 3) :
    ((1 : Matrix PMAction.ConcreteFermion.Sites _ ℂ) ⊗ₖ charge)*
        (SplitUpdate.coefficient j ⊗ₖ (1 : Matrix Channels _ ℂ)) =
      (SplitUpdate.coefficient j ⊗ₖ (1 : Matrix Channels _ ℂ))*
        ((1 : Matrix PMAction.ConcreteFermion.Sites _ ℂ) ⊗ₖ charge) ∧
    ((1 : Matrix PMAction.ConcreteFermion.Sites _ ℂ) ⊗ₖ charge)*
        ((SplitUpdate.coefficient j)ᴴ ⊗ₖ (1 : Matrix Channels _ ℂ)) =
      ((SplitUpdate.coefficient j)ᴴ ⊗ₖ (1 : Matrix Channels _ ℂ))*
        ((1 : Matrix PMAction.ConcreteFermion.Sites _ ℂ) ⊗ₖ charge) := by
  constructor <;> simp only [← mul_kronecker_mul, one_mul, mul_one]

/-- The full native two-wall Hamiltonian has the instantiated payload conservation. -/
theorem native_charge (c : Fin 3) (p : ℝ) (k : Fin 3 → ℝ) (d1 d2 : ℝ)
    (Y : Matrix Channels Channels ℂ) (h : charge*Y=Y*charge) :
    let B := (1 : Matrix (CarrierEvents.Carrier c) _ ℂ) ⊗ₖ charge
    let P := fromBlocks B 0 0 B
    P*NativeFlavourWall.nativeHamiltonian2 c p k d1 d2 Y =
      NativeFlavourWall.nativeHamiltonian2 c p k d1 d2 Y*P :=
  NativeFlavourWall.native_payload_symmetry c p k d1 d2 charge Y h (adjoint_charge Y h)

def neutrino : Channels := .inr (.inr (.inl 0))
def electron : Channels := .inr (.inr (.inl 1))

/-- A charged-current payload entry; this is a counterexample, not an admitted free link. -/
def chargedEntry : Matrix Channels Channels ℂ := Matrix.single neutrino electron 1

theorem charged_entry_obstruction :
    (charge*chargedEntry-chargedEntry*charge) neutrino electron=1 := by
  norm_num [charge, chargedEntry, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.single_apply, neutrino, electron, CarrierChannels.electric,
    CarrierChannels.axis, CarrierChannels.positiveSign, PMConstants.Hypercharge.electric,
    PMConstants.CarrierRepresentation.blAxis, PMConstants.CarrierRepresentation.t3Sign]

theorem charged_entry_not_conserved : charge*chargedEntry ≠ chargedEntry*charge := by
  intro h
  have he := charged_entry_obstruction
  rw [h, sub_self] at he
  norm_num at he

end PMElementaryParticles.WalkCharge
