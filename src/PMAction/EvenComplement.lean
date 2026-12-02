import PMKAutomaton.Machine.CarrierParity
import PMAction.ConcreteFermion

/-! Placement-independent parity and zero squared-energy-price facts. The internal-axis Dirac realization and its raw/even-sector Hamiltonians are retired. -/
noncomputable section
namespace PMAction.EvenComplement
open Matrix PMAction.CarrierEvents
variable (c : Fin 3)
def uniform : Carrier c → ℂ := fun _ => 1

lemma perm_uniform (σ : Equiv.Perm (Carrier c)) : σ.permMatrix ℂ *ᵥ uniform c = uniform c := by
  rw [PEquiv.toMatrix_toPEquiv_mulVec]; rfl

lemma permH_uniform (σ : Equiv.Perm (Carrier c)) :
    (σ.permMatrix ℂ)ᴴ *ᵥ uniform c = uniform c := by
  rw [conjTranspose_permMatrix, perm_uniform]

theorem uniform_even : (CarrierParity.antipode c).permMatrix ℂ *ᵥ uniform c = uniform c :=
  perm_uniform c _

lemma uniform_ne_zero : uniform c ≠ 0 := by
  intro h
  have hc : Nonempty (Carrier c) := by
    rw [← Fintype.card_pos_iff, carrier_card]; norm_num
  obtain ⟨v⟩ := hc
  have := congrFun h v
  simp [uniform] at this

theorem zero_price_iff {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    (∀ ψ : m → ℂ, ∑ i, Complex.normSq ((A *ᵥ ψ) i) = 0) ↔ A = 0 := by
  constructor
  · intro h
    apply Matrix.ext_of_mulVec_single
    intro j
    have hj := h (Pi.single j 1)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _)] at hj
    funext i
    simpa using Complex.normSq_eq_zero.mp (hj i (Finset.mem_univ i))
  · rintro rfl ψ; simp

end PMAction.EvenComplement
