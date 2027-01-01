import E8Transitions.Filling
import E8Action.Link.MirrorTick
import PersistenceMechanics.Selection

/-!
# The vacuum is the state that the weights leave, and it has no charge

`Filling` has the set of waves with the least bill. Why is this the vacuum, and why does an empty wave count against a full one?

* `many_ticks`: a tick and its mirror are `exp(−H)` (`E8Action.MirrorTick.one_bill`). So after `n` of them a wave with the rate `E` has the weight `exp(−n E)`. **The cost of a state is its bill times the time**, and this is the cost that `PersistenceMechanics.Selection.selection` asks for.
* `vacuum_left`: take all sets of waves that can be taken, each with any weight above zero at the start. **Of all of them only the filling of the lower waves is left.** The share of each other one goes to zero.
* `half`: let each wave count one charge more if it is full than if it is empty, and let the empty wave count `−x`, the same for each wave. A closed lattice has no charge in all (`E8Action.ResponseLaw.response_source_neutral`). **Then `x = 1/2`**: full counts `1/2` and empty `−1/2`. So they are opposite, and this is no choice.

**Premises.** Histories have weights, as in `MirrorTick`. No wave has the rate zero, and the waves come in opposite pairs.
-/

noncomputable section
namespace E8Transitions.VacuumLeft
open Finset Filter Topology Matrix Filling
open scoped Matrix.Norms.L2Operator

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- A wave of a matrix is a wave of its exponential. -/
theorem exp_wave {A : Matrix ι ι ℂ} {ψ : ι → ℂ} {a : ℂ} (wave : A *ᵥ ψ = a • ψ) : NormedSpace.exp A *ᵥ ψ = Complex.exp a • ψ := by
  have pow (k : ℕ) : A ^ k *ᵥ ψ = a ^ k • ψ := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, wave, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  have s := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
  have c := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a
  rw [← Complex.exp_eq_exp_ℂ] at c
  funext x
  have entry (y : ι) : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ • A ^ k) x y * ψ y) (NormedSpace.exp A x y * ψ y) :=
    (s.map (Matrix.entryAddHom ℂ x y : Matrix ι ι ℂ →+ ℂ) (continuous_id.matrix_elem x y)).mul_right (ψ y)
  have left := hasSum_sum fun y (_ : y ∈ univ) => entry y
  have each (k : ℕ) : ∑ y, ((k.factorial : ℂ)⁻¹ • A ^ k) x y * ψ y = ((k.factorial : ℂ)⁻¹ • a ^ k) * ψ x := by
    have := congrFun (pow k) x
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, this]
  simp only [each] at left
  exact left.unique (c.mul_right (ψ x))

/-- **The weight of a wave after `n` ticks with their mirrors.** -/
theorem many_ticks {H : Matrix ι ι ℂ} {L : Matrix ι κ ℂ} (bill : NormedSpace.exp (-H) = E8Action.MirrorTick.two L) {ψ : ι → ℂ} {E : ℝ} (wave : H *ᵥ ψ = (E : ℂ) • ψ) (n : ℕ) :
    E8Action.MirrorTick.two L ^ n *ᵥ ψ = (Real.exp (-(n * E)) : ℂ) • ψ := by
  have one : E8Action.MirrorTick.two L *ᵥ ψ = Complex.exp (-E : ℂ) • ψ := by
    rw [← bill]; exact exp_wave (by rw [neg_mulVec, wave, neg_smul])
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mulVec_mulVec, one, mulVec_smul, ih, smul_smul]
    congr 1
    push_cast
    rw [← Complex.exp_add]; congr 1; ring
end

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)

/-- **Only the filling of the lower waves is left.** `p` are the weights at the start, and `∑ e` is the bill of a set of waves. -/
theorem vacuum_left (ne : ∀ i, e i ≠ 0) {p : Finset ι → ℝ} (start : ∀ S, 0 < p S) {S : Finset ι} (other : S ≠ lower e) :
    Tendsto (fun T : ℝ => PersistenceMechanics.Selection.survivor p 1 (fun S => (∑ i ∈ S, e i) * T) S) atTop (𝓝 0) := by
  refine PersistenceMechanics.Selection.selection (β := 1) start one_pos (fun S T => (∑ i ∈ S, e i) * T) (fun S => ∑ i ∈ S, e i) (fun S => by simp) (j := lower e) ?_
  exact lt_of_le_of_ne (least_filling e S) fun h => other (only_filling e ne h.symm)

/-- **Full and empty count as opposite**, if the vacuum of a closed lattice has no charge. -/
theorem half [Nonempty ι] (ne : ∀ i, e i ≠ 0) (opposite : ι ≃ ι) (h : ∀ i, e (opposite i) = -e i) (x : ℝ) :
    ∑ i, (if i ∈ lower e then 1 - x else -x) = 0 ↔ x = 1 / 2 := by
  have n : (2 : ℝ) * (lower e).card = Fintype.card ι := by exact_mod_cast neutral e ne opposite h
  have pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have s : ∑ i, (if i ∈ lower e then 1 - x else -x) = (lower e).card - x * Fintype.card ι := by
    have : ∀ i, (if i ∈ lower e then 1 - x else -x) = (if i ∈ lower e then (1 : ℝ) else 0) - x := fun i => by split_ifs <;> ring
    simp only [this, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_mem, univ_inter, mul_one]; ring
  rw [s]
  constructor
  · intro h; have : (1 / 2 - x) * Fintype.card ι = 0 := by linear_combination h - n / 2
    have := (mul_eq_zero.1 this).resolve_right pos.ne'; linarith
  · rintro rfl; linear_combination n / 2

end E8Transitions.VacuumLeft
