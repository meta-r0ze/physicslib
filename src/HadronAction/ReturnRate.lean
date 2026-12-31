import HadronAction.ExchangePhase
import PersistenceMechanics.HeldRecord

/-!
# Where can the gap from the nucleon to the Δ come from?

The three colour returns of a pair are no three lines (`E8Action.PairSubRecord.one_share`, `returns_alike`). For a quark and an antiquark the same holds: nine states of colour can be reached, and the state with no colour has one number (`meson`). So what is the price of a flip?

* `collective`: **the nucleon could tell `π` from `3π`.** For one pair both give the same step. The three pairs of a nucleon together get `i` from the one and `−i` from the other.
* `one_line`: with one line for a flip and `4.7` for a link, all together and one quark away cost the nucleon the same to within `0.12`. In the Δ one quark is away, and the gap is one line or little more. This leaves out the hop.
* `leaves`: a hop always lowers the least bill, so the quarks are never all at one place all the time.
* `blind`: **a hop that does not see the spin gives no gap.** Each state of the places then goes with each state of the spins at the same rate. With no price of a flip the nucleon and the Δ are alike, also by number (`tools/three_quarks.py`). **So the gap needs a term that sees the spin of two quarks**: the turn of the spin in the hop (`E8Transitions.RootHop.turn`) with a write on a link that the other one reads, or a price of its own.

**By number**, with the hop, `4.7` for a link (`E8Action.ColourLine`), six places along each direction, and mass zero:

| Price of a flip | All at one place, nucleon | Δ | Gap for a tick | Axial count |
| --- | --- | --- | --- | --- |
| `0` | `0.95` | `0.95` | `0` | `1.667` |
| `π` | `0.20` | `0.03` | `2.36` | `1.36` |
| `3π` | `0.004` | `0.0001` | `3.35` | `1.10` |

**So the gap of `9/2` lines, `14.1` for a tick, does not follow from this total at any of these prices.** It takes three quarks that do not move, and three lines for a flip.
-/

noncomputable section
namespace HadronAction.ReturnRate
open Real

/-- In the matrix representation of a quark and antiquark, commuting
with the colour steps means a Eij = Eij a. Its entries obey this equation. -/
theorem meson (a : Fin 3 → Fin 3 → ℂ)
    (step : ∀ i j, i ≠ j → ∀ r s, (if s = j then a r i else 0) =
      (if r = i then a j s else 0)) :
    ∀ r s, a r s = if r = s then a 0 0 else 0 := by
  intro r s
  split
  · next h =>
      subst s
      by_cases hr : r = 0
      · rw [hr]
      simpa using step r 0 hr r 0
  · next h =>
      simpa [h] using step s r (Ne.symm h) r r

/-- The two rates agree for an isolated pair and disagree in the
spin-half sector of the three simultaneous pair terms. -/
theorem collective :
    Complex.exp (-((3*π : ℝ) : ℂ)*Complex.I) = Complex.exp (-((π : ℝ) : ℂ)*Complex.I) ∧
    Complex.exp (-((3/2*(3*π) : ℝ) : ℂ)*Complex.I) =
      -Complex.exp (-((3/2*π : ℝ) : ℂ)*Complex.I) := by
  constructor
  · rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-1, by push_cast; ring⟩
  · rw [← neg_one_mul (Complex.exp _), ← Complex.exp_pi_mul_I, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-2, by push_cast; ring⟩

/-- One line for a flip, before hopping. The Δ has one quark away, and the gap is between one line and `0.09` more. -/
theorem one_line {s : ℝ} (low : 4.6 < s) (high : s < 4.8) : |3/2*π - s| < 0.12 ∧ π + s < 3*π ∧ π + s < 2*s ∧
    π ≤ π + s - min (3/2*π) s ∧ π + s - min (3/2*π) s < π + 0.09 := by
  have a := pi_gt_d4
  have b := pi_lt_d4
  refine ⟨by rw [abs_lt]; constructor <;> linarith, by linarith, by linarith, by linarith [min_le_right (3/2*π) s], ?_⟩
  rcases min_choice (3/2*π) s with h | h <;> rw [h] <;> linarith

/-- A nonzero matrix element out of a configuration lowers its
Rayleigh quotient, for every finite difference of diagonal bills.
The second vector is phased to make the element negative. -/
theorem leaves (a b t : ℝ) (ht : 0 < t) :
    ∃ x : ℝ, 0 < x ∧ (a - 2*t*x + b*x^2)/(1+x^2) < a := by
  let x := t/(|b-a|+1)
  have hx : 0 < x := by unfold x; positivity
  have eq : x*(|b-a|+1) = t := div_mul_cancel₀ _ (by positivity)
  have small : (b-a)*x < 2*t := by
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (b-a)) hx.le]
  refine ⟨x,hx,?_⟩
  rw [div_lt_iff₀ (by positivity : 0 < 1+x^2)]
  nlinarith [mul_lt_mul_of_pos_right small hx]

open PersistenceMechanics.HeldRecord Matrix in
/-- **A total that acts on the places alone has one rate for all spins.** `ψ` is the state of the places and `φ` any state of the spins. -/
theorem blind {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℂ) {z : ℂ} {ψ : ι → ℂ} (h : A *ᵥ ψ = z • ψ) (φ : κ → ℂ) :
    both A (0 : Matrix κ κ ℂ) *ᵥ pair ψ φ = z • pair ψ φ := by
  rw [both_pair, h, zero_mulVec]
  funext x
  simp [pair, mul_assoc]

end HadronAction.ReturnRate
