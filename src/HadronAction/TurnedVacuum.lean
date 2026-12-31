import HadronAction.VacuumRoom
import E8Transitions.WallTurn

/-!
# A small turn of the hold is a pair with no colour

`E8Transitions.WallTurn` takes it as a premise that the pair which leaves a quark is a turn of its hold. Here the turn is done to the filled waves of the vacuum, and it is asked what this is.

* `is_a_pair`: **to first order a turn of the vacuum takes a filled wave to an empty one, and does nothing else.** So it is an antiquark and a quark. It has no colour, for the turn does not touch one. `no_spin`: it does not touch the spin either.
* `nothing`: if the vacuum does not see the turn, there is no pair.
* `lines_same`: **a turn that is alike at all places costs no line**, for the price of a line reads how much two places have in common, and this stays.
* `only_hold`: so with the motion that does not see the turn (`WallTurn.motion_same`), all that the turn costs is what it does to the hold. **This is why such a pair is light**: of the two parts of a bill it has to pay for one, and only for a small angle.

**So one half of the premise is proved: each small turn of the hold is such a pair.** The other half is that the lightest pair is this one.

**On E8** the even part of a hop is a hold too (`E8Transitions.RootHop.even_forced`), so it also reads the turn, and it is large. So a turn that is the same for all waves is dear there. But for long waves the even part falls away, and a long link has a turn that it keeps exactly (`E8Transitions.EvenFalls`). So the cheap one is a turn of the long waves.
-/

noncomputable section
namespace HadronAction.TurnedVacuum
open Matrix Finset VacuumRoom E8Action.ConcreteFermion E8Transitions

section any
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- What a turn made by `G` does to the taken waves, to first order. -/
def change (G P₀ : Matrix ι ι ℂ) : Matrix ι ι ℂ := G * P₀ - P₀ * G

/-- **From filled to empty and back, and nothing else.** -/
theorem is_a_pair (G : Matrix ι ι ℂ) {P₀ : Matrix ι ι ℂ} (p₀ : P₀ * P₀ = P₀) : P₀ * change G P₀ * P₀ = 0 ∧ (1 - P₀) * change G P₀ * (1 - P₀) = 0 := by
  have a : P₀ * change G P₀ * P₀ = P₀ * G * (P₀ * P₀) - (P₀ * P₀) * G * P₀ := by unfold change; noncomm_ring
  have b : (1 - P₀) * change G P₀ * (1 - P₀) = G * P₀ - G * (P₀ * P₀) - P₀ * G + (P₀ * P₀) * G - P₀ * G * P₀ + P₀ * G * (P₀ * P₀) + P₀ * G * P₀ - (P₀ * P₀) * G * P₀ := by unfold change; noncomm_ring
  rw [a, b, p₀]
  constructor
  · simp
  · abel

omit [DecidableEq ι] in
theorem nothing {G P₀ : Matrix ι ι ℂ} (blind : G * P₀ = P₀ * G) : change G P₀ = 0 := sub_eq_zero.2 blind

end any

/-- The turn does not touch the spin. -/
theorem no_spin (j : Fin 3) (θ : ℝ) : WallTurn.walls θ * HeldSpin.spin j = HeldSpin.spin j * WallTurn.walls θ := by
  unfold HeldSpin.spin
  have g : WallTurn.walls θ * gamma = gamma * WallTurn.walls θ := by
    unfold WallTurn.walls; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [← mul_assoc, WallTurn.way_same, mul_assoc, g, mul_assoc]

section places
variable {X : Type} [Fintype X] [DecidableEq X]

/-- One turn `u` at all places. -/
def all (u : Spin) : Matrix (X × Fin 4) (X × Fin 4) ℂ := of fun a b => if a.1 = b.1 then u a.2 b.2 else 0

/-- The part of a matrix from one place to another. -/
def block (Q : Matrix (X × Fin 4) (X × Fin 4) ℂ) (x y : X) : Spin := of fun s t => Q (x, s) (y, t)

theorem block_turned (u : Spin) (Q : Matrix (X × Fin 4) (X × Fin 4) ℂ) (x y : X) : block (all u * Q * (all u)ᴴ) x y = u * block Q x y * uᴴ := by
  ext s t
  simp [block, all, Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, apply_ite, ite_mul, Finset.sum_ite_eq]

/-- How much two places have in common does not change. -/
theorem size_same {u : Spin} (one : uᴴ * u = 1) (B : Spin) : ((u * B * uᴴ) * (u * B * uᴴ)ᴴ).trace = (B * Bᴴ).trace := by
  have e : (u * B * uᴴ) * (u * B * uᴴ)ᴴ = u * (B * (uᴴ * u) * Bᴴ) * uᴴ := by simp only [conjTranspose_mul, conjTranspose_conjTranspose]; noncomm_ring
  rw [e, one, mul_one, trace_mul_comm, ← mul_assoc, one, one_mul]

omit [Fintype X] [DecidableEq X] in
theorem common (Q : Matrix (X × Fin 4) (X × Fin 4) ℂ) (x y : X) : ∑ s, ∑ t, ‖Q (x, s) (y, t)‖ ^ 2 = (block Q x y * (block Q x y)ᴴ).trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum, block, Matrix.of_apply]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- **A turn alike at all places costs no line.** The price is that of the two places. -/
theorem lines_same {u : Spin} (one : uᴴ * u = 1) (V : X → X → ℝ) (Q : Matrix (X × Fin 4) (X × Fin 4) ℂ) :
    lines (fun a b => V a.1 b.1) (all u * Q * (all u)ᴴ) = lines (fun a b => V a.1 b.1) Q := by
  have sum (R : Matrix (X × Fin 4) (X × Fin 4) ℂ) : ∑ a, ∑ b, V a.1 b.1 * ‖R a b‖ ^ 2 = ∑ x, ∑ y, V x y * (block R x y * (block R x y)ᴴ).trace.re := by
    simp only [← common, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
  unfold lines
  rw [sum, sum]
  simp only [block_turned, size_same one]

/-- **All that a turn costs is what it does to the hold.** `M` is the part of the total that does not see the turn, and `H` the hold. -/
theorem only_hold {u : Spin} (one : uᴴ * u = 1) (V : X → X → ℝ) {M : Matrix (X × Fin 4) (X × Fin 4) ℂ} (H P : Matrix (X × Fin 4) (X × Fin 4) ℂ) (blind : (all u)ᴴ * M * all u = M) :
    bill (M + H) (fun a b => V a.1 b.1) (all u * P * (all u)ᴴ) - bill (M + H) (fun a b => V a.1 b.1) P = ((((all u)ᴴ * H * all u) - H) * P).trace.re := by
  have t (T : Matrix (X × Fin 4) (X × Fin 4) ℂ) : (T * (all u * P * (all u)ᴴ)).trace = (((all u)ᴴ * T * all u) * P).trace := by
    rw [show T * (all u * P * (all u)ᴴ) = (T * all u * P) * (all u)ᴴ by noncomm_ring, trace_mul_comm]
    congr 1; noncomm_ring
  unfold bill
  rw [lines_same one, t, mul_add, add_mul, blind, sub_mul, trace_sub, add_mul, trace_add, add_mul, trace_add]
  simp only [Complex.add_re, Complex.sub_re]
  ring

end places

end HadronAction.TurnedVacuum
