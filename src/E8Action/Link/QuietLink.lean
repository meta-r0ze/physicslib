import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
import E8Action.D4Gauge

/-!
# The links cost the least when no charge is put in, and a round of roots has no direction

**1. The quiet link** (the premise of `OneLink`). The rest of the world sees the number of a link as a charge too much at one end and one too little at the other. Does it cost less with them? Take the states by the values of the links. A bill `R` moves the values, and it has no part above zero between two different states: a step of a link has a weight that is not negative (`TickTransfer.kernel`).
* `no_less`: **then the sizes `|f|` of a state cost no more than the state `f` itself.**
* `quiet`: a state with charges put in changes by a phase if the frames at the places are turned. Its sizes do not. So `|f|` is a state with no charge.
* `least`: **so for links and rounds alone, for each state with charges put in there is one with none that costs no more.** The premise is a theorem there.

With matter that hops the signs of its hops come in, and with filled waves this argument does not hold.

**2. No direction** (for the premise of `LineWeight`). Let a sheet be rough, so that the pieces of it go along all roots alike.
* `two`, `four`: **then the square and the fourth power of its steps are the same in all directions**, of space and time. So there is no preferred direction up to the fourth power. `six_not`: the sixth power sees the roots.
* So what is left of the premise is that a long sheet is rough.
-/

noncomputable section
namespace E8Action.QuietLink
open Finset

variable {ι : Type} [Fintype ι]

/-- The mean of a bill with real entries. -/
def cost (R : ι → ι → ℝ) (f : ι → ℂ) : ℝ := (∑ i, ∑ j, (R i j : ℂ) * ((starRingEnd ℂ) (f i) * f j)).re

/-- **The sizes cost no more.** -/
theorem no_less [DecidableEq ι] {R : ι → ι → ℝ} (moves : ∀ i j, i ≠ j → R i j ≤ 0) (f : ι → ℂ) : cost R (fun i => (‖f i‖ : ℂ)) ≤ cost R f := by
  unfold cost
  simp only [Complex.re_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  by_cases h : i = j
  · subst h
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq, sq]
  · refine mul_le_mul_of_nonpos_left ?_ (moves i j h)
    calc _ ≤ ‖(starRingEnd ℂ) (f i) * f j‖ := Complex.re_le_norm _
      _ = _ := by rw [norm_mul, Complex.norm_conj]

omit [Fintype ι] in
/-- **The sizes have no charge.** `turn` turns the frames, and `χ` is the phase that the charges give. -/
theorem quiet {G : Type} (turn : G → ι → ι) {χ : G → ℂ} (phase : ∀ g, ‖χ g‖ = 1) {f : ι → ℂ} (charged : ∀ g i, f (turn g i) = χ g * f i) (g : G) (i : ι) : (‖f (turn g i)‖ : ℂ) = ‖f i‖ := by
  rw [charged, norm_mul, phase, one_mul]

/-- **No charge put in costs the least.** -/
theorem least [DecidableEq ι] {G : Type} (turn : G → ι → ι) {χ : G → ℂ} (phase : ∀ g, ‖χ g‖ = 1) {R : ι → ι → ℝ} (moves : ∀ i j, i ≠ j → R i j ≤ 0) {f : ι → ℂ} (charged : ∀ g i, f (turn g i) = χ g * f i) :
    ∃ f₀ : ι → ℂ, (∀ g i, f₀ (turn g i) = f₀ i) ∧ (∑ i, ‖f₀ i‖ ^ 2 = ∑ i, ‖f i‖ ^ 2) ∧ cost R f₀ ≤ cost R f :=
  ⟨fun i => (‖f i‖ : ℂ), quiet turn phase charged, by simp, no_less moves f⟩

/-! ## The roots have no direction up to the fourth power -/

open D4Gauge

/-- How far a step goes along a root, to the power `k`, for all roots. -/
def power (k : ℕ) (x : Fin 4 → ℤ) : ℤ := ∑ r ∈ roots, dot (vec r) x ^ k

private def list : List (Fin 4 → ℤ) := [![1,1,0,0],![1,-1,0,0],![1,0,1,0],![1,0,-1,0],![1,0,0,1],![1,0,0,-1],![0,1,1,0],![0,1,-1,0],![0,1,0,1],![0,1,0,-1],![0,0,1,1],![0,0,1,-1]]

private theorem as_list (F : (Fin 4 → ℤ) → ℤ) : ∑ r ∈ roots, F (vec r) = (list.map fun v => F v + F (-v)).sum := by
  have h : roots = ({![2,2,1,1],![2,0,1,1],![2,1,2,1],![2,1,0,1],![2,1,1,2],![2,1,1,0],![1,2,2,1],![1,2,0,1],![1,2,1,2],![1,2,1,0],![1,1,2,2],![1,1,2,0],
      ![0,0,1,1],![0,2,1,1],![0,1,0,1],![0,1,2,1],![0,1,1,0],![0,1,1,2],![1,0,0,1],![1,0,2,1],![1,0,1,0],![1,0,1,2],![1,1,0,0],![1,1,0,2]} : Finset (Fin 4 → Fin 3)) := by decide +kernel
  have v (a b c d : Fin 3) : vec ![a, b, c, d] = ![(a : ℤ) - 1, (b : ℤ) - 1, (c : ℤ) - 1, (d : ℤ) - 1] := by funext i; fin_cases i <;> rfl
  rw [h]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  simp only [v, list, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Matrix.neg_cons, Matrix.neg_empty]
  norm_num
  ring

theorem two (x : Fin 4 → ℤ) : power 2 x = 12 * dot x x := by
  rw [power, as_list fun v => dot v x ^ 2]
  simp [list, dot, Fin.sum_univ_four]; ring

theorem four (x : Fin 4 → ℤ) : power 4 x = 12 * dot x x ^ 2 := by
  rw [power, as_list fun v => dot v x ^ 4]
  simp [list, dot, Fin.sum_univ_four]; ring

/-- **The sixth power sees the roots.** The two steps have the same length. -/
theorem six_not : dot ![1, 1, 1, 1] ![1, 1, 1, 1] = dot ![2, 0, 0, 0] ![2, 0, 0, 0] ∧ dot ![2, 2, 0, 0] ![2, 2, 0, 0] = 2 * dot ![2, 0, 0, 0] ![2, 0, 0, 0] ∧
    power 6 ![2, 2, 0, 0] ≠ 2 ^ 3 * power 6 ![2, 0, 0, 0] := by decide +kernel

end E8Action.QuietLink
