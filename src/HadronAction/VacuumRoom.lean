import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-!
# How far do the filled waves give way to a whole with no colour?

Three quarks of the three colours in one place-and-spin state, with all filled lower waves, are a closed shell. For each colour it is one projector `P` on the waves that are taken. The vacuum is the projector `P₀` on the lower waves. Its bill is
`bill P = tr (T P) + ½ ∑ V x y |P x y|²`, with `T` the hops and holds and `V ≥ 0` the price of a line from `x` to `y`. The part of the colours in one cell drops out, since a whole has none.

**System: a whole together with its vacuum. Pillar: Capacity.** `Q = P − P₀` is all that is moved.
* `apart`: what `P` costs more than the vacuum is `tr (h Q) + ½ ∑ V |Q|²`, with `h` the total of one quark in the vacuum (`seen`). The second part is never negative.
* `moved`: the first part is `tr (|h| Q²)`. **So it is at least the gap `g` times what is moved, `tr Q²`.**
* `finite`: **what is moved is at most the cost over the gap.** No size of the lattice is in this. So a whole that costs a finite amount moves a finite part of the vacuum.
* `near`: what is moved between two places with a line of the price `R` or more is at most two times the cost over `R`. So with a price that grows with distance, far places are not touched together.
* `one_more`: with one more wave taken than in the vacuum, `tr Q² ≥ 1`. **So a whole costs at least the gap** for each colour (`least_cost`), and never less than the vacuum.

**What this needs.** That the vacuum is at rest in its own bill: `h` turns the lower waves down by `g` and the upper ones up by `g`, and `h` is made with `P₀` itself. A state that is not at rest in this way can be left at a gain, and then a number for a whole beside it says nothing.

**Premises.** The closed shell for a whole. The price of a line for a pair. A gap `g`: it is there if a quark in the vacuum has hold (`E8Transitions.FilledHold`).
-/

noncomputable section
namespace HadronAction.VacuumRoom
open Matrix Finset
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The bill of the lines, for all pairs of places. -/
def lines (V : ι → ι → ℝ) (Q : Matrix ι ι ℂ) : ℝ := (∑ x, ∑ y, V x y * ‖Q x y‖ ^ 2) / 2

def bill (T : Matrix ι ι ℂ) (V : ι → ι → ℝ) (P : Matrix ι ι ℂ) : ℝ := (T * P).trace.re + lines V P

/-- The total that one quark has beside the taken waves `P`. -/
def seen (T : Matrix ι ι ℂ) (V : ι → ι → ℝ) (P : Matrix ι ι ℂ) : Matrix ι ι ℂ := T + Matrix.of fun x y => (V x y : ℂ) * P x y

omit [DecidableEq ι] in
theorem lines_nonneg {V : ι → ι → ℝ} (hV : ∀ x y, 0 ≤ V x y) (Q : Matrix ι ι ℂ) : 0 ≤ lines V Q :=
  div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (hV x y) (sq_nonneg _)) (by norm_num)

/-- **What a state costs more than the vacuum.** -/
theorem apart (T : Matrix ι ι ℂ) (V : ι → ι → ℝ) {P₀ P : Matrix ι ι ℂ} (h₀ : P₀.IsHermitian) (h : P.IsHermitian) :
    bill T V P - bill T V P₀ = (seen T V P₀ * (P - P₀)).trace.re + lines V (P - P₀) := by
  have key : (∑ x, ∑ y, V x y * ‖P x y‖ ^ 2) - ∑ x, ∑ y, V x y * ‖P₀ x y‖ ^ 2 =
      2 * (((Matrix.of fun x y => (V x y : ℂ) * P₀ x y) * (P - P₀)).trace.re) + ∑ x, ∑ y, V x y * ‖(P - P₀) x y‖ ^ 2 := by
    have t : ((Matrix.of fun x y => (V x y : ℂ) * P₀ x y) * (P - P₀)).trace.re = ∑ x, ∑ y, V x y * (P₀ x y * star ((P - P₀) x y)).re := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, Complex.re_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      have e : (P - P₀) y x = star ((P - P₀) x y) := ((h.sub h₀).apply y x).symm
      rw [e, mul_assoc, Complex.re_ofReal_mul]
    rw [t, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    simp only [Matrix.sub_apply, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
    ring
  unfold bill seen lines
  rw [add_mul, trace_add, Complex.add_re, mul_sub, trace_sub, Complex.sub_re]
  linarith

/-- **What is moved is read by the size of the total.** `A` is the size of `h`: `h = A (1 − 2 P₀)`. -/
theorem moved {A P₀ P : Matrix ι ι ℂ} (same : A * P₀ = P₀ * A) (p₀ : P₀ * P₀ = P₀) (p : P * P = P) :
    (A * (1 - (2 : ℂ) • P₀) * (P - P₀)).trace = (A * ((P - P₀) * (P - P₀))).trace := by
  have c : (A * (P * P₀)).trace = (A * (P₀ * P)).trace := by
    rw [← mul_assoc, trace_mul_comm, ← mul_assoc, ← same, mul_assoc]
  have l : A * (1 - (2 : ℂ) • P₀) * (P - P₀) = A * P + A * P₀ - (2 : ℂ) • (A * (P₀ * P)) := by
    rw [mul_assoc, sub_mul, one_mul, smul_mul_assoc, mul_sub P₀, p₀, mul_sub, mul_sub, mul_smul_comm, mul_sub]
    module
  have r : A * ((P - P₀) * (P - P₀)) = A * P + A * P₀ - A * (P * P₀) - A * (P₀ * P) := by
    rw [show (P - P₀) * (P - P₀) = P * P - P * P₀ - P₀ * P + P₀ * P₀ by noncomm_ring, p, p₀]
    simp only [mul_sub, mul_add]
    abel
  rw [l, r]
  simp only [trace_sub, trace_add, trace_smul, c, smul_eq_mul]
  ring

/-- With a gap `g` the first part is at least `g` times what is moved. -/
theorem gap_reads {A Q : Matrix ι ι ℂ} {g : ℝ} (gap : (A - (g : ℂ) • 1).PosSemidef) (q : Q.IsHermitian) : g * (Q * Q).trace.re ≤ (A * (Q * Q)).trace.re := by
  have h := (gap.conjTranspose_mul_mul_same Q).trace_nonneg
  have e : (Qᴴ * (A - (g : ℂ) • 1) * Q).trace = (A * (Q * Q)).trace - (g : ℂ) * (Q * Q).trace := by
    rw [q.eq, trace_mul_comm, ← mul_assoc, mul_sub, trace_sub, trace_mul_comm]
    simp [trace_smul]
  rw [e] at h
  have r := (Complex.le_def.1 h).1
  simpa using r

variable {T : Matrix ι ι ℂ} {V : ι → ι → ℝ} {A P₀ P : Matrix ι ι ℂ} {g : ℝ}

/-- **What is moved, times the gap, and the lines of it, are at most the cost.** -/
theorem cost (h₀ : P₀.IsHermitian) (h : P.IsHermitian) (p₀ : P₀ * P₀ = P₀) (p : P * P = P)
    (rest : seen T V P₀ = A * (1 - (2 : ℂ) • P₀)) (same : A * P₀ = P₀ * A) (gap : (A - (g : ℂ) • 1).PosSemidef) :
    g * ((P - P₀) * (P - P₀)).trace.re + lines V (P - P₀) ≤ bill T V P - bill T V P₀ := by
  rw [apart T V h₀ h, rest, moved same p₀ p]
  linarith [gap_reads gap (h.sub h₀)]

/-- **What is moved is at most the cost over the gap.** -/
theorem finite (hV : ∀ x y, 0 ≤ V x y) (hg : 0 < g) (h₀ : P₀.IsHermitian) (h : P.IsHermitian) (p₀ : P₀ * P₀ = P₀) (p : P * P = P)
    (rest : seen T V P₀ = A * (1 - (2 : ℂ) • P₀)) (same : A * P₀ = P₀ * A) (gap : (A - (g : ℂ) • 1).PosSemidef) :
    ((P - P₀) * (P - P₀)).trace.re ≤ (bill T V P - bill T V P₀) / g := by
  rw [le_div_iff₀ hg]
  linarith [cost h₀ h p₀ p rest same gap, lines_nonneg hV (P - P₀)]

omit [DecidableEq ι] in
/-- What is moved is the sum over all pairs of places. -/
theorem all_pairs {Q : Matrix ι ι ℂ} (q : Q.IsHermitian) : (Q * Q).trace.re = ∑ x, ∑ y, ‖Q x y‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← q.apply y x, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- **Far places are not touched together.** -/
theorem near {R : ℝ} (hR : 0 < R) (hV : ∀ x y, 0 ≤ V x y) (hg : 0 ≤ g) (h₀ : P₀.IsHermitian) (h : P.IsHermitian) (p₀ : P₀ * P₀ = P₀) (p : P * P = P)
    (rest : seen T V P₀ = A * (1 - (2 : ℂ) • P₀)) (same : A * P₀ = P₀ * A) (gap : (A - (g : ℂ) • 1).PosSemidef) :
    ∑ x, ∑ y with R ≤ V x y, ‖(P - P₀) x y‖ ^ 2 ≤ 2 * (bill T V P - bill T V P₀) / R := by
  have c := cost h₀ h p₀ p rest same gap
  have n : 0 ≤ ((P - P₀) * (P - P₀)).trace.re := by rw [all_pairs (h.sub h₀)]; positivity
  have m : R * ∑ x, ∑ y with R ≤ V x y, ‖(P - P₀) x y‖ ^ 2 ≤ 2 * lines V (P - P₀) := by
    unfold lines
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    refine (sum_le_sum fun y hy => mul_le_mul_of_nonneg_right (mem_filter.1 hy).2 (sq_nonneg _)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ => mul_nonneg (hV x y) (sq_nonneg _)
  rw [le_div_iff₀ hR]
  nlinarith

/-- **One more wave taken: at least one is moved.** -/
theorem one_more (h₀ : P₀.IsHermitian) (h : P.IsHermitian) (p₀ : P₀ * P₀ = P₀) (p : P * P = P) (one : (P - P₀).trace.re = 1) : 1 ≤ ((P - P₀) * (P - P₀)).trace.re := by
  have s : (((1 - P) * P₀)ᴴ * ((1 - P) * P₀)).trace = P₀.trace - (P * P₀).trace := by
    have o : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, h.eq]
    have sq : (1 - P) * (1 - P) = 1 - P := by rw [sub_mul, one_mul, mul_sub, mul_one, p, sub_self, sub_zero]
    rw [conjTranspose_mul, o, h₀.eq, mul_assoc, ← mul_assoc (1 - P), sq, trace_mul_comm, mul_assoc, p₀, sub_mul, one_mul, trace_sub]
  have n := (posSemidef_conjTranspose_mul_self ((1 - P) * P₀)).trace_nonneg
  rw [s] at n
  have n' := (Complex.le_def.1 n).1
  have e : ((P - P₀) * (P - P₀)).trace = (P - P₀).trace + 2 * (P₀.trace - (P * P₀).trace) := by
    rw [sub_mul, mul_sub, mul_sub, p, p₀]
    simp only [trace_sub]
    rw [trace_mul_comm P₀ P]; ring
  rw [e, Complex.add_re, one]
  simp only [Complex.zero_re, Complex.sub_re] at n'
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.sub_re]
  linarith

/-- **A whole costs at least the gap**, for each colour. -/
theorem least_cost (hV : ∀ x y, 0 ≤ V x y) (hg : 0 < g) (h₀ : P₀.IsHermitian) (h : P.IsHermitian) (p₀ : P₀ * P₀ = P₀) (p : P * P = P)
    (rest : seen T V P₀ = A * (1 - (2 : ℂ) • P₀)) (same : A * P₀ = P₀ * A) (gap : (A - (g : ℂ) • 1).PosSemidef) (one : (P - P₀).trace.re = 1) :
    g ≤ bill T V P - bill T V P₀ := by
  have a := cost h₀ h p₀ p rest same gap
  have b := one_more h₀ h p₀ p one
  have c := lines_nonneg hV (P - P₀)
  nlinarith

end HadronAction.VacuumRoom
