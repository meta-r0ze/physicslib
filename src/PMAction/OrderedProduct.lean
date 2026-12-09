import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.NoncommRing

/-!
# An ordered product of near-identity factors (generic first-order bound)

A tick is an ordered product of factors, each the identity plus a small increment plus a smaller
remainder. This module bounds the product against the identity plus the summed increments, in any
normed ring with `‖1‖ = 1`. It is the generic step of every "the tick is `exp(-iτH)` to first
order" statement: the cubic split (`Execution.TickSplit`, which proves the four-factor case) and
the aligned-root tick (24 roots, each twice, around an on-site factor).

* `mul_step`: one factor at a time. If `‖A − (1 + a)‖ ≤ ρa`, `‖B − (1 + b)‖ ≤ ρb`, `‖a‖ ≤ α`,
  `‖b‖ ≤ β`, then `‖AB − (1 + (a + b))‖ ≤ αβ + ρa(1 + β + ρb) + (1 + α)ρb`.
* `prodRem n α ρ`: the remainder constant for `n` factors, by that recursion.
* `list_product`: for a list of factors with increments of norm `≤ α` and remainders `≤ ρ`,
  `‖Π Fᵢ − (1 + Σ aᵢ)‖ ≤ prodRem n α ρ`.
* `prodRem_scale`: with increments `t Aᵢ` and remainders `ρ t²` (`0 ≤ t ≤ 1`), the remainder is at
  most `prodRem n α ρ · t²`: the product is `1 + t Σ Aᵢ` up to second order in the tick.
-/

namespace PMAction.OrderedProduct

variable {R : Type*} [NormedRing R] [NormOneClass R]

/-- **One factor at a time.** -/
lemma mul_step {A B a b : R} {ρa ρb α β : ℝ} (hA : ‖A - (1 + a)‖ ≤ ρa)
    (hB : ‖B - (1 + b)‖ ≤ ρb) (ha : ‖a‖ ≤ α) (hb : ‖b‖ ≤ β) :
    ‖A * B - (1 + (a + b))‖ ≤ α * β + ρa * (1 + β + ρb) + (1 + α) * ρb := by
  have e : A * B - (1 + (a + b)) = a * b + (A - (1 + a)) * B + (1 + a) * (B - (1 + b)) := by
    noncomm_ring
  have hα : 0 ≤ α := (norm_nonneg _).trans ha
  have hρa : 0 ≤ ρa := (norm_nonneg _).trans hA
  have hBn : ‖B‖ ≤ 1 + β + ρb := by
    have : B = (1 + b) + (B - (1 + b)) := by abel
    rw [this]
    have h1b : ‖1 + b‖ ≤ 1 + β := (norm_add_le (1 : R) b).trans (by rw [norm_one]; linarith)
    linarith [norm_add_le (1 + b) (B - (1 + b))]
  have h1a : ‖1 + a‖ ≤ 1 + α := (norm_add_le (1 : R) a).trans (by rw [norm_one]; linarith)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_
  · exact (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) hα)
  · exact (norm_mul_le _ _).trans (mul_le_mul hA hBn (norm_nonneg _) hρa)
  · exact (norm_mul_le _ _).trans (mul_le_mul h1a hB (norm_nonneg _) (by linarith))

/-- The remainder constant for `n` factors. -/
def prodRem : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, α, ρ => α * (n * α) + ρ * (1 + n * α + prodRem n α ρ) + (1 + α) * prodRem n α ρ

lemma prodRem_nonneg (n : ℕ) {α ρ : ℝ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ) : 0 ≤ prodRem n α ρ := by
  induction n with
  | zero => simp [prodRem]
  | succ n ih =>
    simp only [prodRem]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    positivity

omit [NormOneClass R] in
/-- The summed increments have norm at most `n α`. -/
lemma sum_norm_le (L : List (R × R)) {α : ℝ} (hA : ∀ p ∈ L, ‖p.2‖ ≤ α) :
    ‖(L.map Prod.snd).sum‖ ≤ L.length * α := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have h1 := hA p List.mem_cons_self
    have h2 := ih fun q hq => hA q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    linarith [norm_add_le p.2 (L.map Prod.snd).sum]

/-- **The ordered product of near-identity factors.** -/
theorem list_product (L : List (R × R)) {α ρ : ℝ}
    (hF : ∀ p ∈ L, ‖p.1 - (1 + p.2)‖ ≤ ρ) (hA : ∀ p ∈ L, ‖p.2‖ ≤ α) :
    ‖(L.map Prod.fst).prod - (1 + (L.map Prod.snd).sum)‖ ≤ prodRem L.length α ρ := by
  induction L with
  | nil => simp [prodRem]
  | cons p L ih =>
    have hF' : ∀ q ∈ L, ‖q.1 - (1 + q.2)‖ ≤ ρ := fun q hq => hF q (List.mem_cons_of_mem _ hq)
    have hA' : ∀ q ∈ L, ‖q.2‖ ≤ α := fun q hq => hA q (List.mem_cons_of_mem _ hq)
    have hsum := sum_norm_le L hA'
    have h := mul_step (hF p (List.mem_cons_self)) (ih hF' hA') (hA p List.mem_cons_self) hsum
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons, prodRem]
    exact h

/-- **Second order in the tick.** With increments `t Aᵢ` (`‖Aᵢ‖ ≤ α`) and remainders `ρ t²`,
`0 ≤ t ≤ 1`, the constant scales as `t²`. -/
theorem prodRem_scale (n : ℕ) {α ρ t : ℝ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    prodRem n (α * t) (ρ * t ^ 2) ≤ prodRem n α ρ * t ^ 2 := by
  induction n with
  | zero => simp [prodRem]
  | succ n ih =>
    simp only [prodRem]
    have hK := prodRem_nonneg n hα hρ
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hKt := prodRem_nonneg n (mul_nonneg hα ht) (mul_nonneg hρ (sq_nonneg t))
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have hat : α * t ≤ α := by nlinarith
    -- each term
    have e1 : α * t * (n * (α * t)) = α * (n * α) * t ^ 2 := by ring
    have h2 : ρ * t ^ 2 * (1 + n * (α * t) + prodRem n (α * t) (ρ * t ^ 2)) ≤
        ρ * (1 + n * α + prodRem n α ρ) * t ^ 2 := by
      have : 1 + n * (α * t) + prodRem n (α * t) (ρ * t ^ 2) ≤ 1 + n * α + prodRem n α ρ := by
        have h1 : n * (α * t) ≤ n * α := mul_le_mul_of_nonneg_left hat hn
        have h3 : prodRem n α ρ * t ^ 2 ≤ prodRem n α ρ := by nlinarith
        linarith
      have h4 := mul_le_mul_of_nonneg_left this (mul_nonneg hρ (sq_nonneg t))
      linarith
    have h3 : (1 + α * t) * prodRem n (α * t) (ρ * t ^ 2) ≤ (1 + α) * prodRem n α ρ * t ^ 2 := by
      have h5 : (1 + α * t) * prodRem n (α * t) (ρ * t ^ 2) ≤ (1 + α) * (prodRem n α ρ * t ^ 2) :=
        mul_le_mul (by linarith) ih hKt (by linarith)
      linarith
    nlinarith [e1, h2, h3]

end PMAction.OrderedProduct
