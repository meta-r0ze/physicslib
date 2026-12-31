import E8Action.Link.LinkPillars
import E8Action.D4Gauge

/-!
# What the link asks of a tick: that it keeps the bill, and no more

`OnePulse` takes a tick as the pulse `exp(−i H)` of one total `H`. Do the pillars of a link need this?

**1. No. They need a tick that loses nothing and keeps the bill.** `Tick H U` says this of a tick `U`.
* `pulse_is`: the pulse is one of them.
* `kept`, `refuses`, `rare`: **for each such tick the mean bill is kept for all times, the price of the numbers never changes by more than `2 B`, and large numbers are rare.** So Governor and Capacity of a link do not ask which tick it is.

**2. The pulse adds nothing to what lasts.** `one_law`: if no two waves of the total have one rate, all that keeps the bill goes together. So each such tick keeps all that the pulse keeps, the law of Gauss with it (`gauss`), and each wave of the total only turns in it (`only_turns`). **The held records are those of the total, for each tick.** Which tick it is only says how fast they turn.

So what is asked for is the kept bill, with hops and prices in it. That is Governor. A tick that is followed by its mirror has one (`MirrorTick.one_bill`). A step in ordered parts has no such bill (`E8Transitions.WhichHop.no_bill`), and no order of the roots is fair (`E8Transitions.ClockStep.only_idle`).

**3. The price of a hop is a unit and no input.** `unit`: with all prices `c` times as large, the held waves are the same and all rates are `c` times as large. So only ratios are read. `one_price`: **and a price that the silent reflections do not see is one number for all twelve silent roots.**

**Limits.** Finitely many states. In `one_law` no two rates are alike. With two alike a tick may mix the two waves.
-/

noncomputable section
namespace E8Action.AnyTick
open Finset Matrix OnePulse

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A tick that loses nothing and keeps the total. -/
structure Tick (H U : Matrix ι ι ℂ) : Prop where
  whole : Uᴴ * U = 1
  keeps : H * U = U * H

theorem pulse_is {H : Matrix ι ι ℂ} (h : Hᴴ = H) : Tick H (pulse H) := ⟨pulse_unitary h, pulse_keeps H⟩

theorem Tick.pow {H U : Matrix ι ι ℂ} (t : Tick H U) (n : ℕ) : Tick H (U ^ n) := by
  have c : H * U ^ n = U ^ n * H := (Commute.pow_right (show Commute H U from t.keeps) n).eq
  refine ⟨?_, c⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have c' : H * U ^ n = U ^ n * H := (Commute.pow_right (show Commute H U from t.keeps) n).eq
    rw [pow_succ, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (U ^ n), ih c', Matrix.one_mul, t.whole]

/-- **The mean bill is kept for all times.** -/
theorem kept {H U : Matrix ι ι ℂ} (t : Tick H U) (ψ : ι → ℂ) (n : ℕ) : mean H ((U ^ n) *ᵥ ψ) = mean H ψ := by
  have p := t.pow n
  rw [mean, mean, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, p.keeps, ← Matrix.mul_assoc, p.whole, Matrix.one_mul]

/-- **The price of the numbers never changes by more than `2 B`.** -/
theorem refuses {W M U : Matrix ι ι ℂ} (t : Tick (W + M) U) {ψ : ι → ℂ} {B : ℝ} (small : ∀ n : ℕ, ‖mean M ((U ^ n) *ᵥ ψ)‖ ≤ B) (n : ℕ) :
    ‖mean W ((U ^ n) *ᵥ ψ) - mean W ψ‖ ≤ 2 * B := by
  have k := kept t ψ n
  have s (φ : ι → ℂ) : mean (W + M) φ = mean W φ + mean M φ := by simp only [mean, add_mulVec, dotProduct_add]
  rw [s, s] at k
  have e : mean W ((U ^ n) *ᵥ ψ) - mean W ψ = mean M ψ - mean M ((U ^ n) *ᵥ ψ) := by linear_combination k
  have z := small 0
  rw [pow_zero, one_mulVec] at z
  rw [e]
  linarith [norm_sub_le (mean M ψ) (mean M ((U ^ n) *ᵥ ψ)), small n]

/-- **To be where the price is high is rare, at all times.** -/
theorem rare {M U : Matrix ι ι ℂ} {w : ι → ℝ} (t : Tick (diagonal (fun i => (w i : ℂ)) + M) U) (nonneg : ∀ i, 0 ≤ w i)
    {ψ : ι → ℂ} {B : ℝ} (small : ∀ n : ℕ, ‖mean M ((U ^ n) *ᵥ ψ)‖ ≤ B) (n : ℕ) {p : ℝ} (hp : 0 < p) :
    ∑ i with p ≤ w i, ‖((U ^ n) *ᵥ ψ) i‖ ^ 2 ≤ (∑ i, w i * ‖ψ i‖ ^ 2 + 2 * B) / p := by
  have g := refuses t small n
  set φ := (U ^ n) *ᵥ ψ
  rw [LinkPillars.mean_price, LinkPillars.mean_price, ← Complex.ofReal_sub, Complex.norm_real] at g
  have up := (le_abs_self _).trans g
  rw [le_div_iff₀ hp, sum_mul]
  calc ∑ i with p ≤ w i, ‖φ i‖ ^ 2 * p ≤ ∑ i with p ≤ w i, w i * ‖φ i‖ ^ 2 := sum_le_sum fun i hi => by
        have := (mem_filter.1 hi).2; nlinarith [sq_nonneg ‖φ i‖]
    _ ≤ ∑ i, w i * ‖φ i‖ ^ 2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => mul_nonneg (nonneg i) (sq_nonneg _)
    _ ≤ _ := by linarith

/-! ## What lasts -/

/-- What goes together with rates that all differ has no part between two of them. -/
theorem apart {e : ι → ℂ} (differ : Function.Injective e) {A : Matrix ι ι ℂ} (h : diagonal e * A = A * diagonal e) {i j : ι} (ne : i ≠ j) : A i j = 0 := by
  have := congrFun (congrFun h i) j
  rw [diagonal_mul, mul_diagonal] at this
  have z : (e i - e j) * A i j = 0 := by linear_combination this
  exact (mul_eq_zero.1 z).resolve_left (sub_ne_zero.2 fun q => ne (differ q))

theorem diag_commute {e : ι → ℂ} (differ : Function.Injective e) {A B : Matrix ι ι ℂ} (a : diagonal e * A = A * diagonal e) (b : diagonal e * B = B * diagonal e) : A * B = B * A := by
  have da : A = diagonal fun i => A i i := by
    ext i j; by_cases q : i = j
    · subst q; simp
    · rw [apart differ a q, diagonal_apply_ne _ q]
  have db : B = diagonal fun i => B i i := by
    ext i j; by_cases q : i = j
    · subst q; simp
    · rw [apart differ b q, diagonal_apply_ne _ q]
  rw [da, db, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; funext i; ring

/-- **All that keeps the bill goes together**, if no two waves of the total have one rate. The columns of `V` are the waves, and `e` their rates. -/
theorem one_law {H V V' : Matrix ι ι ℂ} {e : ι → ℂ} (inv : V' * V = 1) (inv' : V * V' = 1) (waves : H * V = V * diagonal e) (differ : Function.Injective e)
    {A B : Matrix ι ι ℂ} (a : H * A = A * H) (b : H * B = B * H) : A * B = B * A := by
  have hh : V' * H = diagonal e * V' := by
    calc V' * H = V' * (H * V) * V' := by rw [Matrix.mul_assoc, Matrix.mul_assoc, inv', Matrix.mul_one]
      _ = diagonal e * V' := by rw [waves, ← Matrix.mul_assoc, inv, Matrix.one_mul]
  have go {C : Matrix ι ι ℂ} (c : H * C = C * H) : diagonal e * (V' * C * V) = V' * C * V * diagonal e := by
    calc diagonal e * (V' * C * V) = diagonal e * V' * C * V := by simp only [Matrix.mul_assoc]
      _ = V' * (H * C) * V := by rw [← hh]; simp only [Matrix.mul_assoc]
      _ = V' * C * (H * V) := by rw [c]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [waves]; simp only [Matrix.mul_assoc]
  have k := diag_commute differ (go a) (go b)
  have back (C D : Matrix ι ι ℂ) : V * (V' * C * V * (V' * D * V)) * V' = C * D := by
    calc _ = (V * V') * C * (V * V') * D * (V * V') := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [inv']; simp
  rw [← back A B, k, back B A]

/-- **So the law of Gauss, or any reading that the total keeps, is kept by each such tick.** -/
theorem gauss {H V V' U : Matrix ι ι ℂ} {e : ι → ℂ} (inv : V' * V = 1) (inv' : V * V' = 1) (waves : H * V = V * diagonal e) (differ : Function.Injective e)
    (t : Tick H U) {g : ι → ℂ} (law : H * diagonal g = diagonal g * H) {i j : ι} (go : U i j ≠ 0) : g i = g j := by
  have h := congrFun (congrFun (one_law inv inv' waves differ law t.keeps) i) j
  rw [diagonal_mul, mul_diagonal] at h
  exact mul_right_cancel₀ go (by linear_combination h)

/-- **Each wave of the total only turns.** -/
theorem only_turns {H U : Matrix ι ι ℂ} (t : Tick H U) {ψ : ι → ℂ} {r : ℂ} (wave : H *ᵥ ψ = r • ψ) (alone : ∀ φ, H *ᵥ φ = r • φ → ∃ c : ℂ, φ = c • ψ) : ∃ c : ℂ, U *ᵥ ψ = c • ψ :=
  alone _ (by rw [mulVec_mulVec, t.keeps, ← mulVec_mulVec, wave, mulVec_smul])

/-! ## The unit -/

omit [DecidableEq ι] in
/-- **Only ratios of prices are read.** -/
theorem unit {H : Matrix ι ι ℂ} {ψ : ι → ℂ} {r c : ℂ} (hc : c ≠ 0) : (c • H) *ᵥ ψ = (c * r) • ψ ↔ H *ᵥ ψ = r • ψ := by
  rw [smul_mulVec, mul_smul]
  exact ⟨fun h => smul_right_injective _ hc h, fun h => by rw [h]⟩

open D4Gauge in
/-- The reflection of a root in a root. -/
def mirror (r x : Fin 4 → ℤ) : Fin 4 → ℤ := x - dot r x • r

open D4Gauge in
/-- **One price for all twelve silent roots**, if the reflections in them do not see it. -/
theorem one_price (f : (Fin 4 → ℤ) → ℝ) (blind : ∀ r ∈ roots, vec r 0 = 0 → ∀ x, f (mirror (vec r) x) = f x) :
    ∀ a ∈ roots, vec a 0 = 0 → ∀ b ∈ roots, vec b 0 = 0 → f (vec a) = f (vec b) := by
  have go : ∀ a ∈ roots, vec a 0 = 0 → ∀ b ∈ roots, vec b 0 = 0 → ∃ r ∈ roots, vec r 0 = 0 ∧ ∃ s ∈ roots, vec s 0 = 0 ∧ mirror (vec r) (mirror (vec s) (vec b)) = vec a := by decide +kernel
  intro a ha a0 b hb b0
  obtain ⟨r, hr, r0, s, hs, s0, e⟩ := go a ha a0 b hb b0
  rw [← e, blind r hr r0, blind s hs s0]

end E8Action.AnyTick
