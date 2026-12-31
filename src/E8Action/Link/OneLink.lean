import E8Action.Link.OnePulse

/-!
# A bound for one link by itself

`LinkPillars.few_at_all_times` has the bound of all other terms in it, and this grows with the region. Here one link is taken out. The total is `P + N + R`:
* `P` is the price of its number,
* `N` are the terms that change its number: the hops along it and the rounds that go through it,
* `R` is all the rest of the world.

* `quiet`: a state where the link has the number zero gets nothing from `P` and nothing from `N` in the mean.
* `one_link`: **the mean price on the link is at most `b` and what the state costs over a quiet one, at all times.** `b` is the bound of the few terms at this link. Neither of the two grows with the region: a far piece of the world adds the same to both bills.

**What `rest` asks.** The rest of the world has its least bill in a state where the link has the number zero. The rest sees this number as one charge too much at one end and one too little at the other. So this says that the world costs no less with such a pair put in than without it.
**For links and rounds alone this is a theorem** (`QuietLink.least`). With matter that hops it is a premise: the filled waves have signs of their own.
-/

noncomputable section
namespace E8Action.OneLink
open Matrix OnePulse Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem mean_add (A B : Matrix ι ι ℂ) (φ : ι → ℂ) : mean (A + B) φ = mean A φ + mean B φ := by simp only [mean, add_mulVec, dotProduct_add]

/-- **A state with the number zero** gets nothing from the price and nothing from what changes the number. -/
theorem quiet {N : Matrix ι ι ℂ} {num : ι → ℤ} {p : ℤ → ℝ} (free : p 0 = 0) (changes : ∀ i j, num i = num j → N i j = 0) {φ : ι → ℂ} (zero : ∀ i, φ i ≠ 0 → num i = 0) :
    mean (diagonal fun i => (p (num i) : ℂ)) φ = 0 ∧ mean N φ = 0 := by
  constructor
  · refine sum_eq_zero fun i _ => ?_
    rw [mulVec_diagonal]
    by_cases h : φ i = 0
    · simp [h]
    · simp [zero i h, free]
  · refine sum_eq_zero fun i _ => ?_
    by_cases h : φ i = 0
    · simp [h]
    · have : (N *ᵥ φ) i = 0 := sum_eq_zero fun j _ => by
        by_cases g : φ j = 0
        · simp [g]
        · simp [changes i j ((zero i h).trans (zero j g).symm)]
      rw [this, mul_zero]

/-- **The price on one link has a bound that does not grow with the region.** `φ` is the quiet state. -/
theorem one_link {N R : Matrix ι ι ℂ} {num : ι → ℤ} {p : ℤ → ℝ} (h : (diagonal (fun i => (p (num i) : ℂ)) + (N + R))ᴴ = diagonal (fun i => (p (num i) : ℂ)) + (N + R))
    (free : p 0 = 0) (changes : ∀ i j, num i = num j → N i j = 0) {ψ φ : ι → ℂ} (zero : ∀ i, φ i ≠ 0 → num i = 0) {b : ℝ} (n : ℕ)
    (near : -b ≤ (mean N ((pulse (diagonal (fun i => (p (num i) : ℂ)) + (N + R)) ^ n) *ᵥ ψ)).re)
    (rest : (mean R φ).re ≤ (mean R ((pulse (diagonal (fun i => (p (num i) : ℂ)) + (N + R)) ^ n) *ᵥ ψ)).re) :
    (mean (diagonal fun i => (p (num i) : ℂ)) ((pulse (diagonal (fun i => (p (num i) : ℂ)) + (N + R)) ^ n) *ᵥ ψ)).re ≤
      (mean (diagonal (fun i => (p (num i) : ℂ)) + (N + R)) ψ).re - (mean (diagonal (fun i => (p (num i) : ℂ)) + (N + R)) φ).re + b := by
  obtain ⟨a, c⟩ := quiet free changes zero
  have k := congrArg Complex.re (mean_kept h ψ n)
  rw [← k, mean_add _ (N + R) φ, mean_add N R φ, a, c, mean_add _ (N + R), mean_add N R]
  simp only [Complex.add_re, zero_add]
  linarith

end E8Action.OneLink
