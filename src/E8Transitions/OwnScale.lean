import E8Transitions.LoadResponse
import E8Transitions.ShareLaw
import PersistenceMechanics.KeptMove

/-!
# The share is a scale and not a wait

`LoadedHop` reads the free share `f` as the chance that a site is free, so that a term of the bill has to wait. This module asks if anything in the machine waits, and what else gives the same factors.

**1. In the native machine nothing waits.**
* `moves_blind`, `never_waits`: where the content of a slot goes does not depend on what is in any other slot. So each move takes place at each tick, at each load. The event "the site is free for this move" is always true, and its chance is `1`.
* `side_by_side`: two records with no coupling between them have a joint update that is the product. Each turns as if it were alone, also at one site.
* `waits_iff`: a step that can be refused, and loses nothing, is `PersistenceMechanics.KeptMove.kept`. It takes place exactly if a reading that has to stay does stay. **So the only event here that is like "free" is: the step can be paid.** `KeptMove` does not say which reading, and no module of the machine has such a step at a loaded site.
* `vacancy_kept`: read as "all slots of the site are empty", with sites that do not depend on each other, an even share can not change (found in a review of this library, Codex).

**So the chance to be free is an added reading. No update in the repo has it.**

**2. One premise that gives all factors.** Let a loaded site have a clock factor `N` and cells of the length `b`, and let **the bill count the same for each own volume and own time**, as in `LoadResponse.in_own_units`. In `d` directions a term has the factor

| Term | Factor | In three directions, `b = 1/N`, `N = f` |
| --- | --- | --- |
| Rest | `N` | `f` |
| A hop, one difference over a cell | `N/b` | `f²` |
| The number of a link: `n` units through a face `b^(d−1)` | `N b^(2−d)` | `f²` |
| The flux of a loop: a phase over `b²` | `N b^(d−4)` | `f²` |

* `together_iff`: **the two prices of a link have one factor exactly in three directions.** `as_a_hop`: then it is the factor of a hop, for each `N` and `b`. So light keeps the speed of matter, `α` stays, and the links follow the hop (`OneShare.links_follow`), with no count of free sites. E8 has three directions of space (`Space.place`).
* `share_factors`: with `b = 1/N`, which `ShareLaw.ripple_iff` has for small loads, the factors are those of `LoadedHop`, and the square for both prices that the count of free sites could not give (`FreeShare.three_less`).

**So the share is better read as the scale of a site, its clock over that of an empty one, and not as a wait.** `f` is then no chance, and what is said on the mean wait (`FreeShare.mean_wait`) and on neighbours (`FreeShare.apart`) is about the other reading. Clocks, light, red shift and the bill of lines need the factors only.

**What this does not give.**
* The premise is not derived from an update. `OneMeasure` says what asks for it: for matter the clock of one record, for light its speed, for the depth that depths add up.
* `mass_grows`: the mass of a record in prices of a hop is still `m b`. So the drift of the far pull (`FreeShare.far_drifts`) is not touched.
* What holds `N` and `b` at a site is open, as before. The spatial law does not see a common factor (`common_blind`).

**Premises.** Smooth fields over a cell in 2. The bill of a link is of second order in number and flux.
-/

noncomputable section
namespace E8Transitions.OwnScale
open Finset

/-! ## 1. Nothing waits -/

section Native
open E8Action.NativeCarrierState E8Action.NativeCarrierProtocol
variable {X A : Type*} [DecidableEq X]

/-- **Each content goes its way**, for each number of ticks, whatever else is there. -/
theorem moves_blind (o : X) (e : Equiv.Perm X) (n : ℕ) (s : Config X A) : (tick o e)^[n] s = s ∘ (lookup o e)^[n] := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, Function.iterate_succ']; rfl

/-- **So no load holds it up**: two worlds with the same content at one slot have the same content where it goes. -/
theorem never_waits (o : X) (e : Equiv.Perm X) (n : ℕ) (s t : Config X A) (p : X × E8Action.NativeCarrierState.C) (same : s ((lookup o e)^[n] p) = t ((lookup o e)^[n] p)) :
    (tick o e)^[n] s p = (tick o e)^[n] t p := by
  rw [moves_blind, moves_blind]; exact same

/-- An empty world stays empty, and only an empty one gets empty. -/
theorem empty_iff (o : X) (e : Equiv.Perm X) (n : ℕ) (s : Config X Bool) : (∀ p, (tick o e)^[n] s p = false) ↔ ∀ p, s p = false := by
  rw [moves_blind]
  constructor
  · intro h p
    obtain ⟨q, rfl⟩ := ((lookup o e).bijective.iterate n).2 p
    exact h q
  · intro h p; exact h _

/-- **The chance of an even vacancy is kept.** With sites that do not depend on each other the chance that all are empty is `f^(card X)` before and `g^(card X)` after (`LoadedHop.all_free`). By `empty_iff` the two are one event, and this is what is put in. -/
theorem vacancy_kept {X : Type*} [Fintype X] [Nonempty X] {f g : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (one_event : f ^ Fintype.card X = g ^ Fintype.card X) : f = g :=
  (pow_left_inj₀ hf hg Fintype.card_ne_zero).1 one_event
end Native

/-- **Two records side by side**: the joint update of two parts with no coupling moves each as if it were alone. -/
theorem side_by_side {ι κ : Type*} [Fintype ι] [Fintype κ] (U : Matrix ι ι ℂ) (V : Matrix κ κ ℂ) (ψ : ι → ℂ) (χ : κ → ℂ) (i : ι) (k : κ) :
    ∑ j, ∑ l, U i j * V k l * (ψ j * χ l) = (∑ j, U i j * ψ j) * ∑ l, V k l * χ l := by
  rw [sum_mul_sum]; exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

/-- **When a step that can be refused takes place.** -/
theorem waits_iff {S R : Type*} [DecidableEq R] (step : S → S) (reading : S → R) (s : S) (moves : step s ≠ s) :
    PersistenceMechanics.KeptMove.kept step reading s = step s ↔ reading (step s) = reading s := by
  unfold PersistenceMechanics.KeptMove.kept
  split_ifs with h
  · simp [h]
  · simp [h, moves.symm]

/-! ## 2. The factors of a site with its own scale -/

/-- The factor of a term with the power `k` of the length of a cell: in `d` directions the bill for an own volume `b^d` and the own time `N`. -/
def factor (N b : ℝ) (k : ℤ) : ℝ := N * b ^ k

/-- The number of a link: `n` units through a face `b^(d-1)` have the density `(n/b^(d-1))²`. -/
theorem number_factor {b : ℝ} (hb : b ≠ 0) (N : ℝ) (d : ℤ) (n : ℝ) : N * b ^ d * (n / b ^ (d - 1)) ^ 2 = factor N b (2 - d) * n ^ 2 := by
  rw [factor, div_pow, ← zpow_natCast (b ^ (d - 1)), ← zpow_mul]
  have : b ^ (2 - d) = b ^ d / b ^ ((d - 1) * (2 : ℕ)) := by rw [← zpow_sub₀ hb]; congr 1; push_cast; ring
  rw [this]; ring

/-- The flux of a loop: a phase `θ` over the face `b²` of the loop has the density `(θ/b²)²`. -/
theorem flux_factor {b : ℝ} (hb : b ≠ 0) (N : ℝ) (d : ℤ) (θ : ℝ) : N * b ^ d * (θ / b ^ (2 : ℤ)) ^ 2 = factor N b (d - 4) * θ ^ 2 := by
  rw [factor, div_pow, ← zpow_natCast (b ^ (2 : ℤ)), ← zpow_mul]
  have : b ^ (d - 4) = b ^ d / b ^ ((2 : ℤ) * (2 : ℕ)) := by rw [← zpow_sub₀ hb]; congr 1
  rw [this]; ring

/-- **The two prices of a link go together exactly in three directions.** -/
theorem together_iff {N b : ℝ} (hN : N ≠ 0) (b0 : 0 < b) (b1 : b ≠ 1) (d : ℤ) : factor N b (2 - d) = factor N b (d - 4) ↔ d = 3 := by
  unfold factor
  rw [mul_right_inj' hN, zpow_right_inj₀ b0 b1]
  omega

/-- **Then both have the factor of a hop**, for each clock and each length. -/
theorem as_a_hop (N : ℝ) {b : ℝ} : factor N b (2 - 3) = N / b ∧ factor N b (3 - 4) = N / b := by
  constructor <;> (unfold factor; norm_num [zpow_neg_one]; rfl)

/-- **The factors of `LoadedHop`**: rest, hop, number and flux, for a length that is one over the clock. -/
theorem share_factors {f : ℝ} (hf : 0 < f) : factor f (1 / f) 0 = f ∧ f / (1 / f) = f ^ 2 ∧ factor f (1 / f) (2 - 3) = f ^ 2 ∧ factor f (1 / f) (3 - 4) = f ^ 2 := by
  have h := as_a_hop f (b := 1 / f)
  have e : f / (1 / f) = f ^ 2 := by field_simp
  exact ⟨by simp [factor], e, h.1.trans e, h.2.trans e⟩

/-- **The pull stays**: with the factor of a hop for both prices, the number `α` of the links is that of an empty place. -/
theorem alpha_stays {e c N b : ℝ} (hN : 0 < N) (hb : 0 < b) : OneNumber.alpha (e * (N / b)) (c * (N / b)) = OneNumber.alpha e c := by
  have := Real.pi_pos.ne'
  have s : √2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  unfold OneNumber.alpha
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · field_simp

/-- What is left: the mass in prices of a hop grows with the length of a cell. -/
theorem mass_grows {m N b : ℝ} (hN : N ≠ 0) (hb : b ≠ 0) : N * m / (N / b) = m * b := by field_simp

/-- **A common factor of all shares is not seen by the law in space.** -/
theorem common_blind {X : Type*} [Fintype X] [DecidableEq X] (e : Fin 3 → Equiv.Perm X) {f : X → ℝ} {c : ℝ} (hc : 0 < c) (hf : ∀ x, 0 < f x) (x : X) :
    E8Action.ResponseLaw.lap e (fun y => ShareLaw.depth (c * f y)) x = E8Action.ResponseLaw.lap e (fun y => ShareLaw.depth (f y)) x := by
  have : (fun y => ShareLaw.depth (c * f y)) = fun y => ShareLaw.depth c + ShareLaw.depth (f y) := by
    funext y; unfold ShareLaw.depth; rw [Real.log_mul hc.ne' (hf y).ne']; ring
  rw [this]
  simp only [E8Action.ResponseLaw.lap, E8Action.ResponseLaw.summand]
  exact sum_congr rfl fun y _ => by ring

end E8Transitions.OwnScale
