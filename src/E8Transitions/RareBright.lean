import E8Transitions.Brightest
import Mathlib.Data.Sym.Card

/-!
# Can light run away? Count the states

`FallInStep` is for events with no memory of the phase, and `Brightest` for weak light. Here is the case that was open: many places for a pair, often full, and events that keep the phase. The exchange is then not linear in the amplitudes of the waves. **But it is linear in the states of the whole world, and it loses nothing.** So count these states.

**The states.** `W` waves of light that are alike, and places that hold one pair of matter or none. A pair takes two units of light. So `k` units in all are kept. A state says which places are full and how many units each wave has (`World`).

**1. What does not grow** (`chance_kept`). Let no state have a chance above `c` at the start, and no mix of states either. Then this holds after each step that loses nothing. So a set of `n` states has the chance `c n` at most, at each time.

**2. Bright states are rare** (`bright_few`). Of all states, the part with `b` units or more in one given wave is `r^b` at most, with `r = k/(k + W − 1)`. Each unit more makes them fewer by the same factor.

**3. So light does not run away** (`never_runs`). The chance for `b` units in one wave is `s r^b` at most. `s` says how special the start is: it is `1` if all states are alike, and `c` times their number in general. **This holds at each time, for each strength, for any number of full places, and with all phases kept.** `any_wave`: for all `W` waves together it is `W` times this. The step can be followed by any change of names, so this is also for each mix of the waves.

**4. What is left** (`back`). A step can be run back. So for each bright state there is a start that leads to it, and this start is as special as the bright state. **Growth can not make light bright. It can only bring out what was in the start.**

**Limits.** A finite part of the world, with the waves alike in their bill. The places take two units each. The sum of the units is kept.
-/

noncomputable section
namespace E8Transitions.RareBright
open Finset Matrix Brightest

/-! ## 1. What does not grow -/

section Any
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The chance to find one of the states of `T`, if the world is `M`. -/
def chance (M : Matrix ι ι ℂ) (T : Finset ι) : ℝ := ∑ i ∈ T, holds M (Pi.single i 1)

theorem holds_one (M : Matrix ι ι ℂ) (i : ι) : holds M (Pi.single i 1) = (M i i).re := by
  simp [holds]

/-- **A few states never get a great chance.** -/
theorem chance_kept {M U : Matrix ι ι ℂ} (lost : U * Uᴴ = 1) {c : ℝ} (most : ∀ x, holds M x ≤ c * size x) (T : Finset ι) : chance (U * M * Uᴴ) T ≤ c * T.card := by
  have one : ∀ i : ι, size (Pi.single i (1 : ℂ)) = 1 := fun i => by simp [size]
  calc chance (U * M * Uᴴ) T ≤ ∑ _i ∈ T, c := sum_le_sum fun i _ => (never_brighter lost most _).trans_eq (by rw [one, mul_one])
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- **Each state has a start that leads to it**, and this start is one state too. -/
theorem back {U : Matrix ι ι ℂ} (lost : U * Uᴴ = 1) (i : ι) : ∃ x : ι → ℂ, size x = 1 ∧ U *ᵥ x = Pi.single i 1 := by
  refine ⟨Uᴴ *ᵥ Pi.single i 1, ?_, by rw [mulVec_mulVec, lost, one_mulVec]⟩
  unfold size
  rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, lost, one_mulVec]
  simp
end Any

/-! ## 2. Bright states are rare -/

section Count
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The ways to put `k` units in the waves. -/
def ways (w k : ℕ) : ℕ := w.multichoose k

theorem ways_card (k : ℕ) : Fintype.card (Sym W k) = ways (Fintype.card W) k := Sym.card_sym_eq_multichoose W k

/-- One unit less. -/
theorem one_less (w k : ℕ) : (k + 1) * ways (w + 1) (k + 1) = (w + 1 + k) * ways (w + 1) k := by
  unfold ways
  rw [Nat.multichoose_eq, Nat.multichoose_eq, show w + 1 + (k + 1) - 1 = (w + k) + 1 by omega, show w + 1 + k - 1 = w + k by omega]
  have h := Nat.add_one_mul_choose_eq (w + k) k
  have e : w + k + 1 = w + 1 + k := by omega
  rw [← e]; linarith

/-- How full the waves are: `k` units on `w` waves. -/
def full (w k : ℕ) : ℝ := k / (k + w)

theorem full_mono {w k k' : ℕ} (h : k ≤ k') : full w k ≤ full w k' := by
  unfold full
  rcases Nat.eq_zero_or_pos k with rfl | p
  · simp; positivity
  · have a : (0 : ℝ) < k := by exact_mod_cast p
    have b : (k : ℝ) ≤ k' := by exact_mod_cast h
    have z : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [(Nat.cast_nonneg w : (0 : ℝ) ≤ w)]

theorem full_low (w k : ℕ) : 0 ≤ full w k := by unfold full; positivity

/-- **`b` units less leave fewer ways, by the same factor for each.** -/
theorem ways_fall (w b j : ℕ) {k : ℕ} (h : j + b ≤ k) : (ways (w + 1) j : ℝ) ≤ full w k ^ b * ways (w + 1) (j + b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    refine (ih (by omega)).trans ?_
    rw [pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (full_low _ _) _)
    have e : ((j + b : ℕ) + 1 : ℝ) * ways (w + 1) (j + b + 1) = (w + 1 + (j + b : ℕ)) * ways (w + 1) (j + b) := by exact_mod_cast one_less w (j + b)
    have p : (0 : ℝ) < w + 1 + (j + b : ℕ) := by positivity
    have f : full w (j + b + 1) ≤ full w k := full_mono (by omega)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right f (Nat.cast_nonneg _))
    unfold full
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
    rw [show j + (b + 1) = j + b + 1 from rfl]
    push_cast at *
    linarith

/-- Of the ways to put `k` units, those with `b` or more in the wave `v` are as many as the ways to put `k − b`, at most. -/
theorem bright_card (v : W) (b k : ℕ) (h : b ≤ k) : (univ.filter fun s : Sym W k => b ≤ Multiset.count v (s : Multiset W)).card ≤ ways (Fintype.card W) (k - b) := by
  rw [← ways_card, ← card_univ]
  refine card_le_card_of_surjOn (fun t : Sym W (k - b) => (⟨(t : Multiset W) + Multiset.replicate b v, by rw [Multiset.card_add, Multiset.card_replicate, show Multiset.card (t : Multiset W) = k - b from t.2]; omega⟩ : Sym W k)) fun s hs => ?_
  have c : b ≤ Multiset.count v (s : Multiset W) := by simpa using hs
  have r := Multiset.le_count_iff_replicate_le.1 c
  refine ⟨⟨(s : Multiset W) - Multiset.replicate b v, by rw [Multiset.card_sub r, Multiset.card_replicate, show Multiset.card (s : Multiset W) = k from s.2]⟩, mem_coe.2 (mem_univ _), ?_⟩
  exact Subtype.ext (Multiset.sub_add_cancel r)

variable (W) in
/-- **The states of light and matter**: which places are full, and the units that are left, in the waves. -/
abbrev World (P : Type*) [Fintype P] [DecidableEq P] (k : ℕ) := Σ F : {F : Finset P // 2 * F.card ≤ k}, Sym W (k - 2 * F.1.card)

variable {P : Type*} [Fintype P] [DecidableEq P] {k : ℕ}

/-- The states with `b` units or more in the wave `v`. -/
def bright (v : W) (b : ℕ) : Finset (World W P k) := univ.filter fun s => b ≤ Multiset.count v (s.2 : Multiset W)

/-- **Bright states are rare**, with any number of places. -/
theorem bright_few (v : W) (b : ℕ) : ((bright v b : Finset (World W P k)).card : ℝ) ≤ full (Fintype.card W - 1) k ^ b * Fintype.card (World W P k) := by
  obtain ⟨w, hw⟩ : ∃ w, Fintype.card W = w + 1 := ⟨Fintype.card W - 1, by have := Fintype.card_pos_iff.2 ⟨v⟩; omega⟩
  have split : (bright v b : Finset (World W P k)) = univ.sigma fun F : {F : Finset P // 2 * F.card ≤ k} => univ.filter fun s : Sym W (k - 2 * F.1.card) => b ≤ Multiset.count v (s : Multiset W) := by ext ⟨F, s⟩; simp [bright]
  rw [split, card_sigma, Fintype.card_sigma, hw, Nat.add_sub_cancel]
  push_cast
  rw [mul_sum]
  refine sum_le_sum fun F _ => ?_
  by_cases h : b ≤ k - 2 * F.1.card
  · refine (Nat.cast_le.2 (bright_card v b _ h)).trans ?_
    rw [ways_card, hw]
    have := ways_fall w b (k - 2 * F.1.card - b) (k := k) (by omega)
    rwa [Nat.sub_add_cancel h] at this
  · have e : (univ.filter fun s : Sym W (k - 2 * F.1.card) => b ≤ Multiset.count v (s : Multiset W)) = ∅ := filter_eq_empty_iff.2 fun s _ c => h (by
      have := Multiset.count_le_card v (s : Multiset W)
      rw [show Multiset.card (s : Multiset W) = k - 2 * F.1.card from s.2] at this; omega)
    rw [e, card_empty, Nat.cast_zero]
    exact mul_nonneg (pow_nonneg (full_low _ _) _) (Nat.cast_nonneg _)

/-! ## 3. Light does not run away -/

/-- **Light does not run away.** `U` is what happens in any number of ticks, at any strength, with all phases. `c` is the most that a state has at the start. -/
theorem never_runs {M U : Matrix (World W P k) (World W P k) ℂ} (lost : U * Uᴴ = 1) {c : ℝ} (hc : 0 ≤ c) (most : ∀ x, holds M x ≤ c * size x) (v : W) (b : ℕ) :
    chance (U * M * Uᴴ) (bright v b) ≤ c * Fintype.card (World W P k) * full (Fintype.card W - 1) k ^ b :=
  (chance_kept lost most _).trans ((mul_le_mul_of_nonneg_left (bright_few v b) hc).trans_eq (by ring))

/-- In whichever wave. -/
theorem any_wave {M U : Matrix (World W P k) (World W P k) ℂ} (lost : U * Uᴴ = 1) {c : ℝ} (hc : 0 ≤ c) (most : ∀ x, holds M x ≤ c * size x) (b : ℕ) :
    ∑ v, chance (U * M * Uᴴ) (bright v b) ≤ Fintype.card W * (c * Fintype.card (World W P k) * full (Fintype.card W - 1) k ^ b) := by
  refine (sum_le_sum fun v _ => never_runs lost hc most v b).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]

omit [DecidableEq W] in
/-- The factor is below one as soon as there are two waves, so a great brightness has a chance as small as one likes. -/
theorem falls_off (two : 2 ≤ Fintype.card W) (k : ℕ) : Filter.Tendsto (fun b : ℕ => full (Fintype.card W - 1) k ^ b) Filter.atTop (nhds 0) := by
  refine tendsto_pow_atTop_nhds_zero_of_lt_one (full_low _ _) ?_
  have : (1 : ℝ) ≤ (Fintype.card W - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card W - 1)
  unfold full
  rw [div_lt_one (by positivity)]; linarith
end Count

end E8Transitions.RareBright
