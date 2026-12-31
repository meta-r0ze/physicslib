import E8Action.Link.TickTransfer
import E8Action.Link.LinkPillars
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# The price of a number is made by the reading of the triangles

A link is three systems, as a nucleon and a fermion are: **A** the room that it has, **B** the record in it, **C** its interface.

| Pillar | A. The room: the triangles that are read | B. The record: the number `n` | C. The interface: the hop that writes |
| --- | --- | --- | --- |
| Protocol | To compare two routes is one event (`LoopReading.one_event`) | The law of Gauss after each tick (`LinkWorld.pulse_law`) | A hop has to write its link (`LinkWorld.must_write`) |
| Map | A reader for each state that the link moves (`E8Transitions.ChannelReaders`) | `n`, with an angle as its partner. The two ends read `n` and `−n` (`LinkPillars.ends_read`) | One unit for one hop (`LinkPillars.hop_writes`) |
| Margin | A flag is between zero and one (`Readers.flag_range`) | Two numbers differ by one at least (`LinkPillars.one_apart`) | The even part of a hop is `1` or `−1` of the odd one, and nothing between (`E8Transitions.RootHop.even_forced`) |
| Toll | One flag counts one | **Made by A** (`toll`) | One price for a hop, alike in all twelve directions (`AnyTick.one_price`). It is a unit (`AnyTick.unit`) |
| Governor | A new step clears the flags (`E8Action.ReturnFlag`) | The price of all numbers has a bound for all times (`OnePulse.field_refuses`) | The bill is kept, so a hop is paid by the links (`OnePulse.pulse_keeps`) |
| Capacity | How many readers: one for each state | Large numbers are rare (`rare`), for each link by itself (`OneLink.one_link`) | One place in each wave (`E8Transitions.Filling`) |

**The Toll of B is no premise of its own.** A step weighs each value of a link by the triangles that are read. A number is a way to wind over these values, and `TickTransfer.transfer` gives its rate.

* `toll`: **no number costs nothing, and each other one costs more than nothing**, for each weight that leaves no value out.
* `back`: `n` and `−n` cost the same.
* `least`: so there is a least price `q`, if the values are finite in number.
* `as_many`: there are as many numbers as values. **So the number asks for no slot of its own**: it is how the value of the link winds, and value and number are two readings of one thing.
* `rare`: **this is all that Capacity asks for.** The chance to be where the price is `p` or more is at most `(w + 2 B)/p`. The form `q n²/2` is not used.
* That form is the one of a weak flux, `CoupledStep.price`. For large numbers the price goes up more slowly.

**What the table rests on.** A tick that keeps a bill with hops and prices in it (`AnyTick`). A tick and its mirror do (`MirrorTick`). And that the phase of a state in a round is a part of its record. Then each state reads for itself, for one with no reader drifts (`E8Transitions.ChannelReaders.unread_drifts`).

**Limits.** The values of a link are finite in number and commute here. For colour the mean of a kind takes the place of `winding`.
-/

noncomputable section
namespace E8Action.PriceFromReading
open Finset Matrix OnePulse TickTransfer

section reading
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **As many numbers as values.** -/
theorem as_many : Nat.card (AddChar G ℂ) = Nat.card G := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]

/-- The weights with no winding. -/
def all (w : G → ℝ) : ℝ := ∑ e, w e

/-- The rate of a winding in one step: two triangles are read. -/
def price (w : G → ℝ) (χ : AddChar G ℂ) : ℝ := -2 * Real.log (‖winding (fun e => (w e : ℂ)) χ‖ / all w)

theorem all_pos {w : G → ℝ} (pos : ∀ e, 0 < w e) : 0 < all w := sum_pos (fun e _ => pos e) ⟨0, mem_univ _⟩

theorem none (w : G → ℝ) (pos : ∀ e, 0 < w e) : price w 1 = 0 := by
  have a := all_pos pos
  have h : winding (fun e => (w e : ℂ)) 1 = ((all w : ℝ) : ℂ) := by simp [winding, all]
  rw [price, h, Complex.norm_real, Real.norm_of_nonneg a.le, div_self a.ne', Real.log_one, mul_zero]

/-- A winding loses some of the weight. -/
theorem less {w : G → ℝ} (pos : ∀ e, 0 < w e) {χ : AddChar G ℂ} (h : χ ≠ 1) : ‖winding (fun e => (w e : ℂ)) χ‖ < all w := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, χ x ≠ 1 := by
    by_contra c; push Not at c; exact h (by ext x; simpa using c x)
  have n1 (e : G) : ‖χ e‖ = 1 := AddChar.norm_apply χ e
  have split : winding (fun e => (w e : ℂ)) χ = ((w 0 : ℂ) * χ 0 + (w x : ℂ) * χ x) + ∑ e ∈ (univ.erase 0).erase x, (w e : ℂ) * χ e := by
    have x0 : x ≠ 0 := fun e => hx (by rw [e]; exact AddChar.map_zero_eq_one χ)
    rw [winding, ← add_sum_erase univ _ (mem_univ (0 : G)), ← add_sum_erase (univ.erase 0) _ (mem_erase.2 ⟨x0, mem_univ x⟩)]; ring
  have split' : all w = (w 0 + w x) + ∑ e ∈ (univ.erase 0).erase x, w e := by
    have x0 : x ≠ 0 := fun e => hx (by rw [e]; exact AddChar.map_zero_eq_one χ)
    rw [all, ← add_sum_erase univ _ (mem_univ (0 : G)), ← add_sum_erase (univ.erase 0) _ (mem_erase.2 ⟨x0, mem_univ x⟩)]; ring
  have rest : ‖∑ e ∈ (univ.erase 0).erase x, (w e : ℂ) * χ e‖ ≤ ∑ e ∈ (univ.erase 0).erase x, w e := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun e _ => ?_)
    rw [norm_mul, n1, mul_one, Complex.norm_real, Real.norm_of_nonneg (pos e).le]
  have two : ‖(w 0 : ℂ) * χ 0 + (w x : ℂ) * χ x‖ < w 0 + w x := by
    rw [AddChar.map_zero_eq_one, mul_one]
    have sq : Complex.normSq (χ x) = 1 := by rw [Complex.normSq_eq_norm_sq, n1]; norm_num
    have re : (χ x).re < 1 := by
      refine lt_of_le_of_ne ((Complex.re_le_norm _).trans (n1 x).le) fun e => hx ?_
      rw [Complex.normSq_apply, e] at sq
      have : (χ x).im = 0 := by nlinarith
      exact Complex.ext (by simpa using e) (by simpa using this)
    have p := pos 0
    have q := pos x
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [Complex.normSq_apply] at sq
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, zero_add]
    have a := mul_pos (mul_pos p q) (sub_pos.2 re)
    have b := congrArg (fun z => w x ^ 2 * z) sq
    linarith
  rw [split, split']
  exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le two rest)

/-- **Each other number costs more than nothing.** -/
theorem toll {w : G → ℝ} (pos : ∀ e, 0 < w e) {χ : AddChar G ℂ} (h : χ ≠ 1) (seen : winding (fun e => (w e : ℂ)) χ ≠ 0) : 0 < price w χ := by
  have a := all_pos pos
  have l := Real.log_neg (div_pos (norm_pos_iff.2 seen) a) ((div_lt_one a).2 (less pos h))
  unfold price; linarith

/-- **`n` and `−n` cost the same.** -/
theorem back (w : G → ℝ) (even : ∀ e, w (-e) = w e) (χ : AddChar G ℂ) : price w χ⁻¹ = price w χ := by
  have h : winding (fun e => (w e : ℂ)) χ⁻¹ = winding (fun e => (w e : ℂ)) χ := by
    rw [winding, winding, ← Equiv.sum_comp (Equiv.neg G)]
    exact sum_congr rfl fun e _ => by simp [even]
  rw [price, price, h]

/-- **So there is a least price.** -/
theorem least {w : G → ℝ} (pos : ∀ e, 0 < w e) (seen : ∀ χ : AddChar G ℂ, winding (fun e => (w e : ℂ)) χ ≠ 0) : ∃ q > 0, ∀ χ : AddChar G ℂ, χ ≠ 1 → q ≤ price w χ := by
  classical
  rcases (univ.filter fun χ : AddChar G ℂ => χ ≠ 1).eq_empty_or_nonempty with e | ne
  · exact ⟨1, one_pos, fun χ h => absurd (mem_filter.2 ⟨mem_univ χ, h⟩) (by rw [e]; exact notMem_empty _)⟩
  · obtain ⟨χ, hχ, low⟩ := exists_min_image _ (price w) ne
    exact ⟨price w χ, toll pos (mem_filter.1 hχ).2 (seen χ), fun ξ h => low ξ (mem_filter.2 ⟨mem_univ ξ, h⟩)⟩
end reading

/-! ## Capacity, for any price -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **To be where the price is high is rare, at all times.** Only that no price is below zero is asked for. -/
theorem rare {M : Matrix ι ι ℂ} {w : ι → ℝ} (h : (diagonal (fun i => (w i : ℂ)) + M)ᴴ = diagonal (fun i => (w i : ℂ)) + M) (nonneg : ∀ i, 0 ≤ w i)
    {ψ : ι → ℂ} {B : ℝ} (small : ∀ n : ℕ, ‖mean M ((pulse (diagonal (fun i => (w i : ℂ)) + M) ^ n) *ᵥ ψ)‖ ≤ B) (n : ℕ) {p : ℝ} (hp : 0 < p) :
    ∑ i with p ≤ w i, ‖((pulse (diagonal (fun i => (w i : ℂ)) + M) ^ n) *ᵥ ψ) i‖ ^ 2 ≤ (∑ i, w i * ‖ψ i‖ ^ 2 + 2 * B) / p := by
  have g := field_refuses h small n
  set φ := (pulse (diagonal (fun i => (w i : ℂ)) + M) ^ n) *ᵥ ψ
  rw [LinkPillars.mean_price, LinkPillars.mean_price, ← Complex.ofReal_sub, Complex.norm_real] at g
  have up := (le_abs_self _).trans g
  rw [le_div_iff₀ hp, sum_mul]
  calc ∑ i with p ≤ w i, ‖φ i‖ ^ 2 * p ≤ ∑ i with p ≤ w i, w i * ‖φ i‖ ^ 2 := sum_le_sum fun i hi => by
        have := (mem_filter.1 hi).2; nlinarith [sq_nonneg ‖φ i‖]
    _ ≤ ∑ i, w i * ‖φ i‖ ^ 2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => mul_nonneg (nonneg i) (sq_nonneg _)
    _ ≤ _ := by linarith

end E8Action.PriceFromReading
