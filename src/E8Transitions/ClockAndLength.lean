import E8Transitions.OneMeasure
import E8Transitions.EvenSky

/-!
# The clock and the length of a site are two things

A site has a clock factor `N` and a length `b`. `E8Action.LinearGravity` has one bill for small changes of both. Let each cell count as often as it has own volume and own time, `N b³` (`OneMeasure`). What adds up if there are many loads? What do two loads do at one site? And what does an even sky do?

**1. The bill of clock and length** (`both_bill`). Let `α` be the change of `log N` and `β` that of `log b`. The bill is `24 β² p₀² − 8 β (2α + β) |p|²`.

**2. What adds up is `√b` and `N √b`, and not the depth.** `product`: at rest, with the count `N b³`, the bill is a plain product of the slopes of these two. So each of them obeys a linear law where there is no load, at each strength. `round`: the exact round solution of `ShareLaw.clockGR`, `lengthGR` is `√b = 1 + φ/2` and `N √b = 1 − φ/2`, and both go as `1/r`. `chart`: read by the area of the shell it is the free share `1 − K/ν` of `E8Action.CapacityMetric`, with `K/ν = 2φ/b` (Codex).
* `tied`: put in `N b = 1` by hand. Then the bill is that of one depth, and depths add up. **So the sum of depths in `ShareLaw` belongs to the tie of clock and length, and not to the bill.** It is the same up to second order in the clock. The product of clock and length parts at the second order (`parts`).

**3. Two loads at one site.** That no order is preferred does not say that two loads do not depend on each other. `order_free`: let two loads take the amounts `a` and `c` of one capacity. The share that is left is the same in both orders, and it is no product of the shares that each leaves alone: `shared_defect`, they differ by `a c/ν²` (Codex). `E8Action.WeakField.available` takes the amount in use as an argument, and each later module does the same. **No operation of the machine uses up this capacity.** So which of the two holds can not be read from the machine.

**4. Near a load the tie is an outcome** (`outcome`). Leave the clock and the length both free. A load at rest acts on the clock only. Then the bill has no first change with the length exactly if `α = −β`. So `N b = 1` holds to first order around a load at rest, and nobody has to put it in. With it light is bent by the measured amount (`bend_by_tie`).
* `bend_by_tie`: let a site be alike in all directions, with the rule `N b^n = 1`. Light is then bent by `(1 + n)/n` of what a slow thing falls. This is the measured `2` exactly for `n = 1`. For `n = 3` it is `4/3`.
* `no_one_rule`: `EvenSky.pushes_iff` asks for `n > 1`. **So no one rule `N b^n = 1` for a site alike in all directions gives both the bend of light and a steady push.**

**5. An even sky** (`even_bill`, `clock_free`). The bill of a stretch is `3 b v²/N` for each site and tick, the one of `EvenSky`. What follows depends on what is held:

| Held | Near a load | Even sky |
| --- | --- | --- |
| Nothing. Clock and length are both free | `N b = 1` to first order, as an outcome. The bend is right | `3H² = ρ` (`clock_free`). Nothing is kept from the start, so no push without a bill of the vacuum |
| `N b = 1` at each site | Right to first order | `3H² = ρ + C/b²`. No push (`EvenSky.line_count`) |
| `N b³ = 1` at each site, alike in all directions | **The bend is wrong**, `4/3` for `2` | `3H² = ρ + C`. A steady push (`EvenSky.volume_count`) |
| The number of events, with places that may shift (`E8Action.CountedEvents`) | The exact round solution. The hops along and across are not alike there | `3H² = ρ + C`. A steady push, and its amount is a part of the start |

* **So only the last row has both.** Its price is that sites near a load are not alike in all directions, or that places shift. `LoadedHop` has neither.
* `pull_in_each`: with the count `N b³` the pull between atoms stays in each row. What `FreeShare.pull_grows` says is for `N b = 1` with another count.
* The red shift does not ask for a tie. `red_by_length`: it is the ratio of the lengths, for each clock.

**This is no prediction of a push.** That events are counted is a premise, and the amount is not fixed.

**Premises.** Those of `OneMeasure`. Small ripples in 1 and 4, carried to each scale in 2 and 5 by the count `N b³`. The site is alike in all directions, but for the last row of the table.
-/

noncomputable section
namespace E8Transitions.ClockAndLength
open E8Action.LinearGravity Real

/-! ## 1. The bill of both -/

/-- A change `α` of the logarithm of the clock and `β` of that of the length. -/
def ripple (α β : ℝ) : Ripple := fun i j => if i = j then (if i = 0 then -2 * α else 2 * β) else 0

/-- **The bill of clock and length.** -/
theorem both_bill (p : Vector) (α β : ℝ) : cost 1 (-2) 2 (-1) (signs (-1)) p (ripple α β) = 24 * β ^ 2 * p 0 ^ 2 - 8 * (β * (2 * α + β)) * (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) := by
  simp [cost, pSq, hSq, trace, pMul, pHp, signs, ripple, Fin.sum_univ_four]; ring

/-! ## 2. What adds up -/

/-- **At rest the bill is a product.** `N b³/b²` is the count for a difference of one hop, and `x'`, `y'` are the slopes of `√b` and `N √b`. -/
theorem product {N b : ℝ → ℝ} {N' b' x : ℝ} (hN : 0 < N x) (hb : 0 < b x) (dN : HasDerivAt N N' x) (db : HasDerivAt b b' x) :
    ∃ s t, HasDerivAt (fun x => √(b x)) s x ∧ HasDerivAt (fun x => N x * √(b x)) t x ∧
      N x * b x ^ 3 / b x ^ 2 * (b' / b x * (2 * (N' / N x) + b' / b x)) = 4 * (s * t) := by
  have r := Real.sqrt_pos.2 hb
  have q : √(b x) ^ 2 = b x := Real.sq_sqrt hb.le
  refine ⟨_, _, db.sqrt hb.ne', dN.mul (db.sqrt hb.ne'), ?_⟩
  field_simp
  rw [q]
  ring

/-- **The exact round solution is of this form**: `√b` and `N √b` are both one plus a multiple of `φ`. -/
theorem round {φ : ℝ} (h0 : 0 ≤ φ) : √(ShareLaw.lengthGR φ) = 1 + φ / 2 ∧ ShareLaw.clockGR φ * √(ShareLaw.lengthGR φ) = 1 - φ / 2 := by
  have e : √(ShareLaw.lengthGR φ) = 1 + φ / 2 := by rw [ShareLaw.lengthGR, Real.sqrt_sq (by linarith)]
  refine ⟨e, ?_⟩
  rw [e, ShareLaw.clockGR, div_mul_cancel₀ _ (by linarith)]

/-- **Read by the area of the shell** the square of the clock is one less a used share, and this share goes as one over the new radius `r b`. -/
theorem chart {φ : ℝ} (h0 : 0 ≤ φ) : ShareLaw.clockGR φ ^ 2 = 1 - 2 * φ / ShareLaw.lengthGR φ := by
  have : 1 + φ / 2 ≠ 0 := by positivity
  rw [ShareLaw.clockGR, ShareLaw.lengthGR]; field_simp; ring

/-- **With clock and length tied by `N b = 1`** the bill is that of one depth. -/
theorem tied (p : Vector) (d : ℝ) : cost 1 (-2) 2 (-1) (signs (-1)) p (ripple (-d) d) = 8 * d ^ 2 * (3 * p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) := by
  rw [both_bill]; ring

/-- The two laws part: clock times length is one for a tie, and not for the round solution. -/
theorem parts {φ : ℝ} (h0 : 0 < φ) : ShareLaw.clockGR φ * ShareLaw.lengthGR φ ≠ 1 := by
  rw [(ShareLaw.parts_at_second h0.le).1]
  have : 0 < φ ^ 2 := by positivity
  linarith

/-! ## 3. Two loads at one site -/

open E8Action.WeakField in
/-- **The order does not matter** for two loads that take from one capacity. -/
theorem order_free {ν a c : ℝ} (hν : ν ≠ 0) (ha : ν - a ≠ 0) (hc : ν - c ≠ 0) :
    clockSpeed ν a * clockSpeed (ν - a) c = clockSpeed ν (a + c) ∧ clockSpeed ν c * clockSpeed (ν - c) a = clockSpeed ν (a + c) := by
  constructor <;> (unfold clockSpeed; field_simp; ring)

open E8Action.WeakField in
/-- **And the shares do not multiply.** -/
theorem shared_defect {ν : ℝ} (hν : ν ≠ 0) (a c : ℝ) : clockSpeed ν a * clockSpeed ν c - clockSpeed ν (a + c) = a * c / ν ^ 2 := by
  unfold clockSpeed; field_simp; ring

/-! ## 4. Near a load -/

/-- **The tie as an outcome.** The part `β (2α + β)` of the bill has no first change with the length exactly if `α = −β`. -/
theorem outcome (α β : ℝ) : HasDerivAt (fun β => β * (2 * α + β)) (2 * (α + β)) β ∧ (2 * (α + β) = 0 ↔ α = -β) := by
  refine ⟨((hasDerivAt_id β).mul ((hasDerivAt_id β).const_add (2 * α))).congr_deriv (by simp; ring), ?_⟩
  constructor <;> intro h <;> linarith

/-- **The bend of light by the tie.** A slow thing falls by the change `n β` of the clock, and light by that of `b/N`, which is `(1 + n) β`. The measured ratio is two. -/
theorem bend_by_tie {n β : ℝ} (hn : 0 < n) (hβ : β ≠ 0) : (β - -(n * β)) / (n * β) = 2 ↔ n = 1 := by
  rw [div_eq_iff (by positivity)]
  constructor
  · intro h
    have : β * (n - 1) = 0 := by linear_combination -h
    linarith [(mul_eq_zero.1 this).resolve_left hβ]
  · rintro rfl; ring

/-- **No one rule does both**: the bend of light, and a sky with no load that speeds up. -/
theorem no_one_rule {n β C : ℝ} (hn : 0 < n) (hβ : β ≠ 0) (hC : 0 < C) : ¬((β - -(n * β)) / (n * β) = 2 ∧ ∀ a b : ℝ, 0 < a → a < b → EvenSky.speed2 C n a < EvenSky.speed2 C n b) := by
  rintro ⟨h, p⟩
  rw [bend_by_tie hn hβ] at h
  exact absurd ((EvenSky.pushes_iff hC n).1 p) (by simp [h])

/-! ## 5. An even sky -/

/-- **The bill of an even stretch is that of `EvenSky`**, for each clock: `v` is the change of the length in a tick, so `v/(N b)` in own time. The factor is that of `both_bill`, with `8` for the pull. -/
theorem even_bill {N : ℝ → ℝ} {b : ℝ} (hN : 0 < N b) (hb : 0 < b) (v : ℝ) :
    N b * b ^ 3 * cost 1 (-2) 2 (-1) (signs (-1)) ![1, 0, 0, 0] (ripple 0 (v / (N b * b))) = -8 * EvenSky.bill N (fun _ => 0) b v := by
  rw [both_bill, EvenSky.bill]
  simp
  field_simp
  ring

/-- **If the clock is free nothing is kept from the start.** The bill does not change with the clock exactly if `3H² = ρ`. -/
theorem clock_free {b v ρ n : ℝ} (hb : 0 < b) (hn : 0 < n) :
    HasDerivAt (fun n => n * b ^ 3 * ρ + 3 * b * v ^ 2 / n) (b ^ 3 * (ρ - 3 * (v / (n * b)) ^ 2)) n ∧ (b ^ 3 * (ρ - 3 * (v / (n * b)) ^ 2) = 0 ↔ 3 * (v / (n * b)) ^ 2 = ρ) := by
  constructor
  · have a := ((hasDerivAt_id n).mul_const (b ^ 3)).mul_const ρ
    have c := (hasDerivAt_inv hn.ne').const_mul (3 * b * v ^ 2)
    refine ((a.add c).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => by simp [div_eq_mul_inv])
    field_simp
    ring
  · rw [mul_eq_zero, or_iff_right (by positivity)]
    constructor <;> intro h <;> linarith

/-- **The pull between atoms stays for each tie**, with the count `N b³`. -/
theorem pull_in_each {g m n N b : ℝ} (hg : g ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0) (hN : 0 < N) (hb : 0 < b) : OneMeasure.depthAt g m n N b (N * b ^ 3) = OneMeasure.depthAt g m n 1 1 1 :=
  (OneMeasure.pull_fixes hg hm hn hN hb (by positivity)).2 rfl

/-- **The red shift is the ratio of the lengths**, for each clock. An atom has the rate `N m` and light `N/b` for each turn, and the turn is kept. -/
theorem red_by_length {m N b N' b' : ℝ} (hm : m ≠ 0) (hN : N ≠ 0) (hN' : N' ≠ 0) (hb : b ≠ 0) (hb' : b' ≠ 0) : N' * m / (N' / b' * (N * m / (N / b))) = b' / b := by field_simp

end E8Transitions.ClockAndLength
