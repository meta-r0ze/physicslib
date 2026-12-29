import E8Transitions.Space
import E8Transitions.RestTicks

/-!
# The speeds of a single tick, and of a word of ticks

A node that takes one forward root at each tick can go only at the speeds of the 22 roots.

* `speeds`: two roots stand still in space, eight go `√3/2` of a hop, twelve go one hop. That is 11 steps in space.
* `one_hop_iff`: only the twelve go as fast as a message can. So only they can serve as light. They go along the three axes.
* `meets`: what two arrivals of one kind of message say about the steps.
* `single_ratios`: with one root each and a message of one hop, the arrivals are `1/2`, `1` or `2` times as far apart as the emissions.
  `ratios_reached`: all three occur. So the set is finite.
* `slow_no_shift`: if emitter and receiver both go slower than one hop, the ratio is `1`. A node at one hop has no phase of its own to count
  (`Redshift.own_slow` at speed `1`). So **two nodes of one root each, that can both keep time, show no shift.**
* `word_speeds`: a word of ticks has a mean speed. Along an axis each rational number from `-1` to `1` occurs.

A word is a path. These theorems do not say that a maintained record follows it. What maintained records do is in `ParticleSubstrate.RecordMotion`.
-/

noncomputable section
open Matrix
namespace E8Transitions.TickSpeeds
open E8Substrate E8Substrate.Lattices E8Substrate.E8Unique E8Action.ClockRing TickCount Space

/-- The 22 forward roots. -/
def ticks : List V := rootList.filter fun r => clockReading r = 1

theorem mem_ticks {r : V} : r ∈ ticks ↔ r ∈ rootList ∧ clockReading r = 1 := by simp [ticks]

/-- **The speeds.** `far` is four times the square of the distance in hops. -/
theorem speeds : ticks.length = 22 ∧ (ticks.map place).dedup.length = 11 ∧ (∀ r ∈ ticks, far r = 0 ∨ far r = 3 ∨ far r = 4) ∧
    (ticks.filter fun r => far r = 0).length = 2 ∧ (ticks.filter fun r => far r = 3).length = 8 ∧
    (ticks.filter fun r => far r = 4).length = 12 := by decide +kernel

/-- **Only the steps of one hop are as fast as light**, and they are the steps of the six ticks in spacetime. -/
theorem one_hop_iff : ∀ r ∈ ticks, far r = 4 ↔ ∃ s ∈ RestTicks.spacetimeTicks, place r = place s := by decide +kernel

/-- Messages `s` leave the emitter `x + j e` and meet the receiver `y + l v`, each at the same tick and place. -/
theorem meets {x y e v s : V} {j j' l l' M M' : ℤ} (ce : pairing e count = 1) (cv : pairing v count = 1) (cs : pairing s count = 1)
    (t : pairing (x + j • e + M • s) count = pairing (y + l • v) count) (p : place (x + j • e + M • s) = place (y + l • v))
    (t' : pairing (x + j' • e + M' • s) count = pairing (y + l' • v) count) (p' : place (x + j' • e + M' • s) = place (y + l' • v)) :
    (l' - l) • (place v - place s) = (j' - j) • (place e - place s) := by
  have z (n : ℤ) (a : V) : pairing (n • a) count = n * pairing a count := B_smul_left _ _ _
  have pz (n : ℤ) (a : V) : place (n • a) = n • place a := funext fun i => B_smul_left n a _
  simp only [pair_add_left, z, ce, cv, cs] at t t'
  funext i
  have a := congrFun p i
  have a' := congrFun p' i
  simp only [place_add, pz, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at a a' ⊢
  linear_combination a - a' + (place s i) * (t' - t)

theorem parallel : ∀ e ∈ ticks, ∀ v ∈ ticks, ∀ s ∈ ticks, far s = 4 → place v ≠ place s → place e ≠ place s →
    (place v - place s = place e - place s) ∨ (place e - place s = (2 : ℤ) • (place v - place s) ∧ far e = 4) ∨
      (place v - place s = (2 : ℤ) • (place e - place s) ∧ far v = 4) ∨
      ∃ i k, (place e - place s) i * (place v - place s) k ≠ (place e - place s) k * (place v - place s) i := by decide +kernel

/-- **Three ratios and no more.** `A` ticks lie between two emissions, `B` between the two arrivals. -/
theorem single_ratios {e v s : V} (he : e ∈ ticks) (hv : v ∈ ticks) (hs : s ∈ ticks) (light : far s = 4) {A B : ℤ} (hA : 0 < A)
    (hB : 0 < B) (h : B • (place v - place s) = A • (place e - place s)) (nv : place v ≠ place s) :
    B = A ∨ (B = 2 * A ∧ far e = 4) ∨ (A = 2 * B ∧ far v = 4) := by
  have ne : place e ≠ place s := by
    intro c
    rw [c, sub_self, smul_zero, smul_eq_zero, sub_eq_zero] at h
    rcases h with h | h
    · omega
    · exact nv h
  obtain ⟨n, hn⟩ := Function.ne_iff.1 (sub_ne_zero.2 nv)
  obtain ⟨m, hm⟩ := Function.ne_iff.1 (sub_ne_zero.2 ne)
  rcases parallel e he v hv s hs light nv ne with c | ⟨c, f⟩ | ⟨c, f⟩ | ⟨i, k, c⟩
  · rw [c] at h
    have := congrFun h m
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact Or.inl (mul_right_cancel₀ hm this)
  · rw [c, smul_smul] at h
    have := congrFun h n
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact Or.inr (Or.inl ⟨by have := mul_right_cancel₀ hn this; omega, f⟩)
  · rw [c, smul_smul] at h
    have := congrFun h m
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact Or.inr (Or.inr ⟨by have := mul_right_cancel₀ hm this; omega, f⟩)
  · have hi := congrFun h i
    have hk := congrFun h k
    simp only [Pi.smul_apply, smul_eq_mul] at hi hk
    refine absurd (mul_left_cancel₀ (mul_pos hA hB).ne' ?_) c
    linear_combination (-(A * (place e - place s) k)) * hi + (A * (place e - place s) i) * hk

/-- **No shift between two single roots that can both keep time.** -/
theorem slow_no_shift {e v s : V} (he : e ∈ ticks) (hv : v ∈ ticks) (hs : s ∈ ticks) (light : far s = 4) {A B : ℤ} (hA : 0 < A)
    (hB : 0 < B) (h : B • (place v - place s) = A • (place e - place s)) (nv : place v ≠ place s) (se : far e < 4) (sv : far v < 4) :
    B = A := by
  rcases single_ratios he hv hs light hA hB h nv with c | ⟨-, c⟩ | ⟨-, c⟩ <;> omega

/-- **The three occur.** -/
theorem ratios_reached : ∃ o ∈ ticks, ∃ r ∈ ticks, ∃ s ∈ ticks, far o = 0 ∧ far r = 4 ∧ far s = 4 ∧
    (1 : ℤ) • (place o - place s) = (1 : ℤ) • (place o - place s) ∧ place o ≠ place s ∧
    (2 : ℤ) • (place o - place s) = (1 : ℤ) • (place r - place s) ∧
    (1 : ℤ) • (place r - place s) = (2 : ℤ) • (place o - place s) := by decide +kernel

/-- **Words of ticks.** Along the step of a tick `r` every rational speed from `-1` to `1` is the mean speed of a word: `P` ticks take the word
`w` hops along `r`, with `w / P = q`. -/
theorem word_speeds {r s : V} (hr : r ∈ RestTicks.spacetimeTicks) (hs : s ∈ RestTicks.spacetimeTicks) (o : r + s = RestTicks.rest)
    (q : ℚ) (hq : |q| ≤ 1) :
    ∃ L : List V, ∃ w : ℤ, L ≠ [] ∧ (∀ t ∈ L, t ∈ ticks) ∧ pairing L.sum count = L.length ∧ place L.sum = w • place r ∧
      (w : ℚ) / L.length = q := by
  have tk (t : V) (h : t ∈ RestTicks.spacetimeTicks) : t ∈ ticks := mem_ticks.2 (RestTicks.six.2 t h)
  have ps : place s = -place r := by
    have := congrArg place o
    rw [place_add, clock_invisible.2.2.1] at this
    exact (neg_eq_of_add_eq_zero_right this).symm
  have d := q.den_pos
  obtain ⟨lo, hi⟩ := abs_le.1 hq
  have e : (q.num : ℚ) / q.den = q := Rat.num_div_den q
  have dq : (0 : ℚ) < q.den := by exact_mod_cast d
  have h1 : 0 ≤ (q.den : ℤ) + q.num := by
    have : (0 : ℚ) ≤ q.den + q.num := by rw [← e, le_div_iff₀ dq] at lo; linarith
    exact_mod_cast this
  have h2 : 0 ≤ (q.den : ℤ) - q.num := by
    have : (0 : ℚ) ≤ q.den - q.num := by rw [← e, div_le_iff₀ dq] at hi; linarith
    exact_mod_cast this
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le h1
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le h2
  have len : (List.replicate a r ++ List.replicate b s).length = 2 * q.den := by simp; omega
  have mem : ∀ t ∈ List.replicate a r ++ List.replicate b s, t ∈ ticks := by
    intro t ht
    rcases List.mem_append.1 ht with h | h
    · rw [List.eq_of_mem_replicate h]; exact tk r hr
    · rw [List.eq_of_mem_replicate h]; exact tk s hs
  refine ⟨List.replicate a r ++ List.replicate b s, 2 * q.num, ?_, mem, TickCount.ticks _ fun t ht => mem_ticks.1 (mem t ht), ?_, ?_⟩
  · intro h; rw [h] at len; simp at len
  · rw [List.sum_append, List.sum_replicate, List.sum_replicate, place_add, place_nsmul, place_nsmul, ps]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    have : (a : ℤ) - b = 2 * q.num := by omega
    linear_combination (place r i) * this
  · rw [len]; push_cast
    rw [mul_div_mul_left _ _ two_ne_zero, e]

end E8Transitions.TickSpeeds
