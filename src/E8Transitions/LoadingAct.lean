import E8Transitions.FreeShare
import E8Action.Machine.NativeCarrierState

/-!
# What can add load to every site, and what law does it give?

An even stretch is a free share `f` that falls alike everywhere (`OneShare`), and `f` is a chance (`FreeShare`). Three questions, asked of the registers and not of the sky.

**1. Can the moves of the native machine make the share fall?** **No, or by next to nothing.**
* `slots_kept`: the update of `NativeCarrierState` moves what is in the slots and makes nothing. So the full slots are as many after each number of ticks as before.
* `least_free`: each full slot takes at most one site. So the part of the sites that are free is at least one less the full slots for each site. `wait_top`: with `n < 1` full slots for each site the wait is `1/(1 − n)` at most, for all time.
* So spreading out can lower the share a little, but a thin world stays free. **A stretch needs an act that adds load, and no native move is one.** (In the toy of `tools/even_on_average.py` the share falls because its rule makes and takes away contents. The moves of E8 here do not.)

**2. If an act adds load, which law of the stretch follows?** Shares multiply, so loads add depth `φ = log w` (`ShareLaw`). Let each act that takes place add the same small depth `h`. An act takes place only if each site that it needs is free, so with the chance `f^S` for `S` sites (`LoadedHop.all_free`).
* `rate_of`: then the rate of the stretch in own time is `h / a^(S − 1)`, with `a = w` the size of the stretch.

| The act needs | Such as | Rate | The same as in `EvenSky` |
| --- | --- | --- | --- |
| One site | A record at rest | `h`, for all time | **Volume counts: a steady push** (`one_site`) |
| Two sites | A hop | `h/a` | **Lines count: no push** (`two_sites`) |
| Three sites | A triangle | `h/a²` | It thins out as light does (`three_sites`) |

* `steady_iff`: **so the push is steady exactly if the act needs one site.** The open question "does a tick count volume or lines" is now: is load added at a place, or on the way between two?
* `total_depth`: the depth that is added is the logarithm of the stretch. From the oldest light to now this is `7` in all.

**3. Can the links follow the hop by free sites?** **No.** One `α` at all loads asks for the factor `f²` for the number and for the flux of a link (`OneShare.links_follow`). The flux of a triangle acts on three sites.
* `three_less`: let each of three sites be free with the chance `f`, and each two of them with `f²`, as a hop asks. Then all three are free with a chance less than `f²`, for each `f` between one half and one. **No way for the loads to hang together changes this.** So if the flux waits for three free sites, `α` is not one number at weak loads.
* The range matters: for `f` of one half and less such loads exist.
* **What would give the factor.** `matter_gives`: the bill of the full lower waves of matter, with a phase `θ` on the links, is `f²` times that of an empty place for a mass `m/f`. So a price of the links that comes from matter has the factor `f²` with no further rule. The logarithm of `ShareLimits.far_drifts` stays, and it rules this out as the whole price (`LoadSource.part_moved`).

**Premises.** Loads at different acts do not depend on each other. Each act adds the same depth. The share is even and changes slowly. **That there is such an act, and how large `h` is, is not derived.** Load that reaches a site from far away (`ShareLaw.rule_forced`) is not a full slot, and 1 does not speak of it.
-/

noncomputable section
namespace E8Transitions.LoadingAct
open Finset

/-! ## 1. The native moves -/

section Native
open E8Action.NativeCarrierState
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The full slots are kept**, for each number of ticks. -/
theorem slots_kept (o : X) (e : Equiv.Perm X) (s : Config X Bool) (n : ℕ) : occupation ((tick o e)^[n] s) = occupation s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', occupation_preserved, ih]
end Native

/-- **Each full slot takes one site at most.** `X` are the sites and `C` the slots at each. -/
theorem least_free {X C : Type*} [Fintype X] [Fintype C] [DecidableEq X] (s : X × C → Bool) :
    Fintype.card X ≤ (univ.filter fun x => ∀ c, s (x, c) = false).card + (univ.filter fun p => s p = true).card := by
  classical
  have split := card_filter_add_card_filter_not (s := (univ : Finset X)) (fun x => ∀ c, s (x, c) = false)
  have cover : (univ.filter fun x => ¬∀ c, s (x, c) = false) ⊆ (univ.filter fun p => s p = true).image Prod.fst := fun x hx => by
    simp only [mem_filter, mem_univ, true_and, not_forall, Bool.not_eq_false] at hx
    obtain ⟨c, hc⟩ := hx
    exact mem_image.2 ⟨(x, c), by simp [hc], rfl⟩
  have := (card_le_card cover).trans card_image_le
  rw [card_univ] at split
  omega

/-- **So the wait has a top in a thin world.** -/
theorem wait_top {f n : ℝ} (thin : n < 1) (free : 1 - n ≤ f) : 1 / f ≤ 1 / (1 - n) := one_div_le_one_div_of_le (by linarith) free

/-! ## 2. The act that adds load -/

/-- **The rate of the stretch.** Let the depth `φ` go up by `h` for each act that finds its `S` sites free. The wait is `w = e^φ`, and its change in one tick is the rate in own time (`OneShare.own_rate`). -/
theorem rate_of {φ : ℝ → ℝ} {h t : ℝ} {S : ℕ} (hS : 1 ≤ S) (adds : HasDerivAt φ (h * Real.exp (-φ t) ^ S) t) :
    HasDerivAt (fun t => Real.exp (φ t)) (h / Real.exp (φ t) ^ (S - 1)) t := by
  refine adds.exp.congr_deriv ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hS
  have p := (Real.exp_pos (φ t)).ne'
  rw [Real.exp_neg, Nat.add_sub_cancel, inv_pow, pow_succ]
  field_simp

/-- The rate in own time, for an act that needs `S` sites, at the stretch `a`. -/
def rate (h : ℝ) (S : ℕ) (a : ℝ) : ℝ := h / a ^ (S - 1)

/-- **One site: a steady push**, the law of `EvenSky.volume_count` with no load and `C = 3h²`. -/
theorem one_site (h a : ℝ) : rate h 1 a = h ∧ 3 * rate h 1 a ^ 2 = 3 * h ^ 2 := by simp [rate]

/-- **Two sites: the law of lines**, `EvenSky.line_count` with no load and `C = 3h²`. -/
theorem two_sites (h a : ℝ) : 3 * rate h 2 a ^ 2 = 3 * h ^ 2 / a ^ 2 := by
  simp only [rate, Nat.add_one_sub_one, pow_one, div_pow]; ring

/-- Three sites: it thins out as the fourth power. -/
theorem three_sites (h a : ℝ) : 3 * rate h 3 a ^ 2 = 3 * h ^ 2 / a ^ 4 := by
  simp only [rate, div_pow]; ring

/-- **The push is steady exactly if the act needs one site.** -/
theorem steady_iff {h : ℝ} (hh : h ≠ 0) {S : ℕ} (hS : 1 ≤ S) : (∀ a, 1 ≤ a → rate h S a = rate h S 1) ↔ S = 1 := by
  constructor
  · intro all
    have e := all 2 (by norm_num)
    simp only [rate, one_pow, div_one] at e
    rw [div_eq_iff (by positivity)] at e
    have two : (2 : ℝ) ^ (S - 1) = 1 := by
      have : h * 1 = h * 2 ^ (S - 1) := by linarith
      exact (mul_left_cancel₀ hh this).symm
    by_contra ne
    have : (1 : ℝ) < 2 ^ (S - 1) := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  · rintro rfl a _; simp [rate]

/-- **All the depth from the oldest light to now is seven**, for a stretch between `1090` and `1091`. -/
theorem total_depth : 6 < Real.log 1090 ∧ Real.log 1091 < 7 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    calc Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 2.7182818286 ^ 6 := by gcongr; exact Real.exp_one_lt_d9
      _ < 1090 := by norm_num
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    calc (1091 : ℝ) < 2.7182818283 ^ 7 := by norm_num
      _ < Real.exp 1 ^ 7 := by gcongr; exact Real.exp_one_gt_d9
      _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num

/-! ## 3. The links -/

/-- **All three are free with a chance less than `f²`.** `p` is any chance on any set of cases, and `A i` says that the site `i` is free. -/
theorem three_less {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (pos : ∀ ω, 0 ≤ p ω) (whole : ∑ ω, p ω = 1) (A : Fin 3 → Ω → Bool) {f : ℝ} (low : 1 / 2 < f) (high : f < 1)
    (one : ∀ i, ∑ ω, p ω * (if A i ω then 1 else 0) = f) (two : ∀ i j, i ≠ j → ∑ ω, p ω * ((if A i ω then 1 else 0) * (if A j ω then 1 else 0)) = f ^ 2) :
    ∑ ω, p ω * ((if A 0 ω then 1 else 0) * (if A 1 ω then 1 else 0) * (if A 2 ω then 1 else 0)) < f ^ 2 := by
  have cases : ∑ ω, p ω * ((if A 0 ω then 1 else 0) * (if A 1 ω then 1 else 0) * (if A 2 ω then 1 else 0)) ≤
      ∑ ω, (p ω - p ω * (if A 0 ω then 1 else 0) - p ω * (if A 1 ω then 1 else 0) - p ω * (if A 2 ω then 1 else 0)
        + p ω * ((if A 0 ω then 1 else 0) * (if A 1 ω then 1 else 0)) + p ω * ((if A 0 ω then 1 else 0) * (if A 2 ω then 1 else 0)) + p ω * ((if A 1 ω then 1 else 0) * (if A 2 ω then 1 else 0))) := by
    refine sum_le_sum fun ω _ => ?_
    have := pos ω
    cases A 0 ω <;> cases A 1 ω <;> cases A 2 ω <;> simp [this]
  simp only [sum_add_distrib, sum_sub_distrib, whole, one, two 0 1 (by decide), two 0 2 (by decide), two 1 2 (by decide)] at cases
  nlinarith [mul_pos (sub_pos.2 low) (sub_pos.2 high)]

/-- **The bill of the full lower waves of matter**, with the phase `θ` on the links: all of it has the factor of a hop. -/
theorem matter_gives {ι : Type*} (K : Finset ι) (q : ι → ℝ) {f : ℝ} (hf : 0 < f) (m θ : ℝ) :
    -∑ k ∈ K, LoadedHop.loaded f m (q k + θ) = f ^ 2 * -∑ k ∈ K, LoadedHop.loaded 1 (m / f) (q k + θ) := by
  rw [mul_neg, mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [LoadedHop.loaded_is hf, LoadedHop.loaded_is one_pos]; simp

end E8Transitions.LoadingAct
