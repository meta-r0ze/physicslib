import E8Substrate.Threshold
import E8Action.Machine.ClockRing

/-!
# E8 counts its own ticks

A tick of the clock is an address step of the least cost that moves the clock reading by one (`E8Action.ClockRing.one_tick_roots`: there
are 22). The reading starts again after 43 ticks. The address does not.

* `forward_one`: an address `count` of E8 overlaps every forward tick by exactly `1`. `count_least`: it costs `14`, and no address
  that does this costs less.
* `ticks`: so the overlap with `count` is the number of ticks, without end.
* `never_home`, `new_address`: a history of forward ticks never comes back to an address. Each tick puts a new one into use.
* `cost_grows`: `n` ticks away costs at least `n²/14`.
* `refresh_cost`, `refresh_reached`: one refresh away costs at least `134`, and that is reached. One message for it costs more than the 43
  ticks do, which is `86`. So a refresh is crossed one tick at a time.

**Does a refresh lift a message to the tipping point?**
* `symmetry_keeps`: no word of E8 reflections changes a cost. So a refresh that acts by them supplies nothing.
* `still_right_angle`, `still_tips`: one message of the least cost, with its opposite, is at a right angle to every forward tick. With any
  tick it makes a message at the tipping point, which splits for free in 7 ways.
* `forward_parts`: if every part of a message goes forward, then the number of parts is at most its number of ticks.

**Reading:** a tick is a forward step of the least cost (`ClockRing`). What pays for the ticks is not derived.
-/

noncomputable section
open Matrix
namespace E8Transitions.TickCount
open E8Substrate E8Substrate.Lattices E8Substrate.E8Unique E8Substrate.Splitting E8Action.ClockRing

/-- The address that counts ticks. -/
def count : V := ![1, 4, 2, 4, 2, 0, 0, 0]

theorem count_cost : pairing count count = 14 := by decide +kernel

/-- **Every forward tick counts one.** -/
theorem forward_one : ∀ r ∈ rootList, clockReading r = 1 → pairing r count = 1 := by decide +kernel

/-- **The overlap is the number of ticks.** -/
theorem ticks (steps : List V) (h : ∀ r ∈ steps, r ∈ rootList ∧ clockReading r = 1) :
    pairing steps.sum count = steps.length := by
  induction steps with
  | nil => simp [pairing]
  | cons r rs ih =>
    rw [List.sum_cons, pair_add_left, forward_one r (h r (by simp)).1 (h r (by simp)).2, ih fun q hq => h q (by simp [hq])]
    push_cast [List.length_cons]; ring

/-- `count` is itself 14 forward ticks. -/
def countSteps : List V := ([334254340, 339485750, 402234267, 402234267, 407834433, 407834433, 407834433, 407834433, 408298351, 408298351,
  475873677, 413529760, 413529760, 481105086] : List ℕ).map ofCode

theorem count_steps : countSteps.length = 14 ∧ (∀ r ∈ countSteps, r ∈ rootList ∧ clockReading r = 1) ∧ countSteps.sum = count := by
  decide +kernel

/-- **No counting address costs less than 14.** -/
theorem count_least (t : V) (ht : ∀ r ∈ rootList, clockReading r = 1 → pairing r t = 1) : 14 ≤ pairing t t := by
  have sum : ∀ L : List V, (∀ r ∈ L, r ∈ rootList ∧ clockReading r = 1) → pairing L.sum t = L.length := by
    intro L
    induction L with
    | nil => simp [pairing]
    | cons r rs ih =>
      intro h
      rw [List.sum_cons, pair_add_left, ht r (h r (by simp)).1 (h r (by simp)).2, ih fun q hq => h q (by simp [hq])]
      push_cast [List.length_cons]; ring
  obtain ⟨h1, h2, h3⟩ := count_steps
  have e := sum _ h2
  rw [h1, h3] at e
  have q := Q_nonneg hyp_gram (t - count)
  rw [Q_sub hyp_gram, B_comm hyp_gram t count] at q
  change pairing count t = 14 at e
  have c := count_cost
  change 0 ≤ pairing t t - 2 * pairing count t + pairing count count at q
  omega

/-- A message of the least cost that the ticks do not touch. -/
def still : V := ![0, 0, 0, 1, 0, 0, 0, 0]

/-- **At a right angle to every tick.** Only `still` and its opposite are. -/
theorem still_right_angle : pairing still still = 2 ∧ (∀ r ∈ rootList, clockReading r = 1 → pairing still r = 0) ∧
    ∀ s ∈ rootList, (∀ r ∈ rootList, clockReading r = 1 → pairing s r = 0) → s = still ∨ s = -still := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel

/-- **With any tick it is at the tipping point.** -/
theorem still_tips (r : V) (hr : r ∈ rootList) (ht : clockReading r = 1) :
    pairing (still + r) (still + r) = 4 ∧ Nat.card {c // Half gram (still + r) c} = 14 := by
  have h := Threshold.right_angle hyp_gram (a := still) (p := r) still_right_angle.1 (rootList_roots r hr)
    (still_right_angle.2.1 r hr ht)
  exact ⟨h.1, h.2.2⟩

/-- **A forward history never comes home.** -/
theorem never_home (steps : List V) (h : ∀ r ∈ steps, r ∈ rootList ∧ clockReading r = 1) (z : V)
    (home : z + steps.sum = z) : steps = [] := by
  have t := ticks steps h
  rw [add_eq_left.1 home] at t
  have : (steps.length : ℤ) = 0 := by rw [← t]; simp [pairing]
  exact List.length_eq_zero_iff.1 (by exact_mod_cast this)

/-- **Each tick is at a new address**: histories of different length end apart. -/
theorem new_address (s t : List V) (hs : ∀ r ∈ s, r ∈ rootList ∧ clockReading r = 1)
    (ht : ∀ r ∈ t, r ∈ rootList ∧ clockReading r = 1) (z : V) (e : z + s.sum = z + t.sum) : s.length = t.length := by
  have a := ticks s hs
  rw [add_left_cancel e, ticks t ht] at a
  exact_mod_cast a.symm

/-- **Distance from the start grows with the square of the ticks.** -/
theorem cost_grows (w : V) : pairing w count ^ 2 ≤ 14 * pairing w w := by
  have h := Q_nonneg hyp_gram ((14 : ℤ) • w - pairing w count • count)
  have c : B gram count count = 14 := count_cost
  rw [Q_sub hyp_gram, B_smul_left, B_smul_right, B_smul_left, B_smul_right, B_smul_left, B_smul_right, c] at h
  change 0 ≤ 14 * (14 * pairing w w) - 2 * (14 * (pairing w count * pairing w count)) +
    pairing w count * (pairing w count * 14) at h
  nlinarith

/-- **One refresh away.** -/
theorem refresh_cost (steps : List V) (h : ∀ r ∈ steps, r ∈ rootList ∧ clockReading r = 1) (n : steps.length = 43) :
    134 ≤ pairing steps.sum steps.sum := by
  have c := cost_grows steps.sum
  rw [ticks steps h, n] at c
  obtain ⟨k, hk⟩ := even_norm steps.sum
  norm_num at c
  omega

/-- A refresh of the least length. -/
def leastRefresh : List V := (List.replicate 2 334254341 ++ List.replicate 2 334658940 ++ List.replicate 4 339485749 ++ List.replicate 7 407834432 ++ List.replicate 1 339485750 ++ List.replicate 3 402234267 ++ List.replicate 5 407834433 ++ List.replicate 1 408298351 ++ List.replicate 2 413125160 ++ List.replicate 2 475873677 ++ List.replicate 3 408298352 ++ List.replicate 1 413125161 ++ List.replicate 1 475873678 ++ List.replicate 3 476278277 ++ List.replicate 1 481105086 ++ List.replicate 2 413529761 ++ List.replicate 2 476278278 ++ List.replicate 1 481105087 : List ℕ).map ofCode

theorem refresh_reached : leastRefresh.length = 43 ∧ (∀ r ∈ leastRefresh, r ∈ rootList ∧ clockReading r = 1) ∧
    pairing leastRefresh.sum leastRefresh.sum = 134 := by decide +kernel

/-- **Reflections supply nothing.** -/
theorem symmetry_keeps (w : List V) (hw : ∀ r ∈ w, B gram r r = 2) (y : V) :
    B gram (w.foldr (Splitting.flip gram) y) (w.foldr (Splitting.flip gram) y) = B gram y y := by
  induction w with
  | nil => rfl
  | cons r w ih => rw [List.foldr_cons, flip_keeps hyp_gram (hw r (by simp)), ih fun q hq => hw q (by simp [hq])]

/-- **At most one forward part for each tick.** -/
theorem forward_parts {ι : Type*} (s : Finset ι) (p : ι → V) (hp : ∀ i ∈ s, 1 ≤ pairing (p i) count) :
    (s.card : ℤ) ≤ pairing (∑ i ∈ s, p i) count := by
  have e : pairing (∑ i ∈ s, p i) count = ∑ i ∈ s, pairing (p i) count := by simp only [pairing, sum_dotProduct]
  rw [e]
  simpa using Finset.card_nsmul_le_sum s (fun i => pairing (p i) count) 1 hp

end E8Transitions.TickCount
