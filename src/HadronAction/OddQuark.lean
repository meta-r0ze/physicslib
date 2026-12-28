import HadronAction.RestTotal
import HadronSubstrate.Composite

/-!
# How far the clock moves with a hop, direction by direction, and the odd quark

The neutron has the content `σ/2` for its second d, and the first d has none (HadronConstants `CompositeTemplate.nucleon_content`). This module gives both numbers as counts on the roots. **It does not derive the price**: see the last part.

**1. The half** (`down_advance`, `up_advance`). A light quark has eight left packets, one for each way along the axes of spacetime. The `σ = 5` directions are the three lines of space, each with both ways, and the two ways of time (`ParticleAction.MassHop.direction`). From each packet go four hops to the right. The mean step of the clock for these hops:

| Direction | `t+` | `t−` | x | y | z | Sum |
| --- | --- | --- | --- | --- | --- | --- |
| d | `0` | `1` | `1/2` | `1/2` | `1/2` | `5/2 = σ/2` |
| u | `−1` | `0` | `−1/2` | `−1/2` | `−1/2` | `−5/2` |
| s, by the way of the hop | `2` | `0` | `1` | `1` | `1` | `5 = σ` |

So the half is the mean step of a link that is silent for one half of its hops.

**2. Why the first d has none** (`pair_hops`, `three_not_kept`). The hops of u and d are opposite roots. If u and d hop together with opposite roots, the total of the pair is kept and the clock does not move. All three quarks can not do this together: the three hops of a nucleon never add to zero. So one u and one d make a pair, and one quark is odd. It is the second d in the neutron and the second u in the proton.

**3. What is not derived.** The odd quark of the neutron has `+σ/2`, which is the content that the row needs. The odd quark of the proton has `−σ/2`, and its row needs `0`. The two numbers follow together from three readings:

| | Reading | What is known |
| --- | --- | --- |
| a | The five directions have the same weight | Not derived |
| b | The hop to the right is counted, and the hop back is not | Not derived, and **it can not be left out**: there and back, no price at all tells u from d (`there_and_back`) |
| c | A step on is paid, and a step back is no credit | **One rule for each hop is enough.** No hop of d goes back and no hop of u goes on (`one_way`). So it is the same if it is asked of each hop, each direction or the sum (`no_credit`) |

`rows_ask`: with (a) and (b), these are the only prices that fit both rows, if standing still costs nothing. So what is missing is one thing, (b): **a reason why the pair of walls is read one way.** A price that does not see the way can not be the source of the difference of the neutron and the proton.

**4. It is not the line of s.** Its price in a baryon is written with `σ/2` too (HadronConstants `strangeStep`), but its link has the sum `σ` (`strange_advance`). So the two halves are not one rule by this count.
-/

namespace HadronAction.OddQuark
open ParticleAction.MassHop ParticleAction.StrangeLine HadronAction.JointRoutine E8Constants.PacketGaugeActions E8Action.ClockRing E8Action.ClockAlignment

/-- The step of the clock as a whole number: readings above half a refresh are steps back. -/
def signed (r : V) : ℤ := if (clockReading r).val ≤ 21 then (clockReading r).val else (clockReading r).val - 43

/-- The mean step of the clock over a list of hops. -/
def mean (l : List V) : ℚ := (l.map fun r => (signed r : ℚ)).sum / l.length

/-- The five directions. -/
def directions : List (Fin 5) := [0, 1, 2, 3, 4]

/-- The mean step for the hops of a light quark, by the direction of its packet. -/
def fromPackets (cL cR : Channels) : List ℚ :=
  directions.map fun a => mean (((packets 1 cL).filter fun p => direction p = some a).flatMap (branchesC 1 cL cR))

/-- The mean step for the hops of s, by the direction of the hop. -/
def byHops (cL cR : Channels) : List ℚ := directions.map fun a => mean ((linkRoots 0 cL cR).filter fun r => direction r = some a)

theorem down_steps : ∀ c : Fin 3, fromPackets (downL c) (downR c) = [0, 1, 1 / 2, 1 / 2, 1 / 2] := by decide +kernel
theorem up_steps : ∀ c : Fin 3, fromPackets (upL c) (upR c) = [-1, 0, -1 / 2, -1 / 2, -1 / 2] := by decide +kernel
theorem strange_steps : ∀ c : Fin 3, byHops (downL c) (downR c) = [2, 0, 1, 1, 1] := by decide +kernel

/-- **Over the five directions the clock moves `σ/2` with the hops of d.** -/
theorem down_advance (c : Fin 3) : (fromPackets (downL c) (downR c)).sum = (E8Substrate.E8Values.sigma : ℚ) / 2 := by
  rw [down_steps, E8Substrate.E8Values.sigma_eq]; norm_num

/-- With those of u it moves back by the same. -/
theorem up_advance (c : Fin 3) : (fromPackets (upL c) (upR c)).sum = -((E8Substrate.E8Values.sigma : ℚ) / 2) := by
  rw [up_steps, E8Substrate.E8Values.sigma_eq]; norm_num

/-- With those of s it moves `σ`, twice as far. -/
theorem strange_advance (c : Fin 3) : (byHops (downL c) (downR c)).sum = E8Substrate.E8Values.sigma := by
  rw [strange_steps, E8Substrate.E8Values.sigma_eq]; norm_num

/-! ## What the price has to see -/

/-- **Each hop of d to the right goes on in time or stands still, and each hop of u goes back or stands still.** -/
theorem one_way : ∀ c : Fin 3, (∀ r ∈ linkRoots 1 (downL c) (downR c), signed r = 0 ∨ signed r = 1) ∧ ∀ r ∈ linkRoots 1 (upL c) (upR c), signed r = 0 ∨ signed r = -1 := by decide +kernel

/-- The steps of the clock for the hops of a light quark, one list for each direction. -/
def steps (cL cR : Channels) : List (List ℤ) :=
  directions.map fun a => (((packets 1 cL).filter fun p => direction p = some a).flatMap (branchesC 1 cL cR)).map signed

theorem steps_are : ∀ c : Fin 3, steps (downL c) (downR c) = [[0, 0, 0, 0], [1, 1, 1, 1], [0, 1, 1, 0, 1, 0, 0, 1], [0, 1, 1, 0, 1, 0, 0, 1], [0, 1, 1, 0, 1, 0, 0, 1]] ∧
    steps (upL c) (upR c) = [[-1, -1, -1, -1], [0, 0, 0, 0], [-1, 0, 0, -1, 0, -1, -1, 0], [-1, 0, 0, -1, 0, -1, -1, 0], [-1, 0, 0, -1, 0, -1, -1, 0]] := by decide +kernel

/-- What a light quark pays for its hops, if a hop with the step `x` has the price `f x`: the mean for each direction, summed over the five. -/
def pays (f : ℤ → ℚ) (cL cR : Channels) : ℚ := ((steps cL cR).map fun l => (l.map f).sum / (l.length : ℚ)).sum

/-- **For each price.** Half of the hops stand still, and the other half is one step on for d and one step back for u. -/
theorem pays_is (f : ℤ → ℚ) (c : Fin 3) : pays f (downL c) (downR c) = 5 / 2 * (f 0 + f 1) ∧ pays f (upL c) (upR c) = 5 / 2 * (f 0 + f (-1)) := by
  constructor
  · rw [pays, (steps_are c).1]; simp; ring
  · rw [pays, (steps_are c).2]; simp; ring

/-- **If a step on costs one, and standing still and a step back cost nothing, then d pays `σ/2` and u pays nothing.** It does not matter if this is asked of each hop, of each direction or of the sum. -/
theorem no_credit (c : Fin 3) : pays (fun x => max (x : ℚ) 0) (downL c) (downR c) = (E8Substrate.E8Values.sigma : ℚ) / 2 ∧ pays (fun x => max (x : ℚ) 0) (upL c) (upR c) = 0 ∧
    ((fromPackets (downL c) (downR c)).map fun x => max x 0).sum = (E8Substrate.E8Values.sigma : ℚ) / 2 ∧ ((fromPackets (upL c) (upR c)).map fun x => max x 0).sum = 0 := by
  rw [(pays_is _ c).1, (pays_is _ c).2, down_steps, up_steps, E8Substrate.E8Values.sigma_eq]; norm_num

/-- **There and back no price tells u from d.** The hop back has the opposite step. -/
theorem there_and_back (f : ℤ → ℚ) (c : Fin 3) : pays f (downL c) (downR c) + pays (fun x => f (-x)) (downL c) (downR c) = pays f (upL c) (upR c) + pays (fun x => f (-x)) (upL c) (upR c) := by
  rw [(pays_is _ c).1, (pays_is _ c).1, (pays_is _ c).2, (pays_is _ c).2]; simp; ring

/-- **What the two rows ask for**: the odd d pays `σ/2` and the odd u nothing. This is so exactly if the prices of a step on and a step back differ by one, and a step back takes off what standing still costs. -/
theorem rows_ask (f : ℤ → ℚ) (c : Fin 3) : (pays f (downL c) (downR c) = (E8Substrate.E8Values.sigma : ℚ) / 2 ∧ pays f (upL c) (upR c) = 0) ↔ f 1 - f (-1) = 1 ∧ f (-1) = -f 0 := by
  rw [(pays_is _ c).1, (pays_is _ c).2, E8Substrate.E8Values.sigma_eq]
  push_cast
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-! ## The pair and the odd quark -/

/-- **u and d can hop together with opposite roots.** Then the total of the pair is kept, and the two clock readings add to zero. -/
theorem pair_hops : ∀ c c' : Fin 3, ∀ r ∈ linkRoots 1 (upL c) (upR c), -r ∈ linkRoots 1 (downL c') (downR c') ∧ clockReading r + clockReading (-r) = 0 := by decide +kernel

/-- One coordinate inside E8 that tells the links apart: a hop of d moves it by a fixed amount, and a hop of u by the opposite. -/
theorem inside : ∃ i : Fin 8, ∃ n : ℤ, n ≠ 0 ∧ ∀ c : Fin 3, (∀ r ∈ linkRoots 1 (downL c) (downR c), ParticleSubstrate.ClockSymmetry.internalProjection r i = n) ∧
    ∀ r ∈ linkRoots 1 (upL c) (upR c), ParticleSubstrate.ClockSymmetry.internalProjection r i = -n := by
  exact ⟨2, -1, by decide, by decide +kernel⟩

/-- **Three light quarks can not hop to the right together and keep the total**, for any flavours. So one quark of a nucleon is odd. -/
theorem three_not_kept (c : Fin 3 → Fin 3) (s : Fin 3 → Fin 2) (r : Fin 3 → V)
    (h : ∀ k, r k ∈ linkRoots 1 (.inl (c k, s k)) (.inr (.inl (c k, s k)))) : r 0 + r 1 + r 2 ≠ 0 := by
  obtain ⟨i, n, hn, H⟩ := inside
  intro e
  have t := congrArg (fun v => ParticleSubstrate.ClockSymmetry.internalProjection v i) e
  have add (a b : V) : ParticleSubstrate.ClockSymmetry.internalProjection (a + b) i = ParticleSubstrate.ClockSymmetry.internalProjection a i + ParticleSubstrate.ClockSymmetry.internalProjection b i := by
    simp only [ParticleSubstrate.ClockSymmetry.internalProjection, ParticleSubstrate.ClockSymmetry.sectorProjection, Matrix.mulVec_add, smul_add, Pi.sub_apply, Pi.add_apply]; ring
  have zero : ParticleSubstrate.ClockSymmetry.internalProjection (0 : V) i = 0 := by simp [ParticleSubstrate.ClockSymmetry.internalProjection, ParticleSubstrate.ClockSymmetry.sectorProjection]
  simp only [add, zero] at t
  have one (k : Fin 3) : ParticleSubstrate.ClockSymmetry.internalProjection (r k) i = n ∨ ParticleSubstrate.ClockSymmetry.internalProjection (r k) i = -n := by
    have m := h k
    generalize s k = a at m
    fin_cases a
    · exact .inr ((H (c k)).2 _ m)
    · exact .inl ((H (c k)).1 _ m)
  rcases one 0 with a | a <;> rcases one 1 with b | b <;> rcases one 2 with d | d <;> rw [a, b, d] at t <;> omega

end HadronAction.OddQuark
