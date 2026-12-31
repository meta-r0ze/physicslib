import HadronAction.OddQuark
import HadronSubstrate.Units

/-!
# What must a nucleon hold ahead, so that its clock never runs dry?

A hop from the left wall to the right one moves the clock on for d and back for u, and the hop home undoes it (`OddQuark.down_advance`, `up_advance`). So there and back the sum is zero for both, and no price for each step tells u from d (`OddQuark.there_and_back`).

**A reserve does tell them.** The clock of the whole gives its steps evenly. A quark that goes ahead first asks for steps that are not there yet, so the whole has to hold them. A quark that falls behind first asks for none, and it comes home in time.

* `reserve`: for a way out with the step `a` and the way home with `−a`, the least that is held is `max a 0`. It is not the sum, and not a price for each step.
* `baryon`: the steps of three light quarks add up to `σ/2` for each d less each u.
* `nucleon`: **so the neutron holds `σ/2` and the proton holds nothing.** This is the content of both rows (HadronConstants `CompositeTemplate`), with no credit for a step back put in.
* `other_wall`: if the refresh starts at the right wall, it is the other way round.

* `not_for_strange`: **the rule does not carry over to wholes with an s.** With the steps `σ` of an s (`OddQuark.strange_advance`) the reserve breaks the sum rule of Coleman and Glashow by `σ/2`, since only the proton is cut off at zero. Any rule with one part for each quark and one for each pair keeps that sum rule (HadronConstants `ColemanGlashow`), and what is measured keeps it. So if the reserve is the reason for the neutron, it is one only for wholes of light quarks, or another term makes up for it.

So three readings of `OddQuark` (one way only, no credit, and the way) go over to two: that nothing may be owed to the clock at any time, and one bit, **that a refresh starts at the left wall.**

**Premises.** No debt to the clock at any point of a refresh. The refresh goes out from the left wall and home once. The five directions have the same weight. The steps of the three quarks add up on the one clock of the whole.
-/

namespace HadronAction.ClockReserve
open E8Substrate.E8Values ParticleAction.MassHop ParticleAction.StrangeLine HadronAction.JointRoutine

/-- What is held is enough if it covers the start, the way out and the way home. -/
def Enough (a r : ℚ) : Prop := 0 ≤ r ∧ a ≤ r ∧ a + -a ≤ r

/-- **The least reserve is the step ahead, or nothing.** -/
theorem reserve (a : ℚ) : IsLeast {r | Enough a r} (max a 0) := by
  refine ⟨⟨le_max_right _ _, le_max_left _ _, by rw [add_neg_cancel]; exact le_max_right _ _⟩, fun r h => max_le h.2.1 h.1⟩

/-- The steps of `d` down quarks and `u` up quarks on the way out. -/
def ahead (d u : ℕ) (c : Fin 3) : ℚ :=
  d * (OddQuark.fromPackets (downL c) (downR c)).sum + u * (OddQuark.fromPackets (upL c) (upR c)).sum

theorem baryon (d u : ℕ) (c : Fin 3) : ahead d u c = (sigma : ℚ) / 2 * ((d : ℚ) - u) := by
  rw [ahead, OddQuark.down_advance, OddQuark.up_advance]; ring

/-- **The neutron holds `σ/2`, the proton nothing.** -/
theorem nucleon (c : Fin 3) : IsLeast {r | Enough (ahead 2 1 c) r} ((sigma : ℚ) / 2) ∧ IsLeast {r | Enough (ahead 1 2 c) r} 0 := by
  have s : (0 : ℚ) ≤ (sigma : ℚ) / 2 := by positivity
  have n : ahead 2 1 c = (sigma : ℚ) / 2 := by rw [baryon]; push_cast; ring
  have p : ahead 1 2 c = -((sigma : ℚ) / 2) := by rw [baryon]; push_cast; ring
  have hn := reserve (ahead 2 1 c)
  have hp := reserve (ahead 1 2 c)
  rw [n, max_eq_left s] at hn
  rw [p, max_eq_right (neg_nonpos.2 s)] at hp
  rw [n, p]
  exact ⟨hn, hp⟩

/-- From the other wall the two change places. -/
theorem other_wall (c : Fin 3) : -(ahead 2 1 c) = ahead 1 2 c := by
  rw [baryon, baryon]; push_cast; ring

/-- The reserve with `s` strange quarks, each with the steps `σ`. -/
def withStrange (d u s : ℕ) : ℚ := max ((sigma : ℚ) / 2 * ((d : ℚ) - u) + sigma * s) 0

/-- **The sum rule fails by `σ/2`**: `Ξ⁻ − Ξ⁰` against `(Σ⁻ − Σ⁺) − (n − p)`. -/
theorem not_for_strange : (withStrange 1 0 2 - withStrange 0 1 2) - ((withStrange 2 0 1 - withStrange 0 2 1) - (withStrange 2 1 0 - withStrange 1 2 0)) = -((sigma : ℚ) / 2) := by
  norm_num [withStrange, sigma_eq]

end HadronAction.ClockReserve
