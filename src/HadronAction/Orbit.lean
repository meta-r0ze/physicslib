import E8Transitions.RootHop
import E8Action.SingletJunction
import ParticleAction.ColourConfinement

/-!
# What holds the quarks of a nucleon in one place?

The twelve silent roots let a quark move with no step of the clock (`E8Transitions.ClockStep.silent_moves`). Its colour goes along.

* `free_min`: three quarks that only hop have their least rate at rest, spread over all places. So the hop does not hold them, and the exchanges of colours and of spins do not read a distance.
* `separated`: **the links do.** A quark that is `d` shells away from the other two costs `d · 171/172` or more in a refresh, since each shell between them has colour on some link.
* `trial`: let all three be at one place with no colour on a link. If this state is there, the mean price of the links in the least state is at most `43 · 12` prices of a hop.
* `two_axes`: `E8Action.SingletJunction.spread` counts links along the axes of a cube. One silent hop is two of them. So on the silent links that length can not be used as it is.

**By number** (`tools/quark_orbit.py`): one quark in the field of the other two. The distance depends on one ratio, the price of a link over the price of a hop. It is about `8` links for `0.13`, `2.4` for `1`, `1.2` for `3` and `0.3` for `8`.

With a price for spins alike this changes (`HadronAction.Together`).

**Premises.** The law of Gauss for colour, and the price of a link with colour in `ParticleAction.ColourConfinement`. That is a floor and no price of a pulse. The prices of the hops and the masses are put in.
-/

noncomputable section
namespace HadronAction.Orbit
open E8Transitions E8Action.SingletJunction ParticleAction.ColourConfinement

/-- One silent link with the other two quarks at the origin.
The supplied cubic junction counts two axis links for this displacement. -/
theorem two_axes : ∀ a : Fin 6,
    spread ![SilentLight.six a, 0, 0] = 2 ∧
    spread ![-SilentLight.six a, 0, 0] = 2 := by
  decide +kernel

/-- Three independent upper waves. The supplied prices t and masses m
belong to RootHop. The colour and spin rates are momentum independent. -/
theorem free_min (t m : Fin 3 → ℝ) (ht : ∀ i, 0 ≤ t i) (hm : ∀ i, 0 ≤ m i)
    (c k : ℝ) :
    let E := fun p : Fin 3 → Fin 3 → ℝ =>
      43 * (∑ i, RootHop.rate (RootHop.motion (t i) (p i))
        (RootHop.lift (t i) (m i) (p i))) - 3*c + 3*k/2
    E 0 = 43 * (∑ i, t i * m i) - 3*c + 3*k/2 ∧ ∀ p, E 0 ≤ E p := by
  intro E
  have e : E 0 = 43 * (∑ i, t i * m i) - 3*c + 3*k/2 := by
    unfold E
    have f (i : Fin 3) := (RootHop.pair_least (ht i) (hm i)).2
    simp only [Pi.zero_apply, f]
  refine ⟨e, fun p => ?_⟩
  rw [e]
  unfold E
  exact add_le_add_left (sub_le_sub_right (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => RootHop.least (ht i) (hm i) (p i)) (by norm_num)) _) _

/-- Finite shells around one separated quark. The supplied centre balance
is required only up to the other quarks. Each link is billed once. -/
theorem separated {L : Type} [DecidableEq L] (s : ℕ → Finset L)
    (disj : Pairwise (Function.onFun Disjoint s)) (d : ℕ) (b : L → ZMod 3)
    (balance : ∀ i < d, 1 + ∑ l ∈ s i, b l = 0) :
    (d : ℝ) * E8Constants.overhead ≤
      43 * ∑ l ∈ (Finset.range d).biUnion s, colourCost (fun j => b j ≠ 0) l := by
  let f := colourCost (fun j => b j ≠ 0)
  have each (i : ℕ) (hi : i ∈ Finset.range d) : fluxFloor ≤ ∑ l ∈ s i, f l := by
    obtain ⟨l,hl,hn⟩ := PersistenceMechanics.FluxShells.gauss_center
      (∅ : Finset Unit) (s i) (1 : ZMod 3) (fun _ => 0) b
      (by simpa using balance i (Finset.mem_range.mp hi)) one_ne_zero
    calc
      fluxFloor = f l := by simp [f,colourCost,hn]
      _ ≤ _ := Finset.single_le_sum (f := f) (fun j _ => colourCost_nonneg _ j) hl
  rw [Finset.sum_biUnion (disj.set_pairwise _)]
  have h := Finset.sum_le_sum each
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, fluxFloor,
    E8Substrate.E8Values.Delta_eq] at h
  change _ ≤ 43 * ∑ i ∈ Finset.range d, ∑ l ∈ s i, f l
  push_cast at h
  linarith

/-- The supplied trial is an admissible coincident configuration.
Its link contribution is zero. The kinetic and link expectations
add in a common state. A projected space can exclude the trial. -/
theorem trial (t m : Fin 3 → ℝ) (T V : ℝ)
    (floorT : 43 * (∑ i, t i * m i) ≤ T)
    (minimal : T + V ≤ 43 * (∑ i, t i * (m i + 12))) :
    V ≤ 43 * 12 * ∑ i, t i := by
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at minimal
  linarith

end HadronAction.Orbit
