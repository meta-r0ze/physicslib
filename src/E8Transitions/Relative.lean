import E8Transitions.TickCount
import PersistenceMechanics.Growth
import E8Substrate.Translation
import E8Transitions.RestTicks

/-!
# E8 as the pattern of differences

E8 need not be a thing that nodes sit on. It is the pattern that the differences between persisting nodes have to follow
(`E8Substrate.Main.persistence_selects`). A step that all share is no difference (`TickCount.in_step`,
`PersistenceMechanics.ReversibleEncoding.differences_eq_iff`). So the state of two nodes is their difference `d`, a vector of E8, and its
cost is the norm of `d`.

Let one node take the step `r` each tick and the other the step `s`.
* `pair`: the difference then obeys PM's three requirements, for every `r` and `s`. Nothing outside is needed.
* `together`: in step, the state repeats at every tick.
* `apart`: out of step, it never comes back, and the cost of the difference passes every bound. This is `PMCosmology.Growth.repeat_or_grow`.
* `ticks_part`: two nodes that take different forward ticks take steps of the same cost at every tick, and their difference counts no tick.
  So what grows is not time, and no step pays for it.
* `rest_parts`: the two halves of a node at rest part in this way, to opposite sides in space.
* `scaling`: let any number of nodes start together and keep their steps. After `n` ticks every difference is `n` times the difference of
  the steps. So all differences grow by the same factor, and the farther two nodes are, the faster they part. `Space.scaling_in_space` reads
  this in space, where it is Hubble's law.

Here nothing is added to E8, no node is added, and nobody has to pay for growth. The rate falls as `1/n`. It is not a constant rate.

**The cost of a difference is its norm in E8. It is not the distance in space.** Two different ticks can part without bound in E8 and stay at
the same place in space (`Space.hidden_growth`).

**Premise:** nodes keep their steps. **Not derived:** that they start together, which steps they take, and what a meeting does.
-/

noncomputable section
open Matrix Filter
namespace E8Transitions.Relative
open E8Substrate E8Substrate.Lattices E8Substrate.E8Unique E8Substrate.Splitting E8Action.ClockRing PersistenceMechanics

/-- The difference of two nodes that take the steps `r` and `s`. -/
def pair (r s : V) : Requirements.PMRequirements V where
  step d := d + (s - r)
  cost d := (pairing d d : ℝ)
  finiteness c := by
    have h := (Translation.posDef_iff_finite_levels (A := gram) gram_symmetric).1 hyp_gram.pos ⌊c⌋
    exact h.subset fun d hd => Int.le_floor.2 hd
  conservation := add_left_injective _
  causality y := ⟨y - (s - r), sub_add_cancel _ _⟩

theorem after (r s d : V) (n : ℕ) : (pair r s).step^[n] d = d + n • (s - r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change d + n • (s - r) + (s - r) = _
    rw [succ_nsmul, add_assoc]

/-- **In step, the state repeats.** -/
theorem together (r d : V) : (pair r r).step d = d := by change d + (r - r) = d; simp

/-- **Out of step, the difference grows without bound.** -/
theorem apart {r s : V} (ne : r ≠ s) (d : V) :
    Tendsto (fun n => (pair r s).cost ((pair r s).step^[n] d)) atTop atTop := by
  refine (Growth.repeat_or_grow (pair r s) d).resolve_left ?_
  rintro ⟨n, hn, e⟩
  rw [after, add_eq_left] at e
  exact ne (sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_left hn.ne')).symm

/-- **Different ticks part.** The steps cost the same, the difference counts no tick, and it grows without bound. -/
theorem ticks_part {r s : V} (hr : TickRecord.Tick r) (hs : TickRecord.Tick s) (ne : r ≠ s) (d : V) :
    pairing r r = pairing s s ∧ pairing (s - r) TickCount.count = 0 ∧
      Tendsto (fun n => (pair r s).cost ((pair r s).step^[n] d)) atTop atTop :=
  ⟨(rootList_roots r hr.1).trans (rootList_roots s hs.1).symm, (TickCount.out_of_step hs hr ne.symm).2.1, apart ne d⟩

/-- **The two halves of rest part in space.** -/
theorem rest_parts : ∀ r ∈ RestTicks.spacetimeTicks, ∀ s ∈ RestTicks.spacetimeTicks, r + s = RestTicks.rest →
    r ≠ s ∧ ∃ d ∈ E8Action.ClockAlignment.sliceRoots, pairing (s - r) d ≠ 0 := by decide +kernel

/-- **All distances grow alike.** -/
theorem scaling {ι : Type*} (v : ι → V) (z : V) (n : ℕ) (i j : ι) :
    n • ((z + (n + 1) • v i) - (z + (n + 1) • v j)) = (n + 1) • ((z + n • v i) - (z + n • v j)) := by
  simp only [add_sub_add_left_eq_sub, ← smul_sub, smul_smul, mul_comm]

/-- After `n` ticks from a common start, the distance squared is `n²` times that of the steps. -/
theorem distance (r s z : V) (n : ℕ) :
    pairing ((z + n • s) - (z + n • r)) ((z + n • s) - (z + n • r)) = n ^ 2 * pairing (s - r) (s - r) := by
  rw [add_sub_add_left_eq_sub, ← smul_sub, ← natCast_zsmul]
  change B gram _ _ = _ * B gram _ _
  rw [B_smul_left, B_smul_right]; ring

end E8Transitions.Relative
