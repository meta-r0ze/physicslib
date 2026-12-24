import E8Transitions.TickCount
import E8Transitions.SplitRecord

/-!
# One node or two?

Two ticks `r` and `s` at a right angle are one message at the tipping point (`TickCount.two_ticks`). One node can take them one after the
other, in either order. Two nodes can take them side by side. Can E8 tell which?

* `both_blind`: a third message that meets both ticks is blind to their order. It can still distinguish different unordered pairs.
* `one_tells`: a message that meets only one of the ticks can tell, unless it is at a right angle to both.

**Who can be that message?** Let a neighbour take the forward tick `p` and meet the tick `r`. It gives off a copy of `r` for each unit of
overlap (`SplitRecord.record_price`). Nothing may go backward.
* `in_step_blind`: a neighbour in step has `p = r`. Two equal messages have one way out, so nothing is recorded.
* `who_records`: a neighbour records exactly if `p · r = 1`. Its tick is then one minimum out of step with `r`.
* `the_record`: the reflected probe is `p - r` and the emitted copy is `r`. This message costs one minimum, counts no tick and moves
  no clock. `every_silent_root`: these messages are exactly the 22 roots that leave the clock alone (`ClockRing.silent_roots`).

The equal-input test concerns two minimum outputs only.

**Premises:** those of `SplitRecord` and `TickCount`. No part of a meeting goes backward (Causality).
-/

noncomputable section
open Matrix
namespace E8Transitions.TickRecord
open E8Substrate E8Substrate.Lattices E8Substrate.E8Unique E8Substrate.Splitting E8Action.ClockRing TickCount SplitRecord

/-- A forward tick. -/
def Tick (r : V) : Prop := r ∈ rootList ∧ clockReading r = 1

/-- **Meeting both ticks tells nothing.** The order of the ticks does not matter to any message. -/
theorem both_blind {r s : V} (right : B gram r s = 0) (p : V) : meet gram r s p = meet gram s r p := by
  rw [meet, meet, flip_flip (by rw [B_comm hyp_gram]; exact right), flip_flip right]; abel

/-- **Meeting one tick can tell.** -/
theorem one_tells {r s : V} (hr : B gram r r = 2) (hs : B gram s s = 2) (right : B gram r s = 0) (p : V) :
    Splitting.flip gram r p = Splitting.flip gram s p ↔ B gram p r = 0 ∧ B gram p s = 0 := by
  constructor
  · intro e
    have e : B gram p r • r = B gram p s • s := sub_right_injective e
    have e1 := congrArg (fun y => B gram y r) e
    have e2 := congrArg (fun y => B gram y s) e
    simp only [B_smul_left, hr, hs, right, B_comm hyp_gram s r] at e1 e2
    omega
  · rintro ⟨h1, h2⟩
    simp [Splitting.flip, h1, h2]

/-- **In step, nothing is recorded.** Two equal messages of the least cost come out as they went in. -/
theorem in_step_blind {r c : V} (hr : B gram r r = 2) (hc : B gram c c = 2) (hd : B gram (r + r - c) (r + r - c) = 2) : c = r := by
  rcases Threshold.narrow hyp_gram hr hr (by rw [hr]; norm_num) hc hd with e | e <;> exact e

/-- A neighbour's tick after the meeting, and what it gives off, together are its tick. -/
theorem given_off (p r : V) : Splitting.flip gram r p + B gram p r • r = p := by simp [Splitting.flip]

/-- **Who records.** Something is given off and nothing goes backward, exactly for a tick that overlaps `r` by one. -/
theorem who_records {p r : V} (hp : Tick p) (hr : Tick r) :
    (B gram p r ≠ 0 ∧ 0 ≤ pairing (Splitting.flip gram r p) count ∧ 0 ≤ pairing (B gram p r • r) count) ↔ B gram p r = 1 := by
  have c1 : pairing p count = 1 := forward_one p hp.1 hp.2
  have c2 : pairing r count = 1 := forward_one r hr.1 hr.2
  have e2 : pairing (B gram p r • r) count = B gram p r := by
    change B gram _ _ = _; rw [B_smul_left]; change _ * pairing r count = _; rw [c2, mul_one]
  have e1 : pairing (Splitting.flip gram r p) count = 1 - B gram p r := by
    rw [Splitting.flip, sub_eq_add_neg, pair_add_left, pair_neg_left, e2, c1]; ring
  rw [e1, e2]
  omega

/-- **The record is the difference of the ticks.** -/
theorem the_record {p r : V} (hp : Tick p) (hr : Tick r) (h : B gram p r = 1) :
    Splitting.flip gram r p = p - r ∧ pairing (p - r) (p - r) = 2 ∧ pairing (p - r) count = 0 ∧ clockReading (p - r) = 0 := by
  have qp : B gram p p = 2 := rootList_roots p hp.1
  have qr : B gram r r = 2 := rootList_roots r hr.1
  have ne : p ≠ r := by rintro rfl; omega
  refine ⟨by rw [Splitting.flip, h, one_smul], ?_, (out_of_step hp hr ne).2⟩
  change B gram _ _ = 2
  rw [Q_sub hyp_gram]; omega

/-- **The records are the 22 silent roots.** Every root that leaves the clock alone is the difference of two forward ticks. (`the_record`
gives the converse.) -/
theorem every_silent_root : ∀ d ∈ rootList, clockReading d = 0 →
    ∃ p ∈ rootList, clockReading p = 1 ∧ ∃ r ∈ rootList, clockReading r = 1 ∧ p - r = d := by decide +kernel


open Classical in
/-- An unordered reflection record retains both orders. Filtering by that
record cannot factor the amplitude when both orders were live. -/
theorem unordered_entangled {r s : V} (right : B gram r s = 0)
    (p : V) (M : V → V → ℂ) (hr : M r r = 0)
    (a : M r s ≠ 0) (b : M s r ≠ 0) :
    ¬ ∃ u v : V → ℂ, ∀ i j,
      (if meet gram i j p = meet gram r s p then M i j else 0) = u i * v j := by
  rintro ⟨u,v,e⟩
  have h := e r r
  have f := e r s
  have g := e s r
  simp only [hr, ite_self] at h
  simp only [↓reduceIte] at f
  simp only [both_blind right p, ↓reduceIte] at g
  rcases mul_eq_zero.mp h.symm with w | w
  · exact a (by rw [f, w, zero_mul])
  · exact b (by rw [g, w, mul_zero])

end E8Transitions.TickRecord
