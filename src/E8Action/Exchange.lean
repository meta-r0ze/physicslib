import E8Action.Link.FieldMoves
import E8Action.Machine.RegisterExchange
import E8Action.ClockAlignment
import E8Substrate.Splitting

/-!
# Does E8 have a move that looks?

`E8Action.SlotMoves`: a square and the hop of a charge need a move that looks before it acts, and routing never looks. `E8Action.FieldMoves`: each of the two is one plain rule, **all parties go over if what is kept allows it**. Which part of this does E8 have?

| Event | Does it look? | Lean |
| --- | --- | --- |
| Reflections in fixed roots, in any order | **No.** What they do to a sum is the sum of what they do | `flip_straight`, `words_straight` |
| **A meeting: `p` is reflected in the step that another message `r` holds** | **Yes.** An empty place does nothing, a step that `p` overlaps moves it | `meets_asks`, `meets_not_straight` |
| Four meetings in turn, with `a, b, a, b` | It looks at two places at once. Both are as before, and no clean place is needed | `two_conditions` |

**So E8 has the condition, if one message can act on another as its root.** This is the premise of `E8Transitions.SplitRecord`, and no module derives it. The machine reflects in roots that are fixed or that a clock switches.

**What it costs.** A meeting takes the overlap times `r` from `p`, and `r` stays. So the sum of the steps is not kept.
* `two_alone`: two messages of the least cost that keep their sum and their cost do nothing or change places, if what comes out is made of what went in. **So two are not enough.** To get another pair with the same sum something has to choose it.
* `sum_kept`: **three are.** Let `p` and `q` both meet `r`. The sum is kept exactly if their overlaps with `r` cancel. Then one gives a step and the other takes it, `r` is as before and no cost changes.
* `exchange`: do this if the sum is kept, and nothing if not. `exchange_is_hop`: **this is the hop of a charge with its unit, state for state** (`E8Action.SlotMoves.carried`). `there_are`: the roots hold such steps.
* For a square each corner has to be kept and not only one sum. `labels_tell`: four steps that overlap by one each do for labels of the corners. `places_do_not_tell`: the places of the corners do not.

**What is still missing: who asks if the sum is kept?** In `exchange` the question is put in. A meeting does not ask it. The machine has the same exchange on carriers, and the same gap (`E8Action.RegisterExchange`).

**A system of two messages** (`shares`). Fix the sum of two messages that overlap by `0` or `−1`. There are `14` or `56` ordered ways to share it, and from the pair each other way is reached in one exchange, up to a change of places. So which way the sum is shared does not last. What can last is a pattern over all ways. If all exchanges count alike, the levels of the patterns are whole numbers in units of one angle (`tools/exchange_levels.py`, by number):

| Overlap | Ways | Levels, with how many patterns each |
| --- | --- | --- |
| `1` | 2 | `1` (1), `−1` (1) |
| `0` | 14 | `12` (1), `0` (7), `−2` (6) |
| `−1` | 56 | `27` (1), `9` (7), `−1` (27), `−3` (21) |

The ratios have no free number in them. That the exchanges run at all, and at one place, is a premise. These are no particles: the particles of the repo are in ParticleAction and do not use this.

**Premises.** A message that is met acts as the root of the reflection. Messages that meet are at one place.
-/

noncomputable section
open Matrix
namespace E8Action.Exchange
open E8Substrate E8Substrate.Lattices E8Substrate.E8Unique E8Substrate.Splitting E8Action.ClockRing E8Action.ClockAlignment

variable {A : Matrix (Fin 8) (Fin 8) ℤ} {a b p q r : Fin 8 → ℤ}

/-! ## A fixed root asks nothing -/

/-- A rule on addresses that respects sums of three. -/
def Straight (f : (Fin 8 → ℤ) → Fin 8 → ℤ) : Prop := ∀ x y z, f (x + y + z) = f x + f y + f z

theorem flip_straight (A : Matrix (Fin 8) (Fin 8) ℤ) (r : Fin 8 → ℤ) : Straight (Splitting.flip A r) := fun x y z => by
  simp only [Splitting.flip, B_add_left, add_smul]; abel

/-- **Each word of fixed roots is of this kind**, so it does the same whatever the address holds. -/
theorem words_straight (A : Matrix (Fin 8) (Fin 8) ℤ) (w : List (Fin 8 → ℤ)) : Straight fun x => w.foldr (Splitting.flip A) x := by
  induction w with
  | nil => exact fun _ _ _ => rfl
  | cons r w ih => intro x y z; have := ih x y z; dsimp only at this; simp only [List.foldr_cons]; rw [this, flip_straight]

/-! ## A message as the root -/

/-- `p` meets `r`: it is reflected in the step that `r` holds. `r` stays. -/
def meets (A : Matrix (Fin 8) (Fin 8) ℤ) (s : (Fin 8 → ℤ) × (Fin 8 → ℤ)) : (Fin 8 → ℤ) × (Fin 8 → ℤ) := (Splitting.flip A s.2 s.1, s.2)

theorem flip_empty (p : Fin 8 → ℤ) : Splitting.flip A 0 p = p := by simp [Splitting.flip]

/-- **A meeting has a condition.** Nothing happens if the other place is empty, and something does if it holds a step that `p` overlaps. It loses nothing. No rule for `p` alone does it. -/
theorem meets_asks (hr : B A r r = 2) (ne : B A p r ≠ 0) : meets A (p, 0) = (p, 0) ∧ (meets A (p, r)).1 ≠ p ∧ meets A (meets A (p, r)) = (p, r) ∧ ¬∃ f : (Fin 8 → ℤ) → Fin 8 → ℤ, ∀ s : (Fin 8 → ℤ) × (Fin 8 → ℤ), (meets A s).1 = f s.1 := by
  have moved : Splitting.flip A r p ≠ p := fun h => by
    have : B A p r • r = 0 := by simpa [Splitting.flip] using h
    rcases smul_eq_zero.1 this with z | z
    · exact ne z
    · rw [z] at hr; simp [B] at hr
  refine ⟨by simp [meets, flip_empty], moved, by simp [meets, flip_twice hr], ?_⟩
  rintro ⟨f, hf⟩
  have x := hf (p, 0)
  have y := hf (p, r)
  simp only [meets, flip_empty] at x y
  exact moved (y.trans x.symm)

/-- **It is not straight in the pair.** -/
theorem meets_not_straight (hr : B A r r = 2) (ne : B A p r ≠ 0) : ¬∀ s t u : (Fin 8 → ℤ) × (Fin 8 → ℤ), meets A (s + t + u) = meets A s + meets A t + meets A u := by
  intro h
  have := congrArg Prod.fst (h (p, 0) (0, r) 0)
  simp only [meets, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, add_zero, zero_add, flip_empty] at this
  rw [show Splitting.flip A r 0 = 0 by simp [Splitting.flip, B], add_zero] at this
  have m := (meets_asks hr ne).2.1
  exact m this

/-- **Two conditions at once.** `p` meets `a`, `b`, `a`, `b` in turn. If one of the two places is empty, `p` comes back. If both hold steps that overlap by one, it does not, and the third time round it does. The two places are as before, and no clean place was used. -/
theorem two_conditions (h : Hyp A) (ha : B A a a = 2) (hb : B A b b = 2) (ab : B A a b = -1) :
    (∀ p, Splitting.flip A a (Splitting.flip A 0 (Splitting.flip A a (Splitting.flip A 0 p))) = p) ∧ (∀ p, Splitting.flip A 0 (Splitting.flip A b (Splitting.flip A 0 (Splitting.flip A b p))) = p) ∧ Splitting.flip A a (Splitting.flip A b (Splitting.flip A a (Splitting.flip A b a))) ≠ a := by
  refine ⟨fun p => by simp only [flip_empty, flip_twice ha], fun p => by simp only [flip_empty, flip_twice hb], ?_⟩
  have ba : B A b a = -1 := by rw [B_comm h, ab]
  have e1 : Splitting.flip A b a = a + b := by simp [Splitting.flip, ab]
  have e2 : Splitting.flip A a (a + b) = b := by simp only [Splitting.flip, B_add_left, ha, ba]; module
  have e3 : Splitting.flip A b b = -b := by simp only [Splitting.flip, hb]; module
  have e4 : Splitting.flip A a (-b) = -b - a := by simp only [Splitting.flip, B_neg_left, ba]; module
  rw [e1, e2, e3, e4]
  intro k
  have := congrArg (fun z => B A z a) k
  simp only [sub_eq_add_neg, B_add_left, B_neg_left, ba, ha] at this
  omega

/-! ## Two messages alone -/

/-- **Two messages that keep their sum and their cost do nothing or change places**, if what comes out is made of what went in. -/
theorem two_alone (h : Hyp A) (hp : B A p p = 2) (hq : B A q q = 2) (o : B A p q = 1 ∨ B A p q = 0 ∨ B A p q = -1) (m n : ℤ)
    (c : B A (m • p + n • q) (m • p + n • q) = 2) (d : B A (p + q - (m • p + n • q)) (p + q - (m • p + n • q)) = 2) : (m = 1 ∧ n = 0) ∨ (m = 0 ∧ n = 1) := by
  have qp := B_comm h q p
  have e : p + q - (m • p + n • q) = (1 - m) • p + (1 - n) • q := by module
  rw [e] at d
  simp only [B_add_left, B_add_right, B_smul_left, B_smul_right, hp, hq, qp] at c d
  rcases o with o | o | o <;> rw [o] at c d
  · have : m + n = 1 := by nlinarith
    have : n = 1 - m := by omega
    subst this
    have : m * (m - 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with z | z <;> omega
  · have : m + n = 1 := by nlinarith
    have : n = 1 - m := by omega
    subst this
    have : m * (m - 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with z | z <;> omega
  · have : m + n = 1 := by nlinarith
    have : n = 1 - m := by omega
    subst this
    have : m * (m - 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with z | z <;> omega

/-! ## Three messages -/

/-- Both `p` and `q` meet `r`. -/
def bothMeet (A : Matrix (Fin 8) (Fin 8) ℤ) (r : Fin 8 → ℤ) (s : (Fin 8 → ℤ) × (Fin 8 → ℤ)) : (Fin 8 → ℤ) × (Fin 8 → ℤ) := (Splitting.flip A r s.1, Splitting.flip A r s.2)

/-- **The sum is kept exactly if the two overlaps with `r` cancel.** Then what one gives the other takes, `r` is as before, and no cost changes. -/
theorem sum_kept (h : Hyp A) (hr : B A r r = 2) (s : (Fin 8 → ℤ) × (Fin 8 → ℤ)) :
    ((bothMeet A r s).1 + (bothMeet A r s).2 = s.1 + s.2 ↔ B A s.1 r + B A s.2 r = 0) ∧ bothMeet A r (bothMeet A r s) = s ∧
      B A (bothMeet A r s).1 (bothMeet A r s).1 = B A s.1 s.1 ∧ B A (bothMeet A r s).2 (bothMeet A r s).2 = B A s.2 s.2 := by
  refine ⟨?_, Prod.ext (flip_twice hr _) (flip_twice hr _), flip_keeps h hr _ _, flip_keeps h hr _ _⟩
  have e : (bothMeet A r s).1 + (bothMeet A r s).2 = s.1 + s.2 - (B A s.1 r + B A s.2 r) • r := by simp only [bothMeet, Splitting.flip]; module
  rw [e, sub_eq_self, smul_eq_zero]
  refine or_iff_left fun z => ?_
  rw [z] at hr; simp [B] at hr

/-- **The exchange**: both meet `r` if the sum is kept, and nothing happens if not. This is `RegisterExchange.exchange`, with addresses as labels. -/
def exchange (hr : B A r r = 2) : Equiv.Perm ((Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  let e : Equiv.Perm (Fin 8 → ℤ) := Function.Involutive.toPerm (Splitting.flip A r) (flip_twice hr)
  RegisterExchange.exchange e e (flip_twice hr) (flip_twice hr) id id

/-- **It is the hop of a charge with its unit.** Let `p` overlap `r` by `−1` and `q` by `1`. The charge is at `p` or at `p + r`, the unit at `q` or at `q − r`. If both are at the start they go over together, if both are at the end they come back, and if one of them is missing nothing happens. -/
theorem exchange_is_hop (h : Hyp A) (hr : B A r r = 2) (hp : B A p r = -1) (hq : B A q r = 1) :
    exchange hr (p, q) = (p + r, q - r) ∧ exchange hr (p + r, q - r) = (p, q) ∧ exchange hr (p + r, q) = (p + r, q) ∧ exchange hr (p, q - r) = (p, q - r) := by
  have p' : B A (p + r) r = 1 := by rw [B_add_left, hp, hr]; rfl
  have q' : B A (q - r) r = -1 := by rw [sub_eq_add_neg, B_add_left, B_neg_left, hq, hr]; rfl
  have fp : Splitting.flip A r p = p + r := by simp only [Splitting.flip, hp]; module
  have fq : Splitting.flip A r q = q - r := by simp only [Splitting.flip, hq]; module
  have fp' : Splitting.flip A r (p + r) = p := by simp only [Splitting.flip, p']; module
  have fq' : Splitting.flip A r (q - r) = q := by simp only [Splitting.flip, q']; module
  have k (s : (Fin 8 → ℤ) × (Fin 8 → ℤ)) := (sum_kept h hr s).1
  have ex (s : (Fin 8 → ℤ) × (Fin 8 → ℤ)) : exchange hr s = if (bothMeet A r s).1 + (bothMeet A r s).2 = s.1 + s.2 then bothMeet A r s else s := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [ex]
  · rw [ite_eq_left ((k _).2 (by simp only [hp, hq]; rfl))]; exact Prod.ext fp fq
  · rw [ite_eq_left ((k _).2 (by simp only [p', q']; rfl))]; exact Prod.ext fp' fq'
  · rw [ite_eq_right fun z => absurd ((k _).1 z) (by simp only [p', hq]; decide)]
  · rw [ite_eq_right fun z => absurd ((k _).1 z) (by simp only [hp, q']; decide)]

/-- Four such messages are there among the roots. -/
theorem there_are : ∃ r ∈ rootList, ∃ p ∈ rootList, ∃ q ∈ rootList, pairing p r = -1 ∧ pairing q r = 1 ∧ pairing p q = 0 := by decide +kernel

/-! ## Labels for the corners of a square -/

/-- **Four steps that overlap by one each tell the four corners apart**: a sum of them is empty only if each number is. So with such a label for each corner, the sum of the labels of all units says what each corner holds. -/
theorem labels_tell (v : Fin 4 → Fin 8 → ℤ) (g : ∀ i j, B A (v i) (v j) = if i = j then 2 else 1) (k : Fin 4 → ℤ) (z : ∑ i, k i • v i = 0) : k = 0 := by
  have e (j : Fin 4) : k j + ∑ i, k i = 0 := by
    have := congrArg (fun x => B A x (v j)) z
    simp only [Fin.sum_univ_four, B_add_left, B_smul_left, g] at this
    rw [show B A 0 (v j) = 0 by simp [B]] at this
    rw [Fin.sum_univ_four]
    fin_cases j <;> simp at this ⊢ <;> omega
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  rw [Fin.sum_univ_four] at e0 e1 e2 e3
  funext j; fin_cases j <;> simp <;> omega

/-- **The places themselves do not.** Take the two hops of a square as labels of its links. If all four units go over, the sum of their places can stay the same although the corners change. -/
theorem places_do_not_tell : ∃ s : Fin 4 → Bool, let at' : Fin 4 → Fin 2 → ℤ := ![![0, 0], ![1, 0], ![1, 1], ![0, 1]]
    (∑ i, at' (if s i then i else i + 1) = ∑ i, at' (if !s i then i else i + 1)) ∧ E8Action.FieldMoves.corner s ≠ E8Action.FieldMoves.corner fun i => !s i := by
  unfold E8Action.FieldMoves.corner; decide +kernel

/-! ## What two messages with one sum can become -/

/-- The pairs of least steps with the sum of `p` and `q`, counted in order. -/
def pairs (p q : V) : List V := rootList.filter fun c => pairing (p + q - c) (p + q - c) = 2

/-- The steps `r` with which `p` and `q` exchange something. -/
def movers (p q : V) : List V := rootList.filter fun r => pairing (p + q) r = 0 ∧ pairing p r ≠ 0

/-- One pair for each overlap `1`, `0`, `−1`. -/
def first : V := ![1, 0, 0, 0, 0, 0, 0, 0]
def second : Fin 3 → V := ![![-1, -3, -3, -5, -4, -3, -2, -1], ![-2, -3, -4, -6, -5, -4, -3, -2], ![-2, -3, -3, -5, -4, -3, -2, -1]]

/-- **Counts.** Two messages that overlap by `1`, `0`, `−1`. Ordered pairs with their sum: `2`, `14`, `56`. Steps with which they exchange something: `2`, `24`, `54`. **Each way to share the sum is reached in one exchange**, or it is the pair as it was. -/
theorem shares : ∀ i : Fin 3, pairing first first = 2 ∧ pairing (second i) (second i) = 2 ∧ pairing first (second i) = ![1, 0, -1] i ∧ (pairs first (second i)).length = ![2, 14, 56] i ∧ (movers first (second i)).length = ![2, 24, 54] i ∧
    ∀ c ∈ pairs first (second i), c = first ∨ c = second i ∨ ∃ r ∈ movers first (second i), Splitting.flip gram r first = c ∨ Splitting.flip gram r (second i) = c := by decide +kernel

end E8Action.Exchange
