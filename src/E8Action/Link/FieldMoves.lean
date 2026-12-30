import E8Action.Link.SlotMoves
import PersistenceMechanics.KeptMove
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# The least a field can do, and the least a charge can do

What changes of the numbers on the links does Gauss allow? This is about any links between any places, then about the lattice.

**1. The field alone.** Such a change must not be seen at any place.

| Statement | Lean |
| --- | --- |
| Each such change has a way round in it, along which it runs | `goes_on`, `goes_round` |
| If none has fewer of its links, it is one way round with the same number of units on each link | `least_is_ring` |
| So with one unit on each link it is the least of its kind | `ring_out`, `ring_at` |
| It has three links or more if no two links join the same places, and four or more if there are two kinds of places | `least_three` |
| **On the three axes of space the least is a square** | `square_least`, `four_is_square` |
| **On the twelve links of the slice of D₄ it is a triangle** | `triangle_least`, `six_slice` |

These two are on the wide lattice. A closed world has more ways round, straight across it: `L` links if it is `L` places wide. With `L = 3` there is one shorter than a square, and with `L = 4` one as short. From `L = 5` on squares are alone at four. A way across changes the total on each axis, and a square does not.

**2. What is chosen.** Gauss does not choose the least, it only says what there is. `from_empty`: from empty links the price `q n²/2` does choose it: the price number is at least the number of links, and reaches it with one unit each. `in_field`: in a field this fails, and two units can be cheaper than one. With one unit on each link all states have one price, so it chooses nothing. A fee for each link that is written would choose the least number of links. No module derives such a fee for links.

**3. One unit on each link, one square.** `alike`: only two of its 16 states look alike to all corners, the two that go round. So `square_only`: **a rule that loses nothing and that the corners do not see is the turn of the square, or nothing.** For amplitudes (`amplitude_blocks`) the 14 others have a phase each, and the two have a table of two by two: four angles. `two_phases`: if both ways round count alike, two are left, one common phase and **one angle for how much it turns**.

**4. A charge that hops.** `must_write`: the links have to change, and all changes that do it differ by ones that Gauss does not see. `one_write`: the write on its own link is the only one with one link. So a hop is this write, and rounds may be added.

**5. One rule for both** (`PersistenceMechanics.KeptMove`). `square_is_kept`: the turn of a square is this: **all four units go over to the other end, if each corner reads the same afterwards.** `hop_is_kept`: the hop of a charge with its unit is the same, with the two ends of the link. `all_even`: to go over without a question is a rule for each slot alone, which routing can do. **So what is missing is only the question, and the question is the law of Gauss itself.**

**What is forced?** That a hop writes: yes, by Gauss. That it can be refused: yes, if links have a top and each tick has a hop. That squares turn at all: **no.** A world in which none does obeys Gauss and loses nothing. Light needs them (`E8Transitions.SilentLight`), and this is then a premise.
-/

noncomputable section
open Finset Finsupp
open scoped Classical
namespace E8Action.FieldMoves

variable {V E : Type*} (src tgt : E → V)

/-- What a change of the numbers on the links does to the reading of Gauss at `v`. -/
def out (f : E →₀ ℤ) (v : V) : ℤ := f.sum fun e k => (if src e = v then k else 0) - if tgt e = v then k else 0

theorem out_add (f g : E →₀ ℤ) (v : V) : out src tgt (f + g) v = out src tgt f v + out src tgt g v := by
  refine Finsupp.sum_add_index' (fun e => by simp) fun e a b => ?_
  split_ifs <;> ring

theorem out_single (e : E) (k : ℤ) (v : V) : out src tgt (single e k) v = (if src e = v then k else 0) - if tgt e = v then k else 0 := Finsupp.sum_single_index (by simp)

/-- As an additive map. -/
def outHom (v : V) : (E →₀ ℤ) →+ ℤ := AddMonoidHom.mk' (fun f => out src tgt f v) fun f g => out_add src tgt f g v

theorem out_smul (k : ℤ) (f : E →₀ ℤ) (v : V) : out src tgt (k • f) v = k * out src tgt f v := by
  have := map_zsmul (outHom src tgt v) k f; simpa [outHom] using this

theorem out_sub (f g : E →₀ ℤ) (v : V) : out src tgt (f - g) v = out src tgt f v - out src tgt g v := map_sub (outHom src tgt v) f g

/-! ## A change that Gauss does not see goes round -/

/-- A link with a way to go along it. -/
abbrev Dart (E : Type*) := E × Bool

def tail (p : Dart E) : V := if p.2 then src p.1 else tgt p.1
def head (p : Dart E) : V := if p.2 then tgt p.1 else src p.1
def sign (p : Dart E) : ℤ := if p.2 then 1 else -1

/-- The change runs along the dart. -/
def Runs (f : E →₀ ℤ) (p : Dart E) : Prop := 0 < sign p * f p.1

theorem goes_on {f : E →₀ ℤ} (zero : ∀ v, out src tgt f v = 0) {p : Dart E} (hp : Runs f p) : ∃ q, Runs f q ∧ tail src tgt q = head src tgt p := by
  by_contra no
  push Not at no
  set v := head src tgt p with hv
  have a (e : E) (h : src e = v) : f e ≤ 0 := by
    by_contra k; exact no (e, true) (by simp only [Runs, sign, ite_true]; omega) (by simp [tail, h])
  have b (e : E) (h : tgt e = v) : 0 ≤ f e := by
    by_contra k; exact no (e, false) (by simp only [Runs, sign, Bool.false_eq_true, ite_false]; omega) (by simp [tail, h])
  have each (e : E) : (if src e = v then f e else 0) - (if tgt e = v then f e else 0) ≤ 0 := by
    have := a e; have := b e; split_ifs <;> simp_all
  have strict : (if src p.1 = v then f p.1 else 0) - (if tgt p.1 = v then f p.1 else 0) < 0 := by
    obtain ⟨e, s⟩ := p
    cases s
    · simp only [Runs, sign, Bool.false_eq_true, ite_false] at hp
      have h : src e = v := by simp [hv, head]
      have := b e
      simp only [h, ite_true]; split_ifs with t
      · have := b e t; omega
      · omega
    · simp only [Runs, sign, ite_true] at hp
      have h : tgt e = v := by simp [hv, head]
      simp only [h, ite_true]; split_ifs with t
      · have := a e t; omega
      · omega
  have mem : p.1 ∈ f.support := Finsupp.mem_support_iff.2 fun z => by simp [Runs, z] at hp
  have := sum_lt_sum (s := f.support) (f := fun e => (if src e = v then f e else 0) - if tgt e = v then f e else 0) (g := fun _ => 0) (fun e _ => each e) ⟨p.1, mem, strict⟩
  rw [sum_const_zero] at this
  exact absurd (zero v) (ne_of_lt this)

/-- **Each change that Gauss does not see has a way round in it.** All its links are different, and the change runs along each of them. -/
theorem goes_round {f : E →₀ ℤ} (ne : f ≠ 0) (zero : ∀ v, out src tgt f v = 0) :
    ∃ (n : ℕ) (p : ℕ → Dart E), 0 < n ∧ (∀ i, Runs f (p i)) ∧ (∀ i, tail src tgt (p (i + 1)) = head src tgt (p i)) ∧ p n = p 0 ∧ Set.InjOn (fun i => (p i).1) (Set.Iio n) := by
  let D := {p : Dart E // Runs f p}
  have fin : Finite D := by
    refine Finite.of_injective (β := f.support × Bool) (fun p => (⟨p.1.1, Finsupp.mem_support_iff.2 fun z => by have := p.2; simp [Runs, z] at this⟩, p.1.2)) fun p q h => ?_
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  choose nx hx using fun p : D => goes_on src tgt zero p.2
  let step : D → D := fun p => ⟨nx p, (hx p).1⟩
  obtain ⟨e, he⟩ := Finsupp.ne_iff.1 ne
  have start : D := by
    refine ⟨(e, decide (0 < f e)), ?_⟩
    simp only [Finsupp.coe_zero, Pi.zero_apply] at he
    by_cases h : 0 < f e
    · simp only [Runs, sign, h, decide_true, ite_true]; omega
    · simp only [Runs, sign, h, decide_false, Bool.false_eq_true, ite_false]; omega
  obtain ⟨i, j, ij, eq⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => step^[n] start
  wlog lt : i < j generalizing i j
  · exact this j i ij.symm eq.symm (lt_of_le_of_ne (not_lt.1 lt) ij.symm)
  let b := step^[i] start
  have per : step^[j - i] b = b := by
    change step^[j - i] (step^[i] start) = _
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel lt.le]; exact eq.symm
  have pos : 0 < Function.minimalPeriod step b := Function.IsPeriodicPt.minimalPeriod_pos (Nat.sub_pos_of_lt lt) per
  refine ⟨Function.minimalPeriod step b, fun n => (step^[n] b).1, pos, fun n => (step^[n] b).2, fun n => ?_, ?_, ?_⟩
  · dsimp only; rw [Function.iterate_succ_apply']; exact (hx _).2
  · dsimp only; rw [Function.iterate_minimalPeriod]; rfl
  · intro m hm k hk h
    have r1 := (step^[m] b).2
    have r2 := (step^[k] b).2
    have : (step^[m] b).1 = (step^[k] b).1 := by
      refine Prod.ext h ?_
      dsimp only at h
      simp only [Runs, sign, h] at r1 r2
      cases x : (step^[m] b).1.2 <;> cases y : (step^[k] b).1.2 <;> simp [x, y] at r1 r2 ⊢ <;> omega
    exact Function.iterate_injOn_Iio_minimalPeriod hm hk (Subtype.ext this)

/-- One unit along each dart of a way. -/
def ring (n : ℕ) (p : ℕ → Dart E) : E →₀ ℤ := ∑ i ∈ range n, single (p i).1 (sign (p i))

theorem ring_out {n : ℕ} {p : ℕ → Dart E} (on : ∀ i, tail src tgt (p (i + 1)) = head src tgt (p i)) (close : p n = p 0) (v : V) : out src tgt (ring n p) v = 0 := by
  have one (q : Dart E) : out src tgt (single q.1 (sign q)) v = (if tail src tgt q = v then 1 else 0) - if head src tgt q = v then 1 else 0 := by
    rw [out_single]; obtain ⟨e, s⟩ := q
    cases s <;> (simp only [sign, tail, head, Bool.false_eq_true, ite_false, ite_true]; try split_ifs) <;> simp
  have : out src tgt (ring n p) v = ∑ i ∈ range n, ((if tail src tgt (p i) = v then (1 : ℤ) else 0) - if tail src tgt (p (i + 1)) = v then 1 else 0) := by
    change outHom src tgt v (ring n p) = _
    rw [ring, map_sum]
    exact sum_congr rfl fun i _ => by rw [on]; exact one _
  rw [this, sum_range_sub', close, sub_self]

theorem ring_at {n : ℕ} {p : ℕ → Dart E} (inj : Set.InjOn (fun i => (p i).1) (Set.Iio n)) {i : ℕ} (hi : i < n) : ring n p (p i).1 = sign (p i) := by
  rw [ring, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp
  · intro j hj ne
    refine Finsupp.single_eq_of_ne fun h => ne ?_
    exact (inj (Set.mem_Iio.2 hi) (Set.mem_Iio.2 (mem_range.1 hj)) h).symm
  · intro h; exact absurd (mem_range.2 hi) h

theorem ring_support {n : ℕ} {p : ℕ → Dart E} (inj : Set.InjOn (fun i => (p i).1) (Set.Iio n)) : (ring n p).support = (range n).image fun i => (p i).1 := by
  ext e
  rw [Finsupp.mem_support_iff, mem_image]
  constructor
  · intro h
    by_contra no
    push Not at no
    exact h (by rw [ring, Finsupp.finsetSum_apply]; exact sum_eq_zero fun i hi => Finsupp.single_eq_of_ne (no i hi).symm)
  · rintro ⟨i, hi, rfl⟩
    rw [ring_at inj (mem_range.1 hi)]; unfold sign; split_ifs <;> norm_num

/-- **The least changes.** If no change that Gauss does not see has fewer of the links of `f`, then `f` is one way round, with the same number of units on each link of it. -/
theorem least_is_ring {f : E →₀ ℤ} (ne : f ≠ 0) (zero : ∀ v, out src tgt f v = 0) (least : ∀ g : E →₀ ℤ, g ≠ 0 → (∀ v, out src tgt g v = 0) → g.support ⊆ f.support → g.support = f.support) :
    ∃ (n : ℕ) (p : ℕ → Dart E) (k : ℤ), 0 < n ∧ 0 < k ∧ (∀ i, tail src tgt (p (i + 1)) = head src tgt (p i)) ∧ p n = p 0 ∧ Set.InjOn (fun i => (p i).1) (Set.Iio n) ∧ f = k • ring n p := by
  obtain ⟨n, p, n0, run, on, close, inj⟩ := goes_round src tgt ne zero
  let k := sign (p 0) * f (p 0).1
  have sq (q : Dart E) : sign q * sign q = 1 := by unfold sign; split_ifs <;> norm_num
  refine ⟨n, p, k, n0, run 0, on, close, inj, ?_⟩
  by_contra h
  have g0 : f - k • ring n p ≠ 0 := sub_ne_zero.2 h
  have sub : (f - k • ring n p).support ⊆ f.support := by
    intro e he
    rw [Finsupp.mem_support_iff] at he ⊢
    intro z
    apply he
    have : ring n p e = 0 := by
      by_contra r
      have : e ∈ (ring n p).support := Finsupp.mem_support_iff.2 r
      rw [ring_support inj, mem_image] at this
      obtain ⟨i, -, rfl⟩ := this
      have := run i; simp [Runs, z] at this
    simp [z, this]
  have eq := least _ g0 (fun v => by rw [out_sub, out_smul, zero, ring_out src tgt on close, mul_zero, sub_zero]) sub
  have m : (p 0).1 ∈ f.support := Finsupp.mem_support_iff.2 fun z => by have := run 0; simp [Runs, z] at this
  rw [← eq, Finsupp.mem_support_iff] at m
  apply m
  simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ring_at inj n0, k]
  linear_combination (-f (p 0).1) * sq (p 0)

/-! ## How short can it be? -/

section steps
variable {X ι : Type*} [AddCommGroup X] (σ : ι → X)

/-- Links of a lattice: one of each kind at each place. -/
def start : ι × X → X := fun e => e.2
def stop : ι × X → X := fun e => e.2 + σ e.1

/-- The step of a dart. -/
def step (p : Dart (ι × X)) : X := if p.2 then σ p.1.1 else -σ p.1.1

theorem head_step (p : Dart (ι × X)) : head start (stop σ) p = tail start (stop σ) p + step σ p := by
  obtain ⟨⟨i, x⟩, s⟩ := p; cases s <;> simp [head, tail, start, stop, step]

/-- No two hops come back, but there and back on one link. -/
def Wide : Prop := (∀ i, σ i ≠ 0) ∧ (∀ i j, σ i + σ j ≠ 0) ∧ ∀ i j, σ i = σ j → i = j

/-- **Three links at least**, if no two links join the same places. -/
theorem least_three (w : Wide σ) {f : ι × X →₀ ℤ} (ne : f ≠ 0) (zero : ∀ v, out start (stop σ) f v = 0) :
    3 ≤ f.support.card ∧ ∀ e : X → Bool, (∀ x i, e (x + σ i) = !e x) → 4 ≤ f.support.card := by
  obtain ⟨n, p, n0, run, on, close, inj⟩ := goes_round start (stop σ) ne zero
  have card : n ≤ f.support.card := by
    rw [← card_range n, ← card_image_of_injOn (f := fun i => (p i).1) (s := range n) fun a ha b hb h => inj (Set.mem_Iio.2 (mem_range.1 ha)) (Set.mem_Iio.2 (mem_range.1 hb)) h]
    refine card_le_card fun e he => ?_
    obtain ⟨i, -, rfl⟩ := mem_image.1 he
    exact Finsupp.mem_support_iff.2 fun z => by have := run i; simp [Runs, z] at this
  have t (i : ℕ) : tail start (stop σ) (p (i + 1)) = tail start (stop σ) (p i) + step σ (p i) := by rw [on, head_step]
  have n1 : n ≠ 1 := by
    rintro rfl
    have := t 0
    rw [zero_add, close] at this
    have := left_eq_add.1 this
    unfold step at this; split_ifs at this
    · exact w.1 _ this
    · exact w.1 _ (neg_eq_zero.1 this)
  have n2 : n ≠ 2 := by
    rintro rfl
    have a := t 0
    have b := t 1
    rw [show 1 + 1 = 2 from rfl, close, a, add_assoc] at b
    have c := left_eq_add.1 b
    have diff (h : (p 0).1 = (p 1).1) : False := absurd (inj (show 0 ∈ Set.Iio 2 by simp) (show 1 ∈ Set.Iio 2 by simp) h) (by norm_num)
    rcases x : p 0 with ⟨⟨i, x0⟩, s⟩
    rcases y : p 1 with ⟨⟨j, y0⟩, u⟩
    simp only [zero_add, x, y, step, tail, start, stop] at a c diff
    cases s <;> cases u <;> simp only [Bool.false_eq_true, ite_false, ite_true] at a c
    · exact w.2.1 i j (neg_eq_zero.1 (by rw [neg_add]; exact c))
    · have := w.2.2 i j (neg_add_eq_zero.1 c); subst this
      exact diff (by simpa using a.symm)
    · have := w.2.2 i j (add_neg_eq_zero.1 c); subst this
      exact diff (by simpa using a.symm)
    · exact w.2.1 i j c
  refine ⟨by omega, fun e he => ?_⟩
  have n3 : n ≠ 3 := by
    rintro rfl
    have fl (q : Dart (ι × X)) (x : X) : e (x + step σ q) = !e x := by
      unfold step; split_ifs
      · exact he _ _
      · have := he (x + -σ q.1.1) q.1.1; rw [neg_add_cancel_right] at this; rw [this, Bool.not_not]
    have a := congrArg e (t 0)
    have b := congrArg e (t 1)
    have c := congrArg e (t 2)
    rw [fl] at a b c
    simp only [Nat.reduceAdd, zero_add, close] at a b c
    rw [b, a] at c; revert c; cases e (tail start (stop σ) (p 0)) <;> decide
  omega
end steps

/-- The three axes. -/
def axes : Fin 3 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- The twelve links of the slice. -/
def slice : List (Fin 3 → ℤ) := [![1, 1, 0], ![1, -1, 0], ![-1, 1, 0], ![-1, -1, 0], ![1, 0, 1], ![1, 0, -1], ![-1, 0, 1], ![-1, 0, -1], ![0, 1, 1], ![0, 1, -1], ![0, -1, 1], ![0, -1, -1]]

/-- One of each two opposite links of the slice of D₄. -/
def six : Fin 6 → Fin 3 → ℤ := ![![1, 1, 0], ![1, -1, 0], ![1, 0, 1], ![1, 0, -1], ![0, 1, 1], ![0, 1, -1]]

theorem six_slice : (∀ i, six i ∈ slice ∧ -six i ∈ slice) ∧ ∀ r ∈ slice, ∃ i, r = six i ∨ r = -six i := by
  unfold slice; exact ⟨by decide, by decide⟩

theorem both_wide : Wide axes ∧ Wide six := ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩

/-- The two kinds of places of the three axes. -/
theorem axes_kinds : ∀ x i, decide (Even ((x + axes i : Fin 3 → ℤ) 0 + (x + axes i : Fin 3 → ℤ) 1 + (x + axes i : Fin 3 → ℤ) 2)) = !decide (Even (x 0 + x 1 + x 2)) := by
  intro x i
  have : (x + axes i : Fin 3 → ℤ) 0 + (x + axes i : Fin 3 → ℤ) 1 + (x + axes i : Fin 3 → ℤ) 2 = x 0 + x 1 + x 2 + 1 := by fin_cases i <;> simp [axes] <;> ring
  rw [this, ← decide_not]; exact decide_eq_decide.2 Int.even_add_one

/-- A square, and a triangle of the slice. -/
def square : Fin 3 × (Fin 3 → ℤ) →₀ ℤ := single (0, 0) 1 + single (1, ![1, 0, 0]) 1 + single (0, ![0, 1, 0]) (-1) + single (1, 0) (-1)
def triangle : Fin 6 × (Fin 3 → ℤ) →₀ ℤ := single (0, 0) 1 + single (3, 0) (-1) + single (4, ![1, 0, -1]) (-1)

theorem card_le_four {A : Type*} (a b c d : A) (i j k l : ℤ) : (single a i + single b j + single c k + single d l).support.card ≤ 4 := by
  have h (g : A →₀ ℤ) (x : A) (m : ℤ) : (g + single x m).support.card ≤ g.support.card + 1 :=
    (card_le_card Finsupp.support_add).trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_le_card Finsupp.support_single_subset).trans (by simp)) _))
  have := h (single a i + single b j + single c k) d l
  have := h (single a i + single b j) c k
  have := h (single a i) b j
  have : (single a i).support.card ≤ 1 := (card_le_card Finsupp.support_single_subset).trans (by simp)
  omega

/-- **On the three axes the least is four links, a square.** -/
theorem square_least : (∀ v, out start (stop axes) square v = 0) ∧ square.support.card = 4 ∧ ∀ f : Fin 3 × (Fin 3 → ℤ) →₀ ℤ, f ≠ 0 → (∀ v, out start (stop axes) f v = 0) → 4 ≤ f.support.card := by
  have low (f : Fin 3 × (Fin 3 → ℤ) →₀ ℤ) (a : f ≠ 0) (b : ∀ v, out start (stop axes) f v = 0) : 4 ≤ f.support.card := (least_three axes both_wide.1 a b).2 (fun x => decide (Even (x 0 + x 1 + x 2))) axes_kinds
  have z : ∀ v, out start (stop axes) square v = 0 := by
    intro v
    simp only [square, out_add, out_single, start, stop, axes]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, Matrix.add_cons, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_add_empty, add_zero]
    by_cases p : (0 : Fin 3 → ℤ) = v <;> by_cases q : (![1, 0, 0] : Fin 3 → ℤ) = v <;> by_cases r : (![0, 1, 0] : Fin 3 → ℤ) = v <;> by_cases t : (![1, 1, 0] : Fin 3 → ℤ) = v <;> simp only [p, q, r, t, ite_true, ite_false] <;> norm_num
  have n : square ≠ 0 := fun h => by
    have := DFunLike.congr_fun h (0, 0)
    simp [square] at this
  exact ⟨z, le_antisymm (card_le_four _ _ _ _ _ _ _ _) (low _ n z), low⟩

/-- **On the twelve links of the slice it is three, a triangle.** -/
theorem triangle_least : (∀ v, out start (stop six) triangle v = 0) ∧ triangle ≠ 0 ∧ triangle.support.card = 3 ∧ ∀ f : Fin 6 × (Fin 3 → ℤ) →₀ ℤ, f ≠ 0 → (∀ v, out start (stop six) f v = 0) → 3 ≤ f.support.card := by
  have low (f : Fin 6 × (Fin 3 → ℤ) →₀ ℤ) (a : f ≠ 0) (b : ∀ v, out start (stop six) f v = 0) : 3 ≤ f.support.card := (least_three six both_wide.2 a b).1
  have z : ∀ v, out start (stop six) triangle v = 0 := by
    intro v
    simp only [triangle, out_add, out_single, start, stop, six]
    simp only [Matrix.cons_val, zero_add, Matrix.add_cons, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_add_empty, add_zero]
    norm_num
    by_cases p : (0 : Fin 3 → ℤ) = v <;> by_cases q : (![1, 1, 0] : Fin 3 → ℤ) = v <;> by_cases r : (![1, 0, -1] : Fin 3 → ℤ) = v <;> simp only [p, q, r, ite_true, ite_false] <;> norm_num
  have n : triangle ≠ 0 := fun h => by
    have := DFunLike.congr_fun h (0, 0)
    simp [triangle] at this
  refine ⟨z, n, le_antisymm ?_ (low _ n z), low⟩
  have := Finsupp.support_add (g₁ := single ((0 : Fin 6), (0 : Fin 3 → ℤ)) (1 : ℤ) + single (3, 0) (-1)) (g₂ := single (4, ![1, 0, -1]) (-1))
  refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
  have := (card_le_card (Finsupp.support_add (g₁ := single ((0 : Fin 6), (0 : Fin 3 → ℤ)) (1 : ℤ)) (g₂ := single (3, 0) (-1)))).trans (card_union_le _ _)
  have s (a : Fin 6 × (Fin 3 → ℤ)) (k : ℤ) : (single a k).support.card ≤ 1 := (card_le_card Finsupp.support_single_subset).trans (by simp)
  have := s (0, 0) 1; have := s (3, 0) (-1); have := s (4, ![1, 0, -1]) (-1)
  omega

/-- A way of the three axes as a step. -/
def way (a : Fin 3 × Bool) : Fin 3 → ℤ := if a.2 then axes a.1 else -axes a.1

/-- **Four hops that come back on the wide lattice, and never go back on their own link, are a square.** -/
theorem four_is_square : ∀ a b c e : Fin 3 × Bool, way a + way b + way c + way e = 0 → way a + way b ≠ 0 → way b + way c ≠ 0 → c = (a.1, !a.2) ∧ e = (b.1, !b.2) ∧ a.1 ≠ b.1 := by
  unfold way axes; decide +kernel

/-! ## A charge that hops -/

/-- **A hop has to write.** If a charge of `k` units goes from one place to another, the change of the links is not nothing. And any two changes that do it differ by one that Gauss does not see. -/
theorem must_write {f g : E →₀ ℤ} {e : E} {k : ℤ} (hk : k ≠ 0) (loop : src e ≠ tgt e) (hf : ∀ v, out src tgt f v = out src tgt (single e k) v) :
    f ≠ 0 ∧ ((∀ v, out src tgt g v = out src tgt (single e k) v) ↔ ∀ v, out src tgt (g - f) v = 0) := by
  refine ⟨fun z => ?_, ?_⟩
  · have := hf (src e)
    rw [z, out_single] at this
    simp [out, loop.symm] at this
    exact hk this.symm
  · simp only [out_sub, hf, sub_eq_zero]

/-- **The write on its own link is the only one with a single link**, if no two links join the same places. -/
theorem one_write {f : E →₀ ℤ} {e : E} {k : ℤ} (hk : k ≠ 0) (loop : ∀ e, src e ≠ tgt e) (single_link : ∀ a b, (src a = src b ∧ tgt a = tgt b) ∨ (src a = tgt b ∧ tgt a = src b) → a = b)
    (hf : ∀ v, out src tgt f v = out src tgt (single e k) v) : 1 ≤ f.support.card ∧ (f.support.card = 1 → f = single e k) := by
  refine ⟨Finset.card_pos.2 (Finsupp.support_nonempty_iff.2 (must_write src tgt (g := f) hk (loop e) hf).1), fun h => ?_⟩
  obtain ⟨a, m, m0, rfl⟩ : ∃ a m, m ≠ 0 ∧ f = single a m := by
    obtain ⟨a, x, y⟩ := Finsupp.card_support_eq_one.1 h
    exact ⟨a, f a, x, y⟩
  have x := hf (src e)
  have y := hf (tgt e)
  simp only [out_single, loop e, (loop e).symm, ite_true, ite_false, sub_zero, zero_sub] at x y
  have : a = e := by
    apply single_link
    by_cases p : src a = src e <;> by_cases q : tgt a = src e <;> by_cases r : src a = tgt e <;> by_cases s : tgt a = tgt e <;> simp [p, q, r, s] at x y <;> first | exact Or.inl ⟨p, s⟩ | exact Or.inr ⟨r, q⟩ | omega
  subst this
  simp only [ite_true, (loop a).symm, ite_false, sub_zero] at x
  rw [x]

/-! ## What the price prefers -/

/-- **From empty links** the price number of a change is at least the number of its links, and it is this only if one unit goes on each. -/
theorem from_empty (f : E →₀ ℤ) : (f.support.card : ℤ) ≤ ∑ e ∈ f.support, f e ^ 2 ∧ (∑ e ∈ f.support, f e ^ 2 = f.support.card ↔ ∀ e ∈ f.support, |f e| = 1) := by
  have one : ∀ e ∈ f.support, (1 : ℤ) ≤ f e ^ 2 := fun e he => Int.one_le_abs (pow_ne_zero 2 (Finsupp.mem_support_iff.1 he)) |>.trans (le_of_eq (abs_of_nonneg (sq_nonneg _)))
  have c : (f.support.card : ℤ) = ∑ _e ∈ f.support, 1 := by simp
  refine ⟨by rw [c]; exact sum_le_sum one, ?_⟩
  rw [c, eq_comm, sum_eq_sum_iff_of_le one]
  refine forall₂_congr fun e _ => ?_
  rw [eq_comm, ← sq_abs, pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero]

/-- **In a field it need not be.** Four links with `−2` each: one unit round takes `12` off the price number, and two take `16`. -/
theorem in_field : (4 * ((-2 + 1) ^ 2 - (-2) ^ 2) : ℤ) = -12 ∧ (4 * ((-2 + 2) ^ 2 - (-2) ^ 2) : ℤ) = -16 := by norm_num

/-! ## One unit on each link: a square alone -/

/-- What each corner of the square reads: its unit on the link that starts there, and its unit on the link that ends there. -/
def corner (s : Fin 4 → Bool) (v : Fin 4) : ℤ := (if s v then 1 else 0) + if s (v - 1) then 0 else 1

/-- **Two states look alike to all corners only if they are the two that go round.** -/
theorem alike : ∀ s t, corner s = corner t → t = s ∨ (t = SlotMoves.square s ∧ ((∀ i, s i = true) ∨ ∀ i, s i = false)) := by
  unfold corner; decide +kernel

/-- **So a rule that loses nothing and keeps the corners is the turn of the square, or nothing.** -/
theorem square_only (g : Equiv.Perm (Fin 4 → Bool)) (keeps : ∀ s, corner (g s) = corner s) : (∀ s, g s = s) ∨ ∀ s, g s = SlotMoves.square s := by
  have two (s : Fin 4 → Bool) := alike s (g s) (keeps s).symm
  have rest (s : Fin 4 → Bool) (h : ¬((∀ i, s i = true) ∨ ∀ i, s i = false)) : g s = s ∧ SlotMoves.square s = s := ⟨(two s).resolve_right fun k => h k.2, ite_eq_right h⟩
  have a : SlotMoves.square (fun _ => true) = fun _ => false := by decide
  have b : SlotMoves.square (fun _ => false) = fun _ => true := by decide
  rcases (two fun _ => true) with h | h <;> rcases (two fun _ => false) with k | k
  · refine Or.inl fun s => ?_
    by_cases r : (∀ i, s i = true) ∨ ∀ i, s i = false
    · rcases r with r | r
      · rw [funext r]; exact h
      · rw [funext r]; exact k
    · exact (rest s r).1
  · exact absurd (g.injective (h.trans (k.1.trans b).symm)) fun z => by have := congrFun z 0; simp at this
  · exact absurd (g.injective (k.trans (h.1.trans a).symm)) fun z => by have := congrFun z 0; simp at this
  · refine Or.inr fun s => ?_
    by_cases r : (∀ i, s i = true) ∨ ∀ i, s i = false
    · rcases r with r | r
      · rw [funext r]; exact h.1
      · rw [funext r]; exact k.1
    · rw [(rest s r).1, (rest s r).2]

open Matrix in
/-- **For amplitudes:** a table that goes with the reading of each corner joins no other two states. -/
theorem amplitude_blocks (M : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ) (h : ∀ v, M * diagonal (fun s => (corner s v : ℂ)) = diagonal (fun s => (corner s v : ℂ)) * M) (s t : Fin 4 → Bool) (ne : M s t ≠ 0) :
    t = s ∨ (t = SlotMoves.square s ∧ ((∀ i, s i = true) ∨ ∀ i, s i = false)) := by
  refine alike s t (funext fun v => ?_)
  have := congrFun (congrFun (h v) s) t
  rw [mul_diagonal, diagonal_mul, mul_comm] at this
  exact_mod_cast (mul_right_cancel₀ ne this).symm

open Matrix in
/-- **Two phases.** On the two states that go round, a unitary that treats both ways round alike is `a` on the diagonal and `b` beside it, and it is unitary exactly if `a + b` and `a − b` have the size one. -/
theorem two_phases (M : Matrix (Fin 2) (Fin 2) ℂ) (alike : M * !![0, 1; 1, 0] = !![0, 1; 1, 0] * M) : M = !![M 0 0, M 0 1; M 0 1, M 0 0] ∧ (M * Mᴴ = 1 ↔ ‖M 0 0 + M 0 1‖ = 1 ∧ ‖M 0 0 - M 0 1‖ = 1) := by
  have e1 : M 1 1 = M 0 0 := by have := congrFun (congrFun alike 0) 1; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this.symm
  have e2 : M 1 0 = M 0 1 := by have := congrFun (congrFun alike 0) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this.symm
  have form : M = !![M 0 0, M 0 1; M 0 1, M 0 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp [e1, e2]
  refine ⟨form, ?_⟩
  have n (z : ℂ) : ‖z‖ = 1 ↔ z * star z = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    constructor
    · intro h; rw [h]; norm_num
    · intro h
      have : ‖z‖ ^ 2 = 1 := by exact_mod_cast h
      nlinarith [norm_nonneg z]
  rw [n, n]
  generalize M 0 0 = a at *
  generalize M 0 1 = b at *
  rw [form]
  constructor
  · intro h
    have p := congrFun (congrFun h 0) 0
    have q := congrFun (congrFun h 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at p q
    constructor <;> simp only [star_add, star_sub, RCLike.star_def] <;> [linear_combination p + q; linear_combination p - q]
  · rintro ⟨h, k⟩
    simp only [star_add, star_sub, RCLike.star_def] at h k
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> [linear_combination (h + k) / 2; linear_combination (h - k) / 2; linear_combination (h - k) / 2; linear_combination (h + k) / 2]

/-! ## The condition is what is kept -/

open PersistenceMechanics.KeptMove

/-- All slots change at once: each party goes to its other end. -/
def all {n : ℕ} (s : Fin n → Bool) : Fin n → Bool := fun i => !s i

/-- **The turn of a square is: all four go over, if each corner reads the same afterwards.** -/
theorem square_is_kept : ∀ s, SlotMoves.square s = kept all corner s := by unfold corner; decide +kernel

/-- What the two ends of a link read: their unit, less the charge that is there. -/
def ends (s : Fin 3 → Bool) : ℤ × ℤ := ((if s 2 then 1 else 0) - (if s 0 then 1 else 0), (if s 2 then 0 else 1) - if s 1 then 1 else 0)

/-- **The hop of a charge with its unit is the same rule:** all go over, if both ends read the same afterwards. -/
theorem hop_is_kept : ∀ s, SlotMoves.carried s = kept all ends s := by decide +kernel

/-- To go over with no question is a rule for each slot alone. **So all that is not routing is the question.** -/
theorem all_even (n : ℕ) : SlotMoves.Even (all (n := n)) := fun a b c => by
  funext i; simp only [all]; cases a i <;> cases b i <;> cases c i <;> rfl

end E8Action.FieldMoves
