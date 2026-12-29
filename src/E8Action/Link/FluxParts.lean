import E8Action.Link.ShortestWave
import E8Action.Link.PortCoin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The three parts of the numbers on the links

The numbers on the links of a closed world are taken apart, first as real numbers. Nothing here is new: a flow, a slope and a square are those of `TickLight` and `WholeRate`.

| Part | What fixes it | What changes it | How many |
| --- | --- | --- | --- |
| Slope | Gauss: the charges (`parts`: it has the same `away`) | Hops | places less one |
| Rounds, `rings` | Nothing | Squares and hops | the rest |
| **Even**, one number for each axis | The totals `total m j`, divided by the number of places | **Hops only** (`E8Action.PortWorld.net_loop`) | **three** |

* `parts`: each flow is the sum of the three, and the squares add up. `rings_iff`: the squares reach all flows that go out of no place and have no totals, and nothing more. So **the three totals say all that Gauss and the squares leave open** (`three_left`).
* `even_iff`: the even part is what goes out of no place and round no square.
* This holds for each closed world that the three steps reach. The root lattice allows only worlds in which each closed way has an even number of hops. The smallest has two places (`two_places`). Its even part has three numbers too.

**Who owns them?** No place and no square. Each link holds its share, and one hop anywhere changes the total by one. The numbers do not see the local frames: a frame turns the phases of the amplitude and no number.

**Can they be read?** Yes, by a charge: its hop has the phase of its link, and this phase gains `q` times the number in each tick (`WholeRate.gains`). At one place it can not be told from the field of far charges. Light does not see it: `light_blind`.

**Whole numbers.** The links hold whole numbers, and the three parts of a whole flow are fractions. So the split is a way to read and not a codebook. With whole numbers a flow goes round each cut a whole number of times.

**The price** is `q/2` for each tick, times the sum of the squares.

| What is given | Least price number | Lean |
| --- | --- | --- |
| A total `N` on one axis, real numbers, `V` places | `N²/V` | `least_price`, `least_reached` |
| The same, whole numbers | At least `N` | `whole_price` |
| One charge once round `L` links | `L`. Its even part alone is `L²/V` | |
| `n` units on each link of an axis | `n² V`: it grows with the world | `least_reached` |

* A total that is given costs less in a larger world. A density that is given costs more. A population of one charge for each place that all go the same way gives a density of one unit in each tick.
* `price_shift`: the price of the even part does not depend on the pattern of the rest, if the totals are given. So without hops it is a phase that all states share.

**Is it a push?** `not_a_slope`: it is not the slope of any number at the places. So no potential and no load has it.

**Can it be alike in all directions?** `no_direction`: a flux that is even and the same after each slice reflection is zero. `alike_in_square`: a mixture of six fluxes has the mean zero and a mean square that is the same for each axis. So **an even flux has a direction, and only its mean square can have none.** The mean square is a number of a state and not a flux.
-/

noncomputable section
open Finset
namespace E8Action.FluxParts

variable {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] (d : Fin 3 → X)

/-! ## The three parts, for real numbers on the links -/

/-- A real number on each link. -/
abbrev Flow (X : Type*) [Fintype X] := EuclideanSpace ℝ (Fin 3 × X)

/-- What goes out of a place. -/
def away (m : Flow X) (x : X) : ℝ := ∑ j, (m (j, x) - m (j, x - d j))

/-- What goes round a square. -/
def round (m : Flow X) (i j : Fin 3) (x : X) : ℝ := m (i, x) + m (j, x + d i) - m (i, x + d j) - m (j, x)

/-- All numbers of one axis. -/
def total (m : Flow X) (j : Fin 3) : ℝ := ∑ x, m (j, x)

/-- One unit on one link. -/
def one (j : Fin 3) (x : X) : Flow X := EuclideanSpace.single (j, x) 1

/-- One unit round a square. -/
def ring (i j : Fin 3) (x : X) : Flow X := one i x + one j (x + d i) - one i (x + d j) - one j x

/-- The same number on all links of an axis. -/
def even (c : Fin 3 → ℝ) : Flow X := WithLp.toLp 2 fun l => c l.1

/-- The slope of a number at each place. -/
def slope (φ : X → ℝ) : Flow X := WithLp.toLp 2 fun l => φ (l.2 + d l.1) - φ l.2

/-- What the squares can reach. -/
def rings : Submodule ℝ (Flow X) := Submodule.span ℝ (Set.range fun t : Fin 3 × Fin 3 × X => ring d t.1 t.2.1 t.2.2)

omit [AddCommGroup X] in
theorem inner_one (m : Flow X) (j : Fin 3) (x : X) : inner ℝ (one j x) m = m (j, x) := by
  rw [one, EuclideanSpace.inner_single_left]; simp

theorem inner_ring (m : Flow X) (i j : Fin 3) (x : X) : inner ℝ (ring d i j x) m = round d m i j x := by
  simp only [ring, inner_sub_left, inner_add_left, inner_one, round]

omit [DecidableEq X] in
theorem inner_slope (φ : X → ℝ) (m : Flow X) : inner ℝ (slope d φ) m = -∑ x, φ x * away d m x := by
  have s (j : Fin 3) : ∑ x, m (j, x) * φ (x + d j) = ∑ x, m (j, x - d j) * φ x := by
    rw [← Equiv.sum_comp (Equiv.addRight (d j)) fun x => m (j, x - d j) * φ x]; simp
  simp only [PiLp.inner_apply, slope, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type, away, mul_sum, mul_sub, sum_sub_distrib, s]
  rw [sum_comm (γ := X), sum_comm (γ := X)]
  simp only [mul_comm (φ _)]
  ring

omit [AddCommGroup X] [DecidableEq X] in
theorem inner_even (c : Fin 3 → ℝ) (m : Flow X) : inner ℝ (even c) m = ∑ j, c j * total m j := by
  simp only [PiLp.inner_apply, even, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type, total, mul_sum, mul_comm]

omit [DecidableEq X] in
theorem even_away (c : Fin 3 → ℝ) (x : X) : away d (even c) x = 0 := by simp [away, even]

omit [DecidableEq X] in
theorem even_round (c : Fin 3 → ℝ) (i j : Fin 3) (x : X) : round d (even c) i j x = 0 := by simp [round, even]

omit [DecidableEq X] in
theorem slope_round (φ : X → ℝ) (i j : Fin 3) (x : X) : round d (slope d φ) i j x = 0 := by
  simp only [round, slope, add_right_comm x (d i) (d j)]; ring

omit [DecidableEq X] in
theorem slope_total (φ : X → ℝ) (j : Fin 3) : total (slope d φ) j = 0 := by
  simp only [total, slope, sum_sub_distrib]
  rw [sub_eq_zero]; exact Equiv.sum_comp (Equiv.addRight (d j)) φ

omit [DecidableEq X] in
/-- **What nobody sees who looks at one place or one square.** No number goes out of any place and none round any square exactly if each axis has the same number on all its links. The three steps have to reach all places. -/
theorem even_iff (gen : AddSubgroup.closure (Set.range d) = ⊤) (m : Flow X) : ((∀ x, away d m x = 0) ∧ ∀ i j x, round d m i j x = 0) ↔ ∃ c, m = even c := by
  constructor
  · rintro ⟨ha, hr⟩
    have still (j i : Fin 3) (x : X) : m (j, x + d i) = m (j, x) := by
      have lap (x : X) : ∑ i, (m (j, x + d i) - m (j, x) - (m (j, x) - m (j, x - d i))) = 0 := by
        have e (i : Fin 3) : m (j, x + d i) - m (j, x) - (m (j, x) - m (j, x - d i)) = (m (i, x + d j) - m (i, x + d j - d i)) - (m (i, x) - m (i, x - d i)) := by
          have h1 := hr i j x
          have h2 := hr i j (x - d i)
          simp only [round, sub_add_cancel] at h1 h2
          rw [show x + d j - d i = x - d i + d j by abel]
          linarith
        rw [sum_congr rfl fun i _ => e i, sum_sub_distrib]
        have a := ha (x + d j)
        have b := ha x
        simp only [away] at a b
        rw [a, b, sub_zero]
      have sq : ∑ x, ∑ i, (m (j, x + d i) - m (j, x)) ^ 2 = 0 := by
        have shift (i : Fin 3) (f : X → ℝ) : ∑ x, f (x - d i) = ∑ x, f x := by
          rw [← Equiv.sum_comp (Equiv.subRight (d i)) f]; rfl
        have k (i : Fin 3) : ∑ x, (m (j, x + d i) - m (j, x)) ^ 2 = -∑ x, m (j, x) * (m (j, x + d i) - m (j, x) - (m (j, x) - m (j, x - d i))) := by
          have h := shift i fun x => m (j, x + d i) * (m (j, x + d i) - m (j, x))
          simp only [sub_add_cancel] at h
          rw [← sum_neg_distrib, ← sub_eq_zero, ← sum_sub_distrib]
          have : ∑ x, ((m (j, x + d i) - m (j, x)) ^ 2 - -(m (j, x) * (m (j, x + d i) - m (j, x) - (m (j, x) - m (j, x - d i))))) = ∑ x, m (j, x + d i) * (m (j, x + d i) - m (j, x)) - ∑ x, m (j, x) * (m (j, x) - m (j, x - d i)) := by
            rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
          rw [this, h, sub_self]
        rw [sum_comm, sum_congr rfl fun i _ => k i, sum_neg_distrib, sum_comm]
        simp only [← mul_sum, lap, mul_zero, sum_const_zero, neg_zero]
      have z := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 ((sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun i _ => sq_nonneg _).1 sq x (mem_univ x)) i (mem_univ i)
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 z)
    have all (j : Fin 3) (y : X) : ∀ x, m (j, x + y) = m (j, x) := by
      have hy : y ∈ AddSubgroup.closure (Set.range d) := by rw [gen]; trivial
      induction hy using AddSubgroup.closure_induction with
      | mem y hy => obtain ⟨i, rfl⟩ := hy; exact still j i
      | zero => simp
      | add y z _ _ hy hz => intro x; rw [← add_assoc, hz, hy]
      | neg y _ hy => intro x; rw [← hy (x + -y), neg_add_cancel_right]
    refine ⟨fun j => m (j, 0), ?_⟩
    ext ⟨j, x⟩
    simpa [even] using all j x 0
  · rintro ⟨c, rfl⟩
    exact ⟨even_away d c, even_round d c⟩

/-- **What the squares can reach**: all that goes out of no place and has no total on any axis, and nothing more. -/
theorem rings_iff (gen : AddSubgroup.closure (Set.range d) = ⊤) (m : Flow X) : m ∈ rings d ↔ (∀ x, away d m x = 0) ∧ ∀ j, total m j = 0 := by
  have low : ∀ m ∈ rings d, (∀ x, away d m x = 0) ∧ ∀ j, total m j = 0 := by
    intro m hm
    have a (φ : X → ℝ) : inner ℝ (slope d φ) m = 0 := by
      refine Submodule.span_induction (p := fun m _ => inner ℝ (slope d φ) m = 0) ?_ (by simp) (fun x y _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero]) (fun r x _ hx => by rw [inner_smul_right, hx, mul_zero]) hm
      rintro _ ⟨t, rfl⟩
      rw [real_inner_comm, inner_ring, slope_round]
    have b (c : Fin 3 → ℝ) : inner ℝ (even c) m = 0 := by
      refine Submodule.span_induction (p := fun m _ => inner ℝ (even c) m = 0) ?_ (by simp) (fun x y _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero]) (fun r x _ hx => by rw [inner_smul_right, hx, mul_zero]) hm
      rintro _ ⟨t, rfl⟩
      rw [real_inner_comm, inner_ring, even_round]
    constructor
    · intro x
      have := a (Pi.single x 1)
      rw [inner_slope] at this
      simpa [Pi.single_apply] using this
    · intro j
      have := b (Pi.single j 1)
      rw [inner_even] at this
      simpa [Pi.single_apply] using this
  refine ⟨low m, fun ⟨ha, ht⟩ => ?_⟩
  obtain ⟨y, hy, z, hz, e⟩ := (rings d).exists_add_mem_mem_orthogonal m
  obtain ⟨ya, yt⟩ := low y hy
  have za : ∀ x, away d z x = 0 := fun x => by
    have h1 := ha x
    have h2 := ya x
    rw [e] at h1
    simp only [away, PiLp.add_apply] at h1 h2 ⊢
    rw [← h1, ← sub_eq_zero, ← sub_eq_zero.2 h2, sub_zero, ← sub_eq_zero]
    simp only [Fin.sum_univ_three] at h2 ⊢; linarith
  have zr : ∀ i j x, round d z i j x = 0 := fun i j x => by
    rw [← inner_ring]
    exact (Submodule.mem_orthogonal _ _).1 hz _ (Submodule.subset_span ⟨(i, j, x), rfl⟩)
  obtain ⟨c, hc⟩ := (even_iff d gen z).1 ⟨za, zr⟩
  have zt : ∀ j, total z j = 0 := fun j => by
    have h1 := ht j
    have h2 := yt j
    rw [e] at h1
    simp only [total, PiLp.add_apply, sum_add_distrib] at h1 h2 ⊢
    linarith
  have c0 : c = 0 := by
    funext j
    have := zt j
    rw [hc] at this
    simpa [total, even] using this
  rw [e, hc, c0]
  have : (even 0 : Flow X) = 0 := by ext l; simp [even]
  rw [this, add_zero]; exact hy

/-- **The three parts.** Each flow is a slope, a part that goes round squares, and one number for each axis. The last one is the total of the axis shared by its links. The squares of the three add up. -/
theorem parts (gen : AddSubgroup.closure (Set.range d) = ⊤) (m : Flow X) : ∃ φ : X → ℝ, ∃ s ∈ rings d, m = slope d φ + s + even (fun j => total m j / Fintype.card X) ∧ (∀ x, away d (slope d φ) x = away d m x) ∧
    ‖m‖ ^ 2 = ‖slope d φ‖ ^ 2 + ‖s‖ ^ 2 + ∑ j, total m j ^ 2 / Fintype.card X := by
  have card : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let K : Submodule ℝ (Flow X) :=
    { carrier := Set.range (slope d)
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by ext l; simp [slope]; ring⟩
      zero_mem' := ⟨0, by ext l; simp [slope]⟩
      smul_mem' := by rintro r _ ⟨a, rfl⟩; exact ⟨r • a, by ext l; simp [slope]; ring⟩ }
  obtain ⟨y, ⟨φ, rfl⟩, z, hz, e⟩ := K.exists_add_mem_mem_orthogonal m
  have za : ∀ x, away d z x = 0 := fun x => by
    have := (Submodule.mem_orthogonal _ _).1 hz _ ⟨Pi.single x 1, rfl⟩
    rw [inner_slope] at this
    simpa [Pi.single_apply] using this
  have tz (j : Fin 3) : total z j = total m j := by
    have := slope_total d φ j
    rw [e]; simp only [total, PiLp.add_apply, sum_add_distrib] at this ⊢; rw [this, zero_add]
  set c : Fin 3 → ℝ := fun j => total m j / Fintype.card X with hc
  have te (j : Fin 3) : total (even c : Flow X) j = total m j := by simp [total, even, hc]; field_simp
  have hs : z - even c ∈ rings d := (rings_iff d gen _).2 ⟨fun x => by
      have h1 := za x
      have h2 := even_away d c x
      simp only [away, PiLp.sub_apply, Fin.sum_univ_three] at h1 h2 ⊢; linarith, fun j => by
      have h1 := tz j
      have h2 := te j
      simp only [total, PiLp.sub_apply, sum_sub_distrib] at h1 h2 ⊢; linarith⟩
  have m1 : m = slope d φ + (z - even c) + even c := by rw [e]; abel
  refine ⟨φ, z - even c, hs, m1, fun x => ?_, ?_⟩
  · have h := za x
    rw [e]; simp only [away, PiLp.add_apply, Fin.sum_univ_three] at h ⊢; linarith
  · obtain ⟨sa, st⟩ := (rings_iff d gen _).1 hs
    have o1 : inner ℝ (slope d φ) (z - even c) = 0 := by rw [inner_slope]; simp [sa]
    have o2 : inner ℝ (even c) (z - even c) = 0 := by rw [inner_even]; simp [st]
    have o3 : inner ℝ (even c) (slope d φ) = 0 := by rw [inner_even]; simp [slope_total]
    have ee : ‖(even c : Flow X)‖ ^ 2 = ∑ j, total m j ^ 2 / Fintype.card X := by
      rw [← real_inner_self_eq_norm_sq, inner_even]
      refine sum_congr rfl fun j _ => ?_
      rw [te, hc]; ring
    rw [← ee]
    conv_lhs => rw [m1]
    rw [norm_add_sq_real, norm_add_sq_real, o1, inner_add_left, real_inner_comm, o3, real_inner_comm, o2]
    ring

omit [DecidableEq X] in
/-- **Three numbers are left**, on each closed world that the three steps reach. -/
theorem three_left (gen : AddSubgroup.closure (Set.range d) = ⊤) : ∃ E : (Fin 3 → ℝ) ≃ {m : Flow X // (∀ x, away d m x = 0) ∧ ∀ i j x, round d m i j x = 0}, ∀ c j, total (E c).1 j = Fintype.card X * c j := by
  have card : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨Equiv.ofBijective (fun c => ⟨even c, even_away d c, even_round d c⟩) ⟨fun a b h => ?_, fun m => ?_⟩, fun c j => by simp [total, even, Equiv.ofBijective]⟩
  · funext j
    exact congrArg (fun m : Flow X => m (j, 0)) (congrArg Subtype.val h)
  · obtain ⟨c, h⟩ := (even_iff d gen m.1).1 m.2
    exact ⟨c, Subtype.ext h.symm⟩

omit [DecidableEq X] in
/-- **It is not a slope.** No number at the places has the same slope on all links of an axis, unless it is zero. -/
theorem not_a_slope (φ : X → ℝ) (c : Fin 3 → ℝ) (h : slope d φ = even c) : c = 0 := by
  funext j
  have := slope_total d φ j
  rw [h] at this
  simpa [total, even] using this

/-- **The smallest closed world that the root lattice allows**: two places, since tick plus place is even. The three steps reach both. -/
theorem two_places : AddSubgroup.closure (Set.range fun _ : Fin 3 => (1 : ZMod 2)) = ⊤ := by
  rw [Set.range_const, ← AddSubgroup.zmultiples_eq_closure, AddSubgroup.eq_top_iff']
  intro x; fin_cases x
  · exact zero_mem _
  · exact AddSubgroup.mem_zmultiples _

/-! ## The price -/

omit [AddCommGroup X] [DecidableEq X] in
/-- **The least price of a total.** Reached only if all links of the axis have the same number. -/
theorem least_price (f : X → ℝ) : (∑ x, f x) ^ 2 ≤ Fintype.card X * ∑ x, f x ^ 2 := by
  simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := f)

omit [AddCommGroup X] [DecidableEq X] in
theorem least_reached (n : ℝ) : (∑ _x : X, n) ^ 2 = Fintype.card X * ∑ _x : X, n ^ 2 := by simp; ring

omit [AddCommGroup X] [DecidableEq X] in
/-- **In whole numbers a total costs at least its size.** So a flux of one unit once round a ring of `L` links costs `L` and not `1/L`. -/
theorem whole_price (f : X → ℤ) : |∑ x, f x| ≤ ∑ x, f x ^ 2 :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => by rw [← sq_abs]; exact Int.le_self_sq _)

omit [AddCommGroup X] [DecidableEq X] in
/-- **The even part is alone.** One number `c` more on each link adds to the price what the total and `c` say, and nothing that depends on the pattern. -/
theorem price_shift (f : X → ℤ) (c : ℤ) : ∑ x, (f x + c) ^ 2 = ∑ x, f x ^ 2 + 2 * c * ∑ x, f x + Fintype.card X * c ^ 2 := by
  have : ∀ x, (f x + c) ^ 2 = f x ^ 2 + 2 * c * f x + c ^ 2 := fun x => by ring
  simp only [this, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]

omit [Fintype X] [DecidableEq X] in
/-- **Light does not see it.** One angle more on each link of an axis changes no square, also with the cosine. So waves go as before. -/
theorem light_blind (A : Fin 3 → X → ℝ) (c : Fin 3 → ℝ) (j : Fin 3) (x : X) : ShortestWave.bend d (fun i y => A i y + c i) j x = ShortestWave.bend d A j x := by
  simp only [ShortestWave.bend]
  refine sum_congr rfl fun i _ => ?_
  congr 2 <;> ring

/-! ## All directions alike -/

/-- The number along a way. -/
def along (c : Fin 3 → ℝ) (a : JointStep.Way) : ℝ := if a.2 then c a.1 else -c a.1

/-- **An even flux that is not zero has a direction.** If the six reflections change nothing, it is zero. -/
theorem no_direction (c : Fin 3 → ℝ) (h : ∀ r a, along c (PortCoin.mir r a) = along c a) : c = 0 := by
  have w : ∀ j : Fin 3, ∃ r s, PortCoin.mir r (PortCoin.mir s (j, true)) = (j, false) := by decide +kernel
  funext j
  obtain ⟨r, s, e⟩ := w j
  have k := h r (PortCoin.mir s (j, true))
  rw [e, h] at k
  simp [along] at k
  simp only [Pi.zero_apply]; linarith

/-- The even flux of `n` units along a way. -/
def toward (n : ℝ) (a : JointStep.Way) (j : Fin 3) : ℝ := if j = a.1 then (if a.2 then n else -n) else 0

/-- **Six of them with equal shares have no direction and a mean square.** The mean is zero, and the mean of the products is the same for each axis and zero for two axes. -/
theorem alike_in_square (n : ℝ) : (∀ j, ∑ a, toward n a j = 0) ∧ ∀ i j, ∑ a, toward n a i * toward n a j = if i = j then 2 * n ^ 2 else 0 := by
  constructor
  · intro j; rw [Fintype.sum_prod_type]; simp [toward]
  · intro i j
    rw [Fintype.sum_prod_type]
    by_cases h : i = j
    · subst h; simp [toward]; ring
    · simp only [Fintype.sum_bool, toward, h, ite_false]
      refine sum_eq_zero fun k _ => ?_
      by_cases a : i = k <;> by_cases b : j = k <;> simp [a, b]
      exact absurd (a.trans b.symm) h

end E8Action.FluxParts
