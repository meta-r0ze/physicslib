import E8Transitions.QuietNode
import PMCosmology.Sky.Region

/-!
# All the ways in which something on E8 can grow

E8 is fixed (`Stretch`). So a world is a content for each address: `s : V → A`, with finitely many contents and one of them blank. What can grow without end?

**Only the spread of the world, if the contents are finitely many.** `Within s R`: all that is not blank is within `R` of some centre, in each of the eight coordinates.
* `back_or_spread`: a history of any rule has one of two forms. Some earlier state comes back, perhaps at another place, or **the world spreads past every bound for good.** There is no third form.
* `only_spread`: a number that is read from the world and does not depend on where it is stays bounded as long as the spread does. **So, with finitely many contents, nothing grows without end unless the spread does.** This holds for each number: sizes, counts, costs, a common scale.

**How fast?** Something that is not blank comes from a neighbour.
* `reach`: then the spread is at most `R + k n` after `n` ticks.
* `totals`: a sum over addresses, with at most `M` from each, is at most `M (2R + 1)⁸`. So each total grows as a power of the time at most.
* `few_readings`: a number that is read at one address from a finite window has finitely many values, for all worlds and all times. `reading_top`: so between two readings of a positive number there is a largest ratio. **What belongs to a place has a top. Only distances and totals have none.**

**How many directions?** `hidden_iff`: equal numbers of ticks from one address can part in space, which has three directions, or stay at one place and part in E8. The second kind is a lattice with **three directions** too, `hidden`. `hidden_reached`: words of one or two ticks reach each of them. So the spread has two parts:

| Spread | Directions | Seen as |
| --- | --- | --- |
| In space | 3 | Distance |
| Hidden | 3 | More addresses at one place |

By a numerical count one start fills `2, 6, 12, 25, 36, 56, 80, 117` addresses at one place after `1` to `8` ticks. So "one place" can hold more and more, and a reading that takes in all addresses at a place is a total and not a reading at one address.

**Who spreads there?** Not what hops with the `24` roots of spacetime, forward, back or across. `spacetime_place`: for a word of them the place and the tick count fix the address. `matter_stays`: so two such words with one tick count that end at one place end at one address. The six ticks are among them. Light (`E8Transitions.SilentLight`), matter (`E8Transitions.RootHop`) and the ordered walk of the particles (`ParticleSubstrate.AlignedRootWalk`) hop with these roots only. **The hidden spread needs one of the other `16` ticks**, and in the repo only single nodes take one (`Seed`, `Opening`, `QuietNode`).

**Can a record take one of the other ticks?** The key of a record is its generation, and it has to be kept.
* `label_ticks`: of the `22` ticks only the six hops and the stay `RestTicks.stillTick` keep the key. **The other `15` change it at each tick.** So a record that keeps its label at each tick cannot use them.
* `one_hidden`: with hops and stays one hidden direction is left. Two such words of one length that end at one place differ by a multiple of `rest − 2 · stay`, and the multiple counts the stays.
* But no known step mixes hops and stays: not in one sector (`E8Action.StayStep.one_sector_no_stay`), and not in two, if the address is kept (`StayStep.addressed_iff`, `ParticleSubstrate.ForwardTicks.only_hops_return`). A record of stays alone never moves (`QuietNode.no_sky`).

**So no record that keeps its label at each tick spreads in the hidden directions**, for the steps that are known. `same_key`: nor does one whose label changes by the same amount at each tick, if it does not stay. Then the place fixes the address again. Left is a record that mixes ticks of different keys. It has no generation at any time, so it is not in the catalogue of `ParticleSubstrate.RecordLabels`.

**What PM adds.** An update that merges no states comes back to the start or never repeats (`PersistenceMechanics.Growth.repeat_or_grow`). It does not say which (`ClosedStart.small_world`). So growth is allowed and not forced.

**Premises:** finitely many contents at an address, and one blank. `needs_finite`: the first can not be dropped. `three_forms` is the list without it: a history comes back, or it spreads past each bound for good, or **the cost at some address passes each bound.** `with_top`: with a top on that cost the third form is out. A model that has the third form is a charge on links with no top (git: `E8Action.PortWorld` at `d30e8b61`). The phases of waves are real numbers and not such contents. For them this holds after they are written in whole units: large numbers on a link are rare at all times (`E8Action.LinkPillars.few_at_all_times`). The state is then an amplitude on worlds. `amplitude_spread`: each mean over such worlds is bounded as long as their spread is. `only_spread` is for a world with an edge. `few_readings` needs no edge.
-/

noncomputable section
open Finset
namespace PMCosmology.WaysToGrow
open E8Transitions
open E8Substrate.Lattices E8Action.ClockRing Space TickSpeeds TickCount

variable {A : Type*} (o : A)

/-- All that is not blank is within `R` of a centre. -/
def Within (s : V → A) (R : ℕ) : Prop := ∃ c : V, ∀ x, s x ≠ o → ∀ i, |x i - c i| ≤ R

/-- The addresses within `R` of zero. -/
def box (R : ℕ) : Finset V := Fintype.piFinset fun _ => Icc (-(R : ℤ)) R

theorem mem_box {R : ℕ} {x : V} : x ∈ box R ↔ ∀ i, |x i| ≤ R := by simp [box, abs_le]

theorem card_box (R : ℕ) : (box R).card = (2 * R + 1) ^ 8 := by
  have : ((R : ℤ) + 1 + (R : ℤ)).toNat = 2 * R + 1 := by omega
  simp [box, this]

/-- The world moved by `v`. -/
def moved (v : V) (s : V → A) : V → A := fun x => s (x + v)

variable {o}

/-- There are finitely many worlds in a box. -/
theorem shapes_finite [Finite A] (R : ℕ) : {s : V → A | ∀ x, s x ≠ o → x ∈ box R}.Finite := by
  classical
  refine Set.Finite.of_injOn (f := fun s (x : box R) => s x) (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  intro s hs t ht e
  funext x
  by_cases h : x ∈ box R
  · exact congrFun e ⟨x, h⟩
  · rw [not_not.1 fun k => h (hs x k), not_not.1 fun k => h (ht x k)]

theorem centred {s : V → A} {R : ℕ} (h : Within o s R) : ∃ v, ∀ x, moved v s x ≠ o → x ∈ box R := by
  obtain ⟨c, h⟩ := h
  exact ⟨c, fun x hx => mem_box.2 fun i => by simpa using h _ hx i⟩

/-- **It comes back, or it spreads past every bound for good.** -/
theorem back_or_spread [Finite A] (s : ℕ → V → A) : (∃ i j, i < j ∧ ∃ v, s j = moved v (s i)) ∨ ∀ R, ∃ N, ∀ n, N ≤ n → ¬ Within o (s n) R := by
  by_contra c
  push Not at c
  obtain ⟨no, R, often⟩ := c
  have inf : {n | Within o (s n) R}.Infinite := Set.infinite_iff_exists_gt.2 fun N => by
    obtain ⟨n, h, w⟩ := often (N + 1); exact ⟨n, w, h⟩
  choose! v hv using fun n (h : n ∈ {n | Within o (s n) R}) => centred h
  obtain ⟨i, hi, j, hj, ne, e⟩ := inf.exists_ne_map_eq_of_mapsTo (f := fun n => moved (v n) (s n)) (t := {s : V → A | ∀ x, s x ≠ o → x ∈ box R}) (fun n h => hv n h) (shapes_finite R)
  have go (i j : ℕ) (e : moved (v i) (s i) = moved (v j) (s j)) : s j = moved (v i - v j) (s i) := by
    funext x
    have := congrFun e (x - v j)
    simp only [moved, sub_add_cancel] at this
    rw [← this, moved]; congr 1; abel
  rcases lt_or_gt_of_ne ne with l | l
  · exact no i j l _ (go i j e)
  · exact no j i l _ (go j i e.symm)

/-- **Nothing grows without end unless the spread does.** -/
theorem only_spread [Finite A] (F : (V → A) → ℝ) (blind : ∀ v s, F (moved v s) = F s) (R : ℕ) : ∃ C, ∀ s, Within o s R → |F s| ≤ C := by
  obtain ⟨C, hC⟩ := ((shapes_finite (o := o) (A := A) R).image fun s => |F s|).bddAbove
  refine ⟨C, fun s h => ?_⟩
  obtain ⟨v, hv⟩ := centred h
  rw [← blind v s]
  exact hC ⟨_, hv, rfl⟩

/-- **The spread is at most linear.** What is not blank comes from an address at most `k` away in each coordinate. -/
theorem reach {s : ℕ → V → A} {k R : ℕ} (near : ∀ n x, s (n + 1) x ≠ o → ∃ y, s n y ≠ o ∧ ∀ i, |x i - y i| ≤ k) (start : Within o (s 0) R) (n : ℕ) : Within o (s n) (R + k * n) := by
  obtain ⟨c, h⟩ := start
  refine ⟨c, ?_⟩
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro x hx i
    obtain ⟨y, hy, d⟩ := near n x hx
    have a := ih y hy i
    have b := d i
    have : x i - c i = (x i - y i) + (y i - c i) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    push_cast at a ⊢
    linarith

/-- **The same for amplitudes.** `p` is the chance of each world, and all of them have the spread `R`. Then the mean of a number is bounded. -/
theorem amplitude_spread [Finite A] (F : (V → A) → ℝ) (blind : ∀ v s, F (moved v s) = F s) (R : ℕ) : ∃ C, ∀ (T : Finset (V → A)) (p : (V → A) → ℝ), (∀ s ∈ T, 0 ≤ p s ∧ Within o s R) → ∑ s ∈ T, p s = 1 → |∑ s ∈ T, p s * F s| ≤ C := by
  obtain ⟨C, hC⟩ := only_spread (o := o) F blind R
  refine ⟨C, fun T p h one => ?_⟩
  calc |∑ s ∈ T, p s * F s| ≤ ∑ s ∈ T, |p s * F s| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ T, p s * C := sum_le_sum fun s hs => by
        rw [abs_mul, abs_of_nonneg (h s hs).1]; exact mul_le_mul_of_nonneg_left (hC s (h s hs).2) (h s hs).1
    _ = C := by rw [← sum_mul, one, one_mul]

/-- A tick moves at most `4` in each coordinate. -/
theorem tick_near : ∀ r ∈ ticks, ∀ i, |r i| ≤ 4 := by decide +kernel

/-- **A total is at most a power of the spread.** -/
theorem totals {s : V → A} {R M : ℕ} (h : Within o s R) (f : A → ℕ) (blank : f o = 0) (top : ∀ a, f a ≤ M) (T : Finset V) : ∑ x ∈ T, f (s x) ≤ M * (2 * R + 1) ^ 8 := by
  classical
  obtain ⟨c, h⟩ := h
  have sub : T.filter (fun x => s x ≠ o) ⊆ (box R).image (· + c) := fun x hx => by
    refine mem_image.2 ⟨x - c, mem_box.2 fun i => ?_, sub_add_cancel x c⟩
    exact h x (mem_filter.1 hx).2 i
  calc ∑ x ∈ T, f (s x) = ∑ x ∈ T with s x ≠ o, f (s x) := by
        refine (sum_filter_of_ne fun x _ hx => ?_).symm
        rintro e; rw [e, blank] at hx; exact hx rfl
    _ ≤ (T.filter fun x => s x ≠ o).card • M := sum_le_card_nsmul _ _ _ fun x _ => top _
    _ ≤ (2 * R + 1) ^ 8 * M := by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_le_card sub).trans (card_image_le.trans (card_box R).le))
    _ = _ := mul_comm _ _

/-- **A reading at one address has finitely many values**, for all worlds. -/
theorem few_readings [Finite A] {W : Finset V} (g : (W → A) → ℝ) : (Set.range fun p : (V → A) × V => g fun w => p.1 (p.2 + w)).Finite :=
  (Set.finite_range g).subset (by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩)

/-- **So its largest ratio is fixed.** -/
theorem reading_top [Finite A] {W : Finset V} (g : (W → A) → ℝ) (pos : ∀ a, 0 < g a) : ∃ B, ∀ (s t : V → A) (x y : V), g (fun w => s (x + w)) ≤ B * g (fun w => t (y + w)) := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun p : (W → A) × (W → A) => g p.1 / g p.2).bddAbove
  exact ⟨B, fun s t x y => (div_le_iff₀ (pos _)).1 (hB ⟨(_, _), rfl⟩)⟩

/-! ## The directions -/

/-- Three steps in E8 that space does not see. -/
def hidden : Fin 3 → V := ![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 2, 0, 0, 0], ![0, 1, 4, 4, 3, 0, 0, 0]]

/-- **Three hidden directions, and no more.** A difference that stays at one place, counts no tick, and is at a right angle to what no tick meets. -/
theorem hidden_iff (d : V) : (place d = 0 ∧ pairing d count = 0 ∧ pairing d E8Action.AlignedSectors.q = 0) ↔ ∃! c : Fin 3 → ℤ, d = ∑ i, c i • hidden i := by
  have g (w u : V) (e : gram.mulVec w = u) : pairing d w = ∑ i, d i * u i := by rw [← e]; rfl
  have a0 := g (axis 0) ![0, 0, 0, 0, 0, -1, 2, 0] (by decide +kernel)
  have a1 := g (axis 1) ![0, 0, 0, 0, 0, 1, -2, 2] (by decide +kernel)
  have a2 := g (axis 2) ![0, 0, 0, 0, 0, 1, 0, -2] (by decide +kernel)
  have a3 := g count ![0, 4, -1, 0, 0, -2, 0, 0] (by decide +kernel)
  have a4 := g E8Action.AlignedSectors.q ![0, -1, -1, 2, -1, 0, 0, 0] (by decide +kernel)
  have p : place d = 0 ↔ pairing d (axis 0) = 0 ∧ pairing d (axis 1) = 0 ∧ pairing d (axis 2) = 0 := by
    rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_two]; rfl
  have e (c : Fin 3 → ℤ) : d = ∑ i, c i • hidden i ↔ d 0 = c 0 ∧ d 1 = c 2 ∧ d 2 = 4 * c 2 ∧ d 3 = c 1 + 4 * c 2 ∧ d 4 = 2 * c 1 + 3 * c 2 ∧ d 5 = 0 ∧ d 6 = 0 ∧ d 7 = 0 := by
    rw [funext_iff]
    simp [Fin.forall_fin_succ, Fin.sum_univ_three, hidden, mul_comm]
  rw [p, a0, a1, a2, a3, a4]
  simp only [e, Fin.sum_univ_eight]
  simp
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, h3, h4⟩
    refine ⟨![d 0, d 3 - 4 * d 1, d 1], ?_, ?_⟩
    · simp; omega
    · rintro c ⟨c0, c1, c2, c3, c4, -⟩
      funext i; fin_cases i <;> simp <;> omega
  · rintro ⟨c, ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩, -⟩
    omega

/-- **Each is reached** by two words of one or two ticks. -/
theorem hidden_reached : (∃ a ∈ ticks, ∃ b ∈ ticks, a - b = hidden 0) ∧ ∀ i, ∃ a ∈ ticks, ∃ b ∈ ticks, ∃ c ∈ ticks, ∃ e ∈ ticks, (a + b) - (c + e) = hidden i := by
  refine ⟨by decide +kernel, ?_⟩
  decide +kernel

/-- Equal numbers of ticks that end at one place differ by a hidden step. -/
theorem ticks_hidden (a b : List V) (ha : ∀ r ∈ a, r ∈ ticks) (hb : ∀ r ∈ b, r ∈ ticks) (len : a.length = b.length) (same : place a.sum = place b.sum) : ∃ c : Fin 3 → ℤ, a.sum - b.sum = ∑ i, c i • hidden i := by
  have n (l : List V) (h : ∀ r ∈ l, r ∈ ticks) : pairing l.sum count = l.length ∧ pairing l.sum E8Action.AlignedSectors.q = 0 := by
    induction l with
    | nil => decide +kernel
    | cons r l ih =>
      obtain ⟨u, v⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      have t := mem_ticks.1 (h r List.mem_cons_self)
      have k : ∀ r ∈ ticks, pairing r E8Action.AlignedSectors.q = 0 := by decide +kernel
      rw [List.sum_cons, pair_add_left, pair_add_left, u, v, forward_one r t.1 t.2, k r (h r List.mem_cons_self), List.length_cons]
      exact ⟨by push_cast; ring, by norm_num⟩
  have sub (x y w : V) : pairing (x - y) w = pairing x w - pairing y w := by rw [sub_eq_add_neg, pair_add_left, pair_neg_left, ← sub_eq_add_neg]
  refine ((hidden_iff _).1 ⟨by rw [place_sub, same, sub_self], ?_, ?_⟩).exists
  · rw [sub, (n a ha).1, (n b hb).1, len, sub_self]
  · rw [sub, (n a ha).2, (n b hb).2, sub_self]

/-! ## Who spreads there -/

/-- For a root of spacetime the place and the tick count fix the address. -/
theorem spacetime_step : ∀ r ∈ E8Action.ClockAlignment.spacetimeRoots, (4 : ℤ) • r = (2 * pairing r count) • RestTicks.rest + ∑ j, place r j • axis j := by decide +kernel

/-- **The same for each word of them.** -/
theorem spacetime_place (a : List V) (ha : ∀ r ∈ a, r ∈ E8Action.ClockAlignment.spacetimeRoots) : (4 : ℤ) • a.sum = (2 * pairing a.sum count) • RestTicks.rest + ∑ j, place a.sum j • axis j := by
  induction a with
  | nil => decide +kernel
  | cons r a ih =>
    have t := spacetime_step r (ha r List.mem_cons_self)
    have u := ih fun x hx => ha x (List.mem_cons_of_mem _ hx)
    rw [List.sum_cons, smul_add, t, u, place_add, pair_add_left]
    simp only [Fin.sum_univ_three, Pi.add_apply]
    module

/-- **What hops with these roots has no hidden spread.** -/
theorem matter_stays (a b : List V) (ha : ∀ r ∈ a, r ∈ E8Action.ClockAlignment.spacetimeRoots) (hb : ∀ r ∈ b, r ∈ E8Action.ClockAlignment.spacetimeRoots) (ticks : pairing a.sum count = pairing b.sum count)
    (same : place a.sum = place b.sum) : a.sum = b.sum := by
  have e : (4 : ℤ) • a.sum = (4 : ℤ) • b.sum := by rw [spacetime_place a ha, spacetime_place b hb, ticks, same]
  funext i
  have := congrFun e i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  omega

/-! ## Which ticks a record can take -/

/-- **Only the six hops and the stay keep the key.** -/
theorem label_ticks : ∀ r ∈ ticks, E8Action.ClockAlignment.glueKey r = 0 ↔ r ∈ RestTicks.spacetimeTicks ∨ r = RestTicks.stillTick := by decide +kernel

theorem label_count : (ticks.filter fun r => E8Action.ClockAlignment.glueKey r = 0).length = 7 ∧ (ticks.filter fun r => E8Action.ClockAlignment.glueKey r ≠ 0).length = 15 := by decide +kernel

theorem label_step : ∀ r ∈ ticks, E8Action.ClockAlignment.glueKey r = 0 →
    (4 : ℤ) • r = (2 : ℤ) • RestTicks.rest + ∑ j, place r j • axis j - (if r = RestTicks.stillTick then (2 : ℤ) else 0) • (RestTicks.rest - (2 : ℤ) • RestTicks.stillTick) := by decide +kernel

/-- **One hidden direction is left.** `m` and `m'` count the stays. -/
theorem label_place (a : List V) (ha : ∀ r ∈ a, r ∈ ticks ∧ E8Action.ClockAlignment.glueKey r = 0) :
    (4 : ℤ) • a.sum = (2 * a.length : ℤ) • RestTicks.rest + ∑ j, place a.sum j • axis j - (2 * a.count RestTicks.stillTick : ℤ) • (RestTicks.rest - (2 : ℤ) • RestTicks.stillTick) := by
  induction a with
  | nil => decide +kernel
  | cons r a ih =>
    have t := label_step r (ha r List.mem_cons_self).1 (ha r List.mem_cons_self).2
    have u := ih fun x hx => ha x (List.mem_cons_of_mem _ hx)
    rw [List.sum_cons, smul_add, t, u, place_add, List.count_cons, List.length_cons]
    by_cases h : r = RestTicks.stillTick
    · simp only [h, Fin.sum_univ_three, Pi.add_apply, ite_true, beq_self_eq_true]
      push_cast; module
    · simp only [h, Fin.sum_univ_three, Pi.add_apply, ite_false, beq_iff_eq]
      push_cast; module

theorem one_hidden (a b : List V) (ha : ∀ r ∈ a, r ∈ ticks ∧ E8Action.ClockAlignment.glueKey r = 0) (hb : ∀ r ∈ b, r ∈ ticks ∧ E8Action.ClockAlignment.glueKey r = 0) (len : a.length = b.length) (same : place a.sum = place b.sum) :
    (2 : ℤ) • (a.sum - b.sum) = ((b.count RestTicks.stillTick : ℤ) - a.count RestTicks.stillTick) • (RestTicks.rest - (2 : ℤ) • RestTicks.stillTick) := by
  have e : (4 : ℤ) • (a.sum - b.sum) = (2 * ((b.count RestTicks.stillTick : ℤ) - a.count RestTicks.stillTick)) • (RestTicks.rest - (2 : ℤ) • RestTicks.stillTick) := by
    rw [smul_sub, label_place a ha, label_place b hb, len, same]; module
  funext i
  have := congrFun e i
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc] at this ⊢
  omega

/-- Two ticks of one key that both move in space differ only by their places. -/
theorem same_key_step : ∀ r ∈ ticks, ∀ s ∈ ticks, E8Action.ClockAlignment.glueKey r = E8Action.ClockAlignment.glueKey s → place r ≠ 0 → place s ≠ 0 →
    (4 : ℤ) • r - ∑ j, place r j • axis j = (4 : ℤ) • s - ∑ j, place s j • axis j := by decide +kernel

/-- **One key at each tick, and no stay: the place fixes the address.** The key may be any of the four. -/
theorem same_key {r₀ : V} (h₀ : r₀ ∈ ticks) (m₀ : place r₀ ≠ 0) (a b : List V) (ha : ∀ r ∈ a, r ∈ ticks ∧ E8Action.ClockAlignment.glueKey r = E8Action.ClockAlignment.glueKey r₀ ∧ place r ≠ 0)
    (hb : ∀ r ∈ b, r ∈ ticks ∧ E8Action.ClockAlignment.glueKey r = E8Action.ClockAlignment.glueKey r₀ ∧ place r ≠ 0) (len : a.length = b.length) (same : place a.sum = place b.sum) : a.sum = b.sum := by
  have w (l : List V) (hl : ∀ r ∈ l, r ∈ ticks ∧ E8Action.ClockAlignment.glueKey r = E8Action.ClockAlignment.glueKey r₀ ∧ place r ≠ 0) :
      (4 : ℤ) • l.sum = (l.length : ℤ) • ((4 : ℤ) • r₀ - ∑ j, place r₀ j • axis j) + ∑ j, place l.sum j • axis j := by
    induction l with
    | nil => simp [show place (0 : V) = 0 by decide +kernel]
    | cons r l ih =>
      obtain ⟨x, y, z⟩ := hl r List.mem_cons_self
      have t := sub_eq_iff_eq_add.1 (same_key_step r x r₀ h₀ y z m₀)
      rw [List.sum_cons, smul_add, t, ih fun x hx => hl x (List.mem_cons_of_mem _ hx), place_add]
      simp only [Fin.sum_univ_three, Pi.add_apply, List.length_cons]
      push_cast; module
  have e : (4 : ℤ) • a.sum = (4 : ℤ) • b.sum := by rw [w a ha, w b hb, len, same]
  funext i
  have := congrFun e i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  omega

/-! ## The list of what can grow -/

/-- **Three forms, for each kind of content.** Let the contents of an address have a cost with finitely many below each budget. Then a history comes back, or it spreads past each bound for good, or the cost at some address passes each bound. -/
theorem three_forms {A : Type*} (o : A) (κ : A → ℝ) (few : ∀ c, {a | κ a ≤ c}.Finite) (s : ℕ → V → A) :
    (∃ i j, i < j ∧ ∃ v, s j = moved v (s i)) ∨ (∀ R, ∃ N, ∀ n, N ≤ n → ¬Within o (s n) R) ∨ ∀ C, ∃ n x, C < κ (s n x) := by
  by_cases h : ∀ C, ∃ n x, C < κ (s n x)
  · exact .inr (.inr h)
  push Not at h
  obtain ⟨C, hC⟩ := h
  let A' := {a // κ a ≤ max C (κ o)}
  have : Finite A' := (few _).to_subtype
  let s' : ℕ → V → A' := fun n x => ⟨s n x, (hC n x).trans (le_max_left _ _)⟩
  rcases back_or_spread (o := (⟨o, le_max_right _ _⟩ : A')) s' with ⟨i, j, ij, v, e⟩ | w
  · exact .inl ⟨i, j, ij, v, funext fun x => congrArg Subtype.val (congrFun e x)⟩
  · refine .inr (.inl fun R => ?_)
    obtain ⟨N, hN⟩ := w R
    refine ⟨N, fun n hn k => hN n hn ?_⟩
    obtain ⟨c, hc⟩ := k
    exact ⟨c, fun x hx => hc x fun q => hx (Subtype.ext q)⟩

/-- **With a top on the cost at each address the old list is whole again.** -/
theorem with_top {A : Type*} (o : A) (κ : A → ℝ) (few : ∀ c, {a | κ a ≤ c}.Finite) (s : ℕ → V → A) {C : ℝ} (top : ∀ n x, κ (s n x) ≤ C) :
    (∃ i j, i < j ∧ ∃ v, s j = moved v (s i)) ∨ ∀ R, ∃ N, ∀ n, N ≤ n → ¬Within o (s n) R := by
  rcases three_forms o κ few s with h | h | h
  · exact .inl h
  · exact .inr h
  · obtain ⟨n, x, k⟩ := h C; exact absurd (top n x) (not_le.2 k)

/-- **`back_or_spread` needs its finite contents.** One number at one address that counts the ticks does not come back and does not spread. -/
theorem needs_finite : ∃ s : ℕ → V → ℤ, (∀ n, Within 0 (s n) 0) ∧ ∀ i j, i < j → ¬∃ v, s j = moved v (s i) := by
  refine ⟨fun n => Pi.single 0 (n : ℤ), fun n => ⟨0, fun x hx i => ?_⟩, fun i j ij ⟨v, h⟩ => ?_⟩
  · have : x = 0 := by by_contra k; exact hx (by simp [k])
    simp [this]
  · have := congrFun h 0
    simp only [moved, zero_add, Pi.single_eq_same, Pi.single_apply] at this
    split_ifs at this <;> omega

end PMCosmology.WaysToGrow
