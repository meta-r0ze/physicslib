import E8Transitions.LinkMeeting
import PersistenceMechanics.CapacityPartitioning

/-!
# Governor and Protocol of a link

`LinkMessage` proves Capacity, Map, Margin and Toll of a link. Here are the other two. The cost is not used, nor that each tick has the same rule.

**What a link is** (`Link`). At each tick the two ends take two roots that add up to one tick `r` of spacetime. Which two is free, and it may change from tick to tick. They start at one place. The offset of the ends is always a word of the codebook: nothing, or one link of space.

**Governor** (`held`). For every history of a link:
* After each even number of ticks both ends are at one place. After each odd number they are one message apart, at a right angle to `r`.
* `both_at`: so after `2n` ticks both ends are `n` steps `r` further, whatever happened between.
* The reason is `next_word`: after a message `m`, no pair of steps leads to another word except the pair that takes `m` back. Two messages in a row are never a link of space.
* `exchanged`: if an end keeps its internal part, taking `m` back is the exchange of `LinkMessage`.

So **Map gives Governor.** Capacity alone gives less: `must_turn` says that ends which pass for ever leave each finite region. The cost gives the same answer in its own way (`LinkMeeting.no_parting`).

**Protocol** (`signed`). One end reads the message `m`, and the other end reads `−m`. The account of the link is what the two read together. It gets the same amount each time the link is used. **If the account stays finite, this amount is zero, so the two readings are opposite.** This is the failure mode of Protocol in PM, with no new premise: an account that drifts leaves each bound (`CapacityPartitioning.bounded_backlog_zero_drift`).
* `polarizations`: so a reading of the four messages has two free numbers. The sign was a premise in `LinkMessage.two_states`, and here it is a result.

**Both ends to one corner?** `same_corner`: then the square of the sum is two minima and not one, so the sum is not a tick of light. `nothing_read`: a reading of `m` alone is zero for it. `Link` leaves such pairs out.

**Another pair: a carrier and an empty line.** `E8Action.CarrierPair` has a pair with the speed of matter. Its carrier takes a tick `r` of light, and the empty line is that of a tick `r'`. On E8 the pair is the difference `r − r'`.
* `pair_is_link`: **for two ticks at a right angle this is a link of space**, each of the 12 links in two ways. It costs one minimum and it counts no tick. As two records the two cost two minima. For opposite ticks it is no root, and for equal ticks it is nothing.
* So this pair has Capacity, Map and Toll too. Its Governor is open: after a link there is more than one way to another word (`pair_not_forced`).

**`link_pillars`**: the six together, for each of the six ticks of spacetime.

**What is left as a premise:** that a link is what `Link` says, and that its account is finite. **Not shown:** the six pillars as an `AdmittedExecution`. This needs the phase of a message for each tick, which is its energy.
-/

noncomputable section
open Matrix Finset
namespace E8Transitions.LinkPillars
open E8Substrate E8Substrate.Lattices E8Action.ClockRing E8Action.ClockAlignment TickSpeeds Space LinkMessage Opening PersistenceMechanics

/-- How much further apart the ends are after one tick. -/
def offset (r a : V) : Fin 3 → ℤ := place a - place (r - a)

/-- The offset is nothing or one link of space. -/
def Word (o : Fin 3 → ℤ) : Prop := o = 0 ∨ ∃ m ∈ sliceRoots, o = place m

/-- **A link.** The two ends start at `x₀`. The first takes the root `s t`, the second takes `r − s t`. -/
structure Link (r : V) (x₀ : Fin 3 → ℤ) (s : ℕ → V) (x y : ℕ → Fin 3 → ℤ) : Prop where
  roots : ∀ t, s t ∈ splits r
  start : x 0 = x₀ ∧ y 0 = x₀
  first : ∀ t, x (t + 1) = x t + place (s t)
  second : ∀ t, y (t + 1) = y t + place (r - s t)
  word : ∀ t, Word (x t - y t)

/-! ## Governor -/

theorem link_length : ∀ m ∈ sliceRoots, place m ⬝ᵥ place m = 8 := by decide +kernel

theorem next_length : ∀ r ∈ lights, ∀ m ∈ messages r, ∀ c ∈ splits r, (place m + offset r c) ⬝ᵥ (place m + offset r c) = 8 ∨ place m + offset r c = 0 → offset r c = -place m := by decide +kernel

/-- **After a message there is one way to a word: back.** -/
theorem next_word {r m c : V} (hr : r ∈ lights) (hm : m ∈ messages r) (hc : c ∈ splits r) (w : Word (place m + offset r c)) : offset r c = -place m := by
  refine next_length r hr m hm c hc ?_
  rcases w with e | ⟨n, hn, e⟩
  · exact .inr e
  · exact .inl (by rw [e]; exact link_length n hn)

theorem never_none : ∀ r ∈ lights, ∀ c ∈ splits r, offset r c ≠ 0 := by decide +kernel

/-- From one place the ends go to a message. -/
theorem first_word {r c : V} (hr : r ∈ lights) (hc : c ∈ splits r) (w : Word (offset r c)) : ∃ m ∈ messages r, offset r c = place m := by
  rcases w with e | ⟨m, hm, e⟩
  · exact absurd e (never_none r hr c hc)
  · exact ⟨m, (sideways r hr c hc m hm e).1, e⟩

variable {r : V} {x₀ : Fin 3 → ℤ} {s : ℕ → V} {x y : ℕ → Fin 3 → ℤ}

theorem Link.step (l : Link r x₀ s x y) (t : ℕ) : x (t + 1) - y (t + 1) = (x t - y t) + offset r (s t) := by
  rw [l.first, l.second, offset]; abel

/-- **Governor.** Every history of a link: together at even ticks, one message apart at odd ticks. -/
theorem held (hr : r ∈ lights) (l : Link r x₀ s x y) (n : ℕ) : x (2 * n) = y (2 * n) ∧
    ∃ m ∈ messages r, x (2 * n + 1) - y (2 * n + 1) = place m ∧ offset r (s (2 * n)) = place m ∧ offset r (s (2 * n + 1)) = -place m := by
  have go (n : ℕ) (h : x (2 * n) = y (2 * n)) : ∃ m ∈ messages r, x (2 * n + 1) - y (2 * n + 1) = place m ∧ offset r (s (2 * n)) = place m ∧ offset r (s (2 * n + 1)) = -place m := by
    have e := l.step (2 * n)
    rw [h, sub_self, zero_add] at e
    obtain ⟨m, hm, k⟩ := first_word hr (l.roots _) (e ▸ l.word (2 * n + 1))
    have w := l.word (2 * n + 1 + 1)
    rw [l.step, e, k] at w
    exact ⟨m, hm, e.trans k, k, next_word hr hm (l.roots _) w⟩
  have even (n : ℕ) : x (2 * n) = y (2 * n) := by
    induction n with
    | zero => rw [mul_zero, l.start.1, l.start.2]
    | succ n ih =>
      obtain ⟨m, -, a, -, b⟩ := go n ih
      have e := l.step (2 * n + 1)
      rw [a, b, add_neg_cancel] at e
      exact sub_eq_zero.1 e
  exact ⟨even n, go n (even n)⟩

/-- The two ends together go one `r` for each tick. -/
theorem centre (l : Link r x₀ s x y) (t : ℕ) : x t + y t = x₀ + x₀ + t • place r := by
  induction t with
  | zero => rw [l.start.1, l.start.2, zero_smul, add_zero]
  | succ t ih =>
    have p : place (s t) + place (r - s t) = place r := by
      funext i
      simp only [place, Pi.add_apply]
      rw [← pair_add_left, add_sub_cancel]
    rw [l.first, l.second, add_add_add_comm, ih, p, succ_nsmul, add_assoc]

/-- **After `2n` ticks both ends are `n` steps `r` further**, for every history. -/
theorem both_at (hr : r ∈ lights) (l : Link r x₀ s x y) (n : ℕ) : x (2 * n) = x₀ + n • place r ∧ y (2 * n) = x₀ + n • place r := by
  have e := (held hr l n).1
  have c := centre l (2 * n)
  have k : x (2 * n) = x₀ + n • place r := by
    rw [← e, two_mul n, add_smul] at c
    funext i
    have := congrFun c i
    simp only [Pi.add_apply] at this ⊢
    rw [two_mul] at *
    omega
  exact ⟨k, e ▸ k⟩

/-- **It is the exchange**, if the end keeps its internal part. -/
theorem exchanged {a b m : V} (hr : r ∈ lights) (ha : a ∈ splits r) (hb : b ∈ splits r) (hm : m ∈ messages r) (h : offset r a = place m) (back : offset r b = -place m)
    (keeps : ∀ d ∈ internalRoots, pairing b d = pairing a d) : b = mirror m a := by
  refine (only_two r hr a ha m hm h b hb keeps).resolve_left fun e => never_none r hr a ha ?_
  rw [e, h] at back
  rw [h]
  funext i
  have := congrFun back i
  simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢
  omega

/-- **Capacity alone**: ends that pass for ever leave each finite region. -/
theorem must_turn {o : Fin 3 → ℤ} (h : o ≠ 0) : Function.Injective fun n : ℕ => n • o := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  intro a b e
  have := congrFun e i
  simp only [Pi.smul_apply, nsmul_eq_mul] at this
  exact_mod_cast mul_right_cancel₀ hi this

/-! ## Protocol -/

/-- **Protocol.** `R` is what an end reads, `q` the account of the link: each use adds what both ends read. If the account stays finite, the two readings are opposite. -/
theorem signed (R : V → ℝ) (m : V) (q : ℕ → ℝ) (use : ∀ n, q (n + 1) = q n + (R m + R (-m))) {B : ℝ} (finite : ∀ n, |q n| ≤ B) : R (-m) = -R m := by
  have := CapacityPartitioning.bounded_backlog_zero_drift (q 0) _ B fun n => by
    rw [← CapacityPartitioning.constant_drift_formula q _ use n]; exact finite n
  linarith

/-- **Two polarizations.** Finite accounts leave two free numbers. -/
theorem polarizations (hr : r ∈ lights) : ∃ m ∈ messages r, ∃ n ∈ messages r, pairing m n = 0 ∧ ∀ R S : V → ℝ,
    (∀ x ∈ messages r, ∃ q : ℕ → ℝ, ∃ B, (∀ n, q (n + 1) = q n + (R x + R (-x))) ∧ ∀ n, |q n| ≤ B) → (∀ x ∈ messages r, ∃ q : ℕ → ℝ, ∃ B, (∀ n, q (n + 1) = q n + (S x + S (-x))) ∧ ∀ n, |q n| ≤ B) →
    R m = S m → R n = S n → ∀ x ∈ messages r, R x = S x := by
  obtain ⟨m, hm, n, hn, o, h⟩ := two_messages r hr
  refine ⟨m, hm, n, hn, o, fun R S hR hS a b x hx => ?_⟩
  have opp (T : V → ℝ) (hT : ∀ x ∈ messages r, ∃ q : ℕ → ℝ, ∃ B, (∀ n, q (n + 1) = q n + (T x + T (-x))) ∧ ∀ n, |q n| ≤ B) {y : V} (hy : y ∈ messages r) : T (-y) = -T y := by
    obtain ⟨q, B, u, f⟩ := hT y hy
    exact signed T y q u f
  rcases h x hx with rfl | rfl | rfl | rfl
  · exact a
  · rw [opp R hR hm, opp S hS hm, a]
  · exact b
  · rw [opp R hR hn, opp S hS hn, b]

/-- **The ends of a message never take the same step.** `a` and `b` go to one corner with opposite internal parts. Their sum costs two minima, so it is not a tick, and `b` comes from the other end by the exchange. -/
theorem same_corner : ∀ r ∈ lights, ∀ a ∈ splits r, ∀ m ∈ messages r, Ends r a m → place (mirror m (r - a)) = place a ∧ pairing (a + mirror m (r - a)) (a + mirror m (r - a)) = 4 := by decide +kernel

/-- And a reading that changes sign with the end is zero for it: its message is nothing. -/
theorem nothing_read (R : V → ℝ) (h : R (-0) = -R 0) : R 0 = 0 := by rw [neg_zero] at h; linarith

/-! ## A carrier and an empty line -/

/-- **The pair is a link of space.** -/
theorem pair_is_link : (∀ r ∈ lights, ∀ s ∈ lights, place r ⬝ᵥ place s = 0 → r - s ∈ sliceRoots ∧ pairing (r - s) (r - s) = 2 ∧ pairing (r - s) TickCount.count = 0) ∧
    (∀ m ∈ sliceRoots, ((lights.flatMap fun r => lights.map fun s => r - s).filter fun d => d = m).length = 2) ∧ ∀ r ∈ lights, ∀ s ∈ lights, place r = -place s → pairing (r - s) (r - s) = 4 := by decide +kernel

/-- **Its next step is not forced.** After a link there are pairs of ticks that lead to nothing, and others that lead to another link. -/
theorem pair_not_forced : ∀ m ∈ sliceRoots, (∃ r ∈ lights, ∃ s ∈ lights, m + (r - s) = 0) ∧ ∃ r ∈ lights, ∃ s ∈ lights, r - s ≠ 0 ∧ m + (r - s) ∈ sliceRoots := by decide +kernel

/-! ## The six -/

/-- **The six pillars of a link**, for each tick of spacetime. In order: Capacity, Map, Margin, Toll, Governor, Protocol. -/
theorem link_pillars (hr : r ∈ lights) :
    (messages r).length = 4 ∧
    (∀ a ∈ splits r, Word (offset r a) → ∃ m ∈ messages r, offset r a = place m) ∧
    (∀ m ∈ messages r, ∀ n ∈ messages r, m ≠ n → 4 ≤ pairing (m - n) (m - n)) ∧
    (∀ a ∈ splits r, pairing a a + pairing (r - a) (r - a) = pairing r r + 2) ∧
    (∀ x₀ s x y, Link r x₀ s x y → ∀ n, x (2 * n) = y (2 * n) ∧ ∃ m ∈ messages r, x (2 * n + 1) - y (2 * n + 1) = place m) ∧
    (∀ (R : V → ℝ), ∀ m ∈ messages r, ∀ q : ℕ → ℝ, (∀ n, q (n + 1) = q n + (R m + R (-m))) → (∃ B, ∀ n, |q n| ≤ B) → R (-m) = -R m) :=
  ⟨(four_messages r hr).1, fun _ ha w => first_word hr ha w, margin r hr, price r hr,
    fun _ _ _ _ l n => ⟨(held hr l n).1, let ⟨m, hm, e, _⟩ := (held hr l n).2; ⟨m, hm, e⟩⟩, fun R m _ q u ⟨_, f⟩ => signed R m q u f⟩

theorem mirror_split : ∀ r ∈ lights, ∀ a ∈ splits r, ∀ m ∈ messages r, Ends r a m → pairing (mirror m a) r = 1 ∧ mirror m a ∈ rootList := by decide +kernel

/-- There are links: the pair of `LinkMessage.goes`. -/
theorem link_exists {a m : V} (hr : r ∈ lights) (ha : a ∈ splits r) (hm : m ∈ messages r) (h : Ends r a m) (x₀ : Fin 3 → ℤ) :
    ∃ s x y, Link r x₀ s x y := by
  obtain ⟨e1, e2, e3, e4, -, -⟩ := exchange r hr a ha m hm h
  have hb : mirror m a ∈ splits r := by
    obtain ⟨q, k⟩ := mirror_split r hr a ha m hm h
    exact List.mem_filter.2 ⟨k, by simpa using q⟩
  have e5 : r - mirror m a = mirror m (r - a) := sub_eq_of_eq_add' e3.symm
  have p : place a + place (r - a) = place r := by
    funext i
    simp only [place, Pi.add_apply]
    rw [← pair_add_left, add_sub_cancel]
  refine ⟨fun t => if Even t then a else mirror m a, fun t => x₀ + (t / 2) • place r + if Even t then 0 else place a, fun t => x₀ + (t / 2) • place r + if Even t then 0 else place (r - a),
    ⟨fun t => ?_, by simp, fun t => ?_, fun t => ?_, fun t => ?_⟩⟩
  · by_cases k : Even t <;> simp only [k, ite_true, ite_false] <;> assumption
  · rcases Nat.even_or_odd' t with ⟨n, rfl | rfl⟩
    · have : (2 * n + 1) / 2 = n := by omega
      simp [this]
    · have a1 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
      have a2 : (2 * n + 1) / 2 = n := by omega
      have a3 : Even (2 * n + 1 + 1) := ⟨n + 1, by ring⟩
      have a4 : ¬ Even (2 * n + 1) := by simp
      simp only [a1, a2, a3, a4, ite_true, ite_false, e1, add_zero]
      rw [succ_nsmul, ← p]; abel
  · rcases Nat.even_or_odd' t with ⟨n, rfl | rfl⟩
    · have : (2 * n + 1) / 2 = n := by omega
      simp [this]
    · have a1 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
      have a2 : (2 * n + 1) / 2 = n := by omega
      have a3 : Even (2 * n + 1 + 1) := ⟨n + 1, by ring⟩
      have a4 : ¬ Even (2 * n + 1) := by simp
      simp only [a1, a2, a3, a4, ite_true, ite_false, e5, e2, add_zero]
      rw [succ_nsmul, ← p]; abel
  · by_cases k : Even t
    · left; simp [k]
    · right
      refine ⟨m, (List.mem_filter.1 hm).1, ?_⟩
      simp only [k, ite_false, add_sub_add_left_eq_sub]
      exact h

end E8Transitions.LinkPillars
