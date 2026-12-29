import E8Action.Link.PortRecord
import E8Action.Link.UnitStock

/-!
# A world whose links have a top

`PortWorld` and `PortPrice`: with a coin that does not read the links, a charge in a closed world leaves each finite range, unless it only goes back and forth. PM asks for a finite node. **Do the two exclude each other? No.** What fails is one premise: that the coin is the same whatever the links hold. PM has no rule that says this. It was put in with the coins.

**What has to give** (`not_all_ways`, `blind_leaves`). These can not all hold: a finite range, Gauss in whole numbers, a hop in each tick, and each way free at each state. **Give up the last and the rest stay.** So no tick without a hop is needed.

| Statement | Where |
| --- | --- |
| A hop stays in the range exactly if its near store has a unit | `go_within` |
| The way that a charge came by is always open | `back_open` |
| A charge has an open way, unless `6B` units come in at its place. This is Gauss | `some_open`; `E8Action.UnitStock.surplus` |
| **Straight on, and back where the way is shut:** one hop in each tick, nothing merges, Gauss is kept | `turn`, `turn_stays`, `turn_inj`, `turn_law` |
| Each history of it comes back exactly, and its price has a top | `turn_returns` |
| **In a closed world the field turns the charge round** | `must_turn` |
| Amplitudes: each coin on the open ways, with any phase, keeps the norm and the range | `OpenCoin`, `tick_stays`, `tick_norm` |
| There is one that treats all open ways alike. With all six open it is `grover` | `openGrover`, `openGrover_full` |
| Two opposite charges can both hop in each tick. The step back has both ways turned | `both`, `both_apart`, `both_back` |
| **Up to each time, and from each start of finite size, nothing tells it from the links without a top**, if `B` is above the size and the time together | `agrees`, `agrees_amplitude` |
| One place and `B = 1`: the number goes `0, −1, 0, 1, 0` | `smallest` |

All states are in one finite set. So this world has a budget, a bounded mean, and it is held (`PersistenceMechanics.RecordBounds`).

**What the field does to the charge.**
* **At the top it changes the way.** A charge that goes round empties the store ahead of it by one unit in each lap, and then it has to turn.
* **Below the top it does so only through the phase** of the price, by interference. The number of open ways does not see it. The price `q n²/2` gives no earlier top: a phase is no refusal, and the budget `T` of `WholeRate.few` is supplied.
* **No work is given back.** A hop changes the price number by one, less twice the number ahead (`PortPrice.hop_bill`), and no other number changes against it. On the way back the price goes down again, since the charge undoes its own flux. So this is a range that is kept, and not a balance of work. That each tick has a hop and the price is only a phase stays as it was.

**Not derived.** The value of `B`, or that all links have one `B`. That the store is on the link and not shared by the links of a place. The coin on the open ways: symmetry leaves it free, and `turn` and `openGrover` are two examples. The two phases that `FiniteLink.edge_alone` leaves. The step of the squares with a top, and so light.
-/

noncomputable section
open Finset Matrix
open scoped Classical
namespace E8Action.FiniteWorld
open JointStep PortCoin PortRegister PortWorld PortPrice PersistenceMechanics

variable {X : Type*} [AddCommGroup X] [DecidableEq X] (d : Fin 3 → X)

/-- A place and all links. -/
abbrev Site (X : Type*) := X × (Fin 3 → X → ℤ)

/-- There is a unit to take along this way. -/
def Open (B : ℕ) (a : Way) (p : Site X) : Prop := -(B : ℤ) < ahead d a p

instance (B : ℕ) (a : Way) (p : Site X) : Decidable (Open d B a p) := inferInstanceAs (Decidable (_ < _))

omit [DecidableEq X] in
/-- **The same as units held at the ends** (`UnitStock`): count from `-B` up, with `2B` units on each link. -/
theorem as_units (B : ℕ) (p : Site X) : (InRange B p.2 ↔ UnitStock.Fits (2 * B) fun j x => p.2 j x + B) ∧ ∀ a, UnitStock.held d (2 * B) (fun j x => p.2 j x + B) p.1 a = B + ahead d a p := by
  refine ⟨forall₂_congr fun j x => ?_, fun a => ?_⟩
  · dsimp only; rw [abs_le]; constructor <;> rintro ⟨h, k⟩ <;> constructor <;> omega
  · unfold UnitStock.held ahead; split_ifs <;> ring

/-! ## What is open -/

omit [DecidableEq X] in
theorem ahead_bound {B : ℕ} {p : Site X} (h : InRange B p.2) (a : Way) : |ahead d a p| ≤ B := by
  unfold ahead; split_ifs
  · exact h _ _
  · rw [abs_neg]; exact h _ _

/-- **Seen from the other end** the number has the other sign, and one unit more. -/
theorem ahead_back (a : Way) (p : Site X) : ahead d (JointStep.flip a) (go d a p) = 1 - ahead d a p := by
  obtain ⟨x, m⟩ := p
  obtain ⟨i, b⟩ := a
  cases b <;> (simp [ahead, go, JointStep.flip, writes, hop, WholeRate.carry, ← sub_eq_add_neg]; try ring)

/-- **A hop stays in the range exactly if its way is open.** -/
theorem go_within {B : ℕ} {p : Site X} (h : InRange B p.2) (a : Way) : InRange B (go d a p).2 ↔ Open d B a p := by
  constructor
  · intro k
    have := abs_le.1 (ahead_bound d k (JointStep.flip a))
    rw [ahead_back] at this
    unfold Open; linarith [this.2, show (0 : ℤ) ≤ 1 by norm_num, this.1, Int.lt_iff_add_one_le.1 (show (0 : ℤ) < 1 by norm_num)]
  · intro k j y
    obtain ⟨x, m⟩ := p
    obtain ⟨i, b⟩ := a
    have hy := abs_le.1 (h j y)
    cases b
    · simp only [Open, ahead, Bool.false_eq_true, ite_false] at k
      simp only [go, writes, Bool.false_eq_true, ite_false]
      split_ifs with e
      · obtain ⟨rfl, rfl⟩ := e
        rw [abs_le]; constructor <;> dsimp only at * <;> omega
      · rw [add_zero]; exact h j y
    · simp only [Open, ahead, ite_true] at k
      simp only [go, writes, ite_true, WholeRate.carry]
      split_ifs with e
      · obtain ⟨rfl, rfl⟩ := e
        rw [abs_le]; constructor <;> dsimp only at * <;> omega
      · rw [sub_zero]; exact h j y

/-- **The way that a charge came by is open.** -/
theorem back_open {B : ℕ} {p : Site X} (h : InRange B p.2) (a : Way) : Open d B (JointStep.flip a) (go d a p) := by
  unfold Open; rw [ahead_back]
  have := abs_le.1 (ahead_bound d h a)
  omega

omit [DecidableEq X] in
/-- **Gauss leaves a way open.** All six ways are shut only if `6B` units go in. So a charge in a world without a large charge at its place always has a way. -/
theorem some_open [Fintype X] {B : ℕ} {p : Site X} (h : InRange B p.2) (g : -(6 * B : ℤ) < WholeRate.out d p.2 p.1) : ∃ a, Open d B a p := by
  by_contra no
  push Not at no
  have e (a : Way) : ahead d a p = -(B : ℤ) := le_antisymm (not_lt.1 (no a)) (abs_le.1 (ahead_bound d h a)).1
  rw [← ahead_sum, sum_congr rfl fun a _ => e a] at g
  simp at g

/-! ## Straight on, and back where there is no unit -/

/-- **One hop in each tick.** The charge goes on, and turns if the way on is shut. -/
def turn (B : ℕ) (s : Charge X) : Charge X := (go d s.2 s.1, if Open d B s.2 (go d s.2 s.1) then s.2 else JointStep.flip s.2)

/-- The states of the finite world: all numbers fit, and the way is open. -/
def world (B : ℕ) : Set (Charge X) := {s | InRange B s.1.2 ∧ Open d B s.2 s.1}

theorem turn_stays {B : ℕ} {s : Charge X} (h : s ∈ world d B) : turn d B s ∈ world d B := by
  refine ⟨(go_within d h.1 _).2 h.2, ?_⟩
  unfold turn; dsimp only
  split_ifs with k
  · exact k
  · exact back_open d h.1 _

/-- **It merges nothing.** -/
theorem turn_inj {B : ℕ} : Set.InjOn (turn d B) (world d B) := by
  have key : ∀ s ∈ world d B, ∀ t ∈ world d B, Open d B s.2 (go d s.2 s.1) → ¬Open d B t.2 (go d t.2 t.1) → turn d B s ≠ turn d B t := by
    intro s hs t _ os ot e
    have e1 : go d s.2 s.1 = go d t.2 t.1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [turn, os, ot, ite_true, ite_false] at e2
    have := back_open d hs.1 s.2
    rw [e2, JointStep.flip_flip, ← e2, e1] at this
    exact ot this
  intro s hs t ht e
  have e1 : go d s.2 s.1 = go d t.2 t.1 := congrArg Prod.fst e
  have w : s.2 = t.2 := by
    by_cases os : Open d B s.2 (go d s.2 s.1) <;> by_cases ot : Open d B t.2 (go d t.2 t.1)
    · have := congrArg Prod.snd e; simpa only [turn, os, ot, ite_true] using this
    · exact absurd e (key s hs t ht os ot)
    · exact absurd e.symm (key t ht s hs ot os)
    · have := congrArg Prod.snd e
      simp only [turn, os, ot, ite_false] at this
      rw [← JointStep.flip_flip s.2, this, JointStep.flip_flip]
  refine Prod.ext ?_ w
  rw [only_six d s.2 _ s.1 rfl, e1, w]; exact (only_six d t.2 _ t.1 rfl).symm

/-- It keeps Gauss in whole numbers. -/
theorem turn_law (B : ℕ) (s : Charge X) (y : X) : (WholeRate.out d (turn d B s).1.2 y - if y = (turn d B s).1.1 then 1 else 0) = WholeRate.out d s.1.2 y - if y = s.1.1 then 1 else 0 := by
  change (WholeRate.out d (writes d s.2 s.1.1 s.1.2) y - if y = s.1.1 + hop d s.2 then 1 else 0) = _
  rw [writes_gauss]; ring

section finite
variable [Fintype X]

omit [AddCommGroup X] [DecidableEq X] in
theorem within_load {B : ℕ} {s : Charge X} (h : InRange B s.1.2) : load s ≤ 3 * Fintype.card X * (B : ℝ) ^ 2 := by
  have one (j : Fin 3) (x : X) : (s.1.2 j x : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast h j x) 2
  calc load s ≤ ∑ _j : Fin 3, ∑ _x : X, (B : ℝ) ^ 2 := sum_le_sum fun j _ => sum_le_sum fun x _ => one j x
    _ = _ := by simp; ring

omit [DecidableEq X] in
theorem world_finite (B : ℕ) : (world d B).Finite := (load_finite _).subset fun _ h => within_load h.1

/-- **Each history comes back**, exactly, and its price has a top. -/
theorem turn_returns {B : ℕ} {s : Charge X} (h : s ∈ world d B) : (∃ n > 0, (turn d B)^[n] s = s) ∧ ∀ n, load ((turn d B)^[n] s) ≤ 3 * Fintype.card X * (B : ℝ) ^ 2 := by
  have stay (n : ℕ) : (turn d B)^[n] s ∈ world d B := by
    induction n with
    | zero => exact h
    | succ n ih => rw [Function.iterate_succ_apply']; exact turn_stays d ih
  refine ⟨?_, fun n => within_load (stay n).1⟩
  have : Finite (world d B) := (world_finite d B).to_subtype
  let f : world d B → world d B := fun t => ⟨turn d B t.1, turn_stays d t.2⟩
  obtain ⟨n, hn, e⟩ := Distinguishability.returns f (fun a b k => Subtype.ext (turn_inj d a.2 b.2 (congrArg Subtype.val k))) ⟨s, h⟩
  refine ⟨n, hn, ?_⟩
  have it (n : ℕ) : (f^[n] ⟨s, h⟩).1 = (turn d B)^[n] s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  rw [← it, e]

omit [AddCommGroup X] [DecidableEq X] in
theorem net_within {B : ℕ} {s : Charge X} (h : InRange B s.1.2) (j : Fin 3) : |net s j| ≤ Fintype.card X * B := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => h j x).trans (by simp))

/-- **The field turns the charge round.** In a closed world a charge can not go on for ever. -/
theorem must_turn {B : ℕ} {s : Charge X} (h : s ∈ world d B) : ∃ n, ((turn d B)^[n] s).2 ≠ s.2 := by
  by_contra no
  push Not at no
  have same (n : ℕ) : (turn d B)^[n] s = (straight d)^[n] s := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have w := no (n + 1)
      rw [Function.iterate_succ_apply'] at w ⊢
      rw [Function.iterate_succ_apply', ← ih]
      refine Prod.ext rfl ?_
      rw [w]; exact (no n).symm
  have stay (n : ℕ) : (turn d B)^[n] s ∈ world d B := by
    induction n with
    | zero => exact h
    | succ n ih => rw [Function.iterate_succ_apply']; exact turn_stays d ih
  obtain ⟨n, hn⟩ : ∃ n : ℕ, |net s s.2.1| + Fintype.card X * B < n := ⟨(|net s s.2.1| + Fintype.card X * B).toNat + 1, by push_cast; linarith [Int.self_le_toNat (|net s s.2.1| + Fintype.card X * B)]⟩
  have b := net_within (stay n).1 s.2.1
  rw [same, (straight_net d s n).2] at b
  have a1 := abs_le.1 b
  have a2 := neg_abs_le (net s s.2.1)
  have a3 := le_abs_self (net s s.2.1)
  split_ifs at a1 <;> omega

/-! ## No bound is seen in a short time -/

omit [AddCommGroup X] [DecidableEq X] in
theorem has_size (p : Site X) : ∃ M : ℕ, InRange M p.2 := by
  refine ⟨(bill p.2).toNat, fun j x => ?_⟩
  have a : |p.2 j x| ≤ p.2 j x ^ 2 := by rw [← sq_abs]; exact Int.le_self_sq _
  have b : p.2 j x ^ 2 ≤ bill p.2 := (single_le_sum (f := fun x => p.2 j x ^ 2) (fun x _ => sq_nonneg _) (mem_univ x)).trans (single_le_sum (f := fun j => ∑ x, p.2 j x ^ 2) (fun j _ => sum_nonneg fun x _ => sq_nonneg _) (mem_univ j))
  exact (a.trans b).trans (Int.self_le_toNat _)
end finite

theorem go_size {M : ℕ} {p : Site X} (h : InRange M p.2) (a : Way) : InRange (M + 1) (go d a p).2 := by
  have h' : InRange (M + 1) p.2 := fun j x => (h j x).trans (by push_cast; omega)
  refine (go_within d h' a).2 ?_
  have := abs_le.1 (ahead_bound d h a)
  unfold Open; push_cast; omega

omit [DecidableEq X] in
theorem all_open {M B : ℕ} (hB : M < B) {p : Site X} (h : InRange M p.2) (a : Way) : Open d B a p := by
  have := abs_le.1 (ahead_bound d h a)
  unfold Open; omega

/-- **For each start and each time the finite world and the one without a bound agree**, if the bound is above the size of the start and the number of ticks. -/
theorem agrees {M B n : ℕ} (hB : M + n < B) {s : Charge X} (h : InRange M s.1.2) : ∀ k ≤ n, (turn d B)^[k] s = (straight d)^[k] s ∧ InRange (M + k) ((straight d)^[k] s).1.2 := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨rfl, h⟩
  | succ k ih =>
    intro hk
    obtain ⟨e, w⟩ := ih (by omega)
    have w' := go_size d w ((straight d)^[k] s).2
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e]
    refine ⟨Prod.ext rfl ?_, w'⟩
    simp only [turn, straight]
    exact ite_eq_left (all_open d (by omega) w' _)

/-! ## A coin on the ways that are open -/

/-- A coin for each state of the links, on the open ways only, that keeps the norm there. -/
structure OpenCoin (B : ℕ) where
  /-- its entries -/
  at' : Site X → Matrix Way Way ℂ
  /-- it leads to open ways only -/
  opens : ∀ p a c, at' p a c ≠ 0 → Open d B a p
  /-- it keeps all angles on the open ways -/
  keeps : ∀ p a c, Open d B a p → Open d B c p → ∑ b, star (at' p b a) * at' p b c = if a = c then 1 else 0

/-- One tick: the coin and the hop, and any phase of the state after it. -/
def tickOpen {B : ℕ} (C : OpenCoin d B) (θ ψ : Charge X → ℂ) : Charge X → ℂ := tickAt d C.at' θ ψ

theorem tickOpen_eq {B : ℕ} (C : OpenCoin d B) (θ ψ : Charge X → ℂ) (t : Charge X) : tickOpen d C θ ψ t = θ t * ∑ c, C.at' (go d t.2 t.1) (JointStep.flip t.2) c * ψ (go d t.2 t.1, c) := tickAt_eq d _ _ _ _

/-- **The states of the finite world are closed.** -/
theorem tick_stays {B : ℕ} (C : OpenCoin d B) (θ : Charge X → ℂ) {ψ : Charge X → ℂ} (h : ∀ s, ψ s ≠ 0 → s ∈ world d B) (t : Charge X) (ht : tickOpen d C θ ψ t ≠ 0) : t ∈ world d B := by
  rw [tickOpen_eq] at ht
  obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul ht)
  have w := (h _ (right_ne_zero_of_mul hc)).1
  have o := C.opens _ _ _ (left_ne_zero_of_mul hc)
  have e : go d (JointStep.flip t.2) (go d t.2 t.1) = t.1 := go_back d t.2 t.1
  have a := (go_within d w (JointStep.flip t.2)).2 o
  have b := back_open d w (JointStep.flip t.2)
  rw [e] at a b; rw [JointStep.flip_flip] at b
  exact ⟨a, b⟩

/-- **It keeps the norm**, with one hop in each tick. -/
theorem tick_norm [Fintype X] {B : ℕ} (C : OpenCoin d B) {θ : Charge X → ℂ} (hθ : ∀ s, ‖θ s‖ = 1) {ψ : Charge X → ℂ} (h : ∀ s, ψ s ≠ 0 → s ∈ world d B) :
    ∑ t ∈ (world_finite d B).toFinset, ‖tickOpen d C θ ψ t‖ ^ 2 = ∑ s ∈ (world_finite d B).toFinset, ‖ψ s‖ ^ 2 := by
  -- the state after the coin
  let φ : Charge X → ℂ := fun s => ∑ c, C.at' s.1 s.2 c * ψ (s.1, c)
  let W := (world_finite d B).toFinset
  have mem (s : Charge X) : s ∈ W ↔ s ∈ world d B := (world_finite d B).mem_toFinset
  have hop' : ∑ t ∈ W, ‖tickOpen d C θ ψ t‖ ^ 2 = ∑ s ∈ W, ‖φ s‖ ^ 2 := by
    refine sum_nbij' (bounce d) (bounce d) (fun t ht => ?_) (fun t ht => ?_) (fun t _ => bounce_returns d t) (fun t _ => bounce_returns d t) (fun t _ => ?_)
    · rw [mem] at ht ⊢; exact ⟨(go_within d ht.1 _).2 ht.2, back_open d ht.1 _⟩
    · rw [mem] at ht ⊢; exact ⟨(go_within d ht.1 _).2 ht.2, back_open d ht.1 _⟩
    · rw [tickOpen_eq, norm_mul, hθ, one_mul]; rfl
  rw [hop']
  -- sort by the site
  let P := W.image Prod.fst
  have split (f : Charge X → ℝ) (hf : ∀ s, f s ≠ 0 → InRange B s.1.2 → s ∈ W) : ∑ s ∈ W, f s = ∑ p ∈ P, ∑ a, f (p, a) := by
    rw [← sum_product' (f := fun p a => f (p, a))]
    refine sum_subset (fun s hs => mem_product.2 ⟨mem_image_of_mem _ hs, mem_univ _⟩) fun s hs ns => ?_
    by_contra k
    obtain ⟨t, ht, e⟩ := mem_image.1 (mem_product.1 hs).1
    exact ns (hf s k (by rw [← e]; exact ((mem t).1 ht).1))
  have s1 := split (fun s => ‖φ s‖ ^ 2) fun s hs w => by
    have : φ s ≠ 0 := fun z => hs (by simp only [z, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow])
    obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero this
    exact (mem s).2 ⟨w, C.opens _ _ _ (left_ne_zero_of_mul hc)⟩
  have s2 := split (fun s => ‖ψ s‖ ^ 2) fun s hs _ => (mem s).2 (h s fun z => hs (by simp only [z, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]))
  rw [s1, s2]
  · refine sum_congr rfl fun p _ => ?_
    have cast : ((∑ a, ‖φ (p, a)‖ ^ 2 : ℝ) : ℂ) = ((∑ a, ‖ψ (p, a)‖ ^ 2 : ℝ) : ℂ) := by
      have sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_sum, Complex.ofReal_sum]
      simp only [sq, φ, star_sum, star_mul', sum_mul_sum]
      calc ∑ b, ∑ a, ∑ c, star (C.at' p b a) * star (ψ (p, a)) * (C.at' p b c * ψ (p, c))
          = ∑ a, ∑ c, (star (ψ (p, a)) * ψ (p, c)) * ∑ b, star (C.at' p b a) * C.at' p b c := by
            rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
            rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
            rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
        _ = ∑ a, ∑ c, if a = c then star (ψ (p, a)) * ψ (p, c) else 0 := by
            refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
            by_cases ha : ψ (p, a) = 0
            · simp [ha]
            by_cases hc : ψ (p, c) = 0
            · simp [hc]
            rw [C.keeps p a c (h _ ha).2 (h _ hc).2]; split_ifs <;> simp
        _ = _ := by simp
    exact_mod_cast cast

/-- **All open ways alike**: the reflection at the uniform state of the open ways. -/
def openGrover (B : ℕ) : OpenCoin d B where
  at' p a c := if Open d B a p ∧ Open d B c p then 2 / ((univ.filter fun b => Open d B b p).card : ℂ) - (if a = c then 1 else 0) else 0
  opens p a c h := by
    by_contra k; exact h (by simp [k])
  keeps p a c ha hc := by
    set O := univ.filter fun b => Open d B b p with hO
    have k0 : (O.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero_of_mem (mem_filter.2 ⟨mem_univ a, ha⟩))
    set K : ℂ := 2 / (O.card : ℂ) with hK
    have real : star K = K := by rw [hK, star_div₀, star_natCast, star_ofNat]
    have mb (e : Way) (he : Open d B e p) : e ∈ O := mem_filter.2 ⟨mem_univ e, he⟩
    have each (b : Way) : star (if Open d B b p ∧ Open d B a p then K - (if b = a then 1 else 0) else 0) * (if Open d B b p ∧ Open d B c p then K - (if b = c then 1 else 0) else 0) =
        if b ∈ O then (K - (if b = a then 1 else 0)) * (K - (if b = c then 1 else 0)) else 0 := by
      by_cases hb : Open d B b p
      · have o1 : Open d B b p ∧ Open d B a p := ⟨hb, ha⟩
        have o2 : Open d B b p ∧ Open d B c p := ⟨hb, hc⟩
        rw [ite_eq_left o1, ite_eq_left o2, ite_eq_left (mb b hb), star_sub, real]
        congr 2; split_ifs <;> simp
      · have o1 : ¬(Open d B b p ∧ Open d B a p) := fun h => hb h.1
        have o2 : ¬b ∈ O := fun h => hb (mem_filter.1 h).2
        rw [ite_eq_right o1, ite_eq_right o2, star_zero, zero_mul]
    rw [sum_congr rfl fun b _ => each b, ← sum_filter, filter_mem_eq_inter, univ_inter]
    have e (b : Way) : (K - (if b = a then 1 else 0)) * (K - (if b = c then 1 else 0)) = K * K - (if b = c then K else 0) - (if b = a then K else 0) + if b = a then (if a = c then 1 else 0) else 0 := by
      by_cases x : b = a
      · subst x
        by_cases y : b = c
        · simp only [y, ite_true]; ring
        · simp only [y, ite_true, ite_false]; ring
      · by_cases y : b = c
        · subst y; simp only [x, ite_true, ite_false]; ring
        · simp only [x, y, ite_false]; ring
    rw [sum_congr rfl fun b _ => e b, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, sum_ite_eq', sum_ite_eq', sum_ite_eq', ite_eq_left (mb a ha), ite_eq_left (mb a ha), ite_eq_left (mb c hc), nsmul_eq_mul]
    have : (O.card : ℂ) * K = 2 := by rw [hK]; field_simp
    linear_combination K * this

omit [DecidableEq X] in
/-- **With all ways open it is `grover`.** -/
theorem openGrover_full {B : ℕ} {p : Site X} (h : ∀ a, Open d B a p) : (openGrover d B).at' p = grover := by
  ext a c
  have : (univ.filter fun b => Open d B b p) = univ := filter_true_of_mem fun b _ => h b
  have six : (univ : Finset Way).card = 6 := by decide
  simp only [openGrover, h, and_self, ite_true, grover]
  norm_num

/-- **A finite coin that is `G` where all ways are open gives the same amplitude as `G` with no bound**, for each start of finite size and each time, if the bound is large enough. -/
theorem agrees_amplitude {M B n : ℕ} (hB : M + n < B) (C : OpenCoin d B) (G : Matrix Way Way ℂ) (full : ∀ p, (∀ a, Open d B a p) → C.at' p = G) (θ : Charge X → ℂ) {ψ : Charge X → ℂ} (h : ∀ s, ψ s ≠ 0 → InRange M s.1.2) :
    ∀ k ≤ n, (tickOpen d C θ)^[k] ψ = (tick d G θ)^[k] ψ ∧ ∀ s, (tick d G θ)^[k] ψ s ≠ 0 → InRange (M + k) s.1.2 := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨rfl, h⟩
  | succ k ih =>
    intro hk
    obtain ⟨e, w⟩ := ih (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e]
    set φ := (tick d G θ)^[k] ψ
    constructor
    · funext t
      simp only [tickOpen_eq, tick, tickAt_eq]
      congr 1
      refine sum_congr rfl fun c _ => ?_
      by_cases z : φ (go d t.2 t.1, c) = 0
      · rw [z, mul_zero, mul_zero]
      · rw [full _ fun a => all_open d (by omega) (w _ z) a]
    · intro t ht
      rw [tick, tickAt_eq] at ht
      obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul ht)
      have := go_size d (w _ (right_ne_zero_of_mul hc)) (JointStep.flip t.2)
      rwa [go_back d t.2 t.1] at this

/-! ## What has to give -/

/-- **A coin that does not read the links leaves each range**, if it is not the bounce. So a finite store, Gauss in whole numbers, a hop in each tick and the same coin at each state can not all hold. -/
theorem blind_leaves [Fintype X] {u e o : ℂ} (moves : ¬(u = e ∧ e = o)) (B : ℕ) (S : Set (Charge X)) (some : S.Nonempty) (within : ∀ s ∈ S, InRange B s.1.2) (closed : ∀ s ∈ S, ∀ t, Next d (PortCoin.coin u e o) s t → t ∈ S) : False :=
  no_finite_range d moves S some closed ((load_finite _).subset fun s hs => within_load (within s hs))

/-- **No finite set of states admits all six ways at each of its states.** Whole numbers and Gauss are in `go`. -/
theorem not_all_ways [Fintype X] (B : ℕ) (S : Set (Site X)) (some : S.Nonempty) (within : ∀ p ∈ S, InRange B p.2) : ∃ p ∈ S, ∃ a, go d a p ∉ S := by
  by_contra no
  push Not at no
  obtain ⟨p, hp⟩ := some
  have stay (n : ℕ) : ((straight d)^[n] (p, (0, true))).1 ∈ S := by
    induction n with
    | zero => exact hp
    | succ n ih => rw [Function.iterate_succ_apply']; exact no _ ih _
  have b (n : ℕ) := net_within (s := (straight d)^[n] (p, (0, true))) (within _ (stay n)) 0
  let s : Charge X := (p, (0, true))
  let n : ℕ := (|net s 0| + Fintype.card X * B).toNat + 1
  have hn : |net s 0| + Fintype.card X * B < n := by have := Int.self_le_toNat (|net s 0| + Fintype.card X * B); push_cast [n]; omega
  have k := b n
  rw [show (p, ((0 : Fin 3), true)) = s from rfl, (straight_net d s n).2] at k
  have a1 := abs_le.1 k
  have a2 := neg_abs_le (net s 0)
  have a3 := le_abs_self (net s 0)
  simp only [s, ite_true] at a1 a2 a3 hn
  omega

/-! ## Two opposite charges that both move -/

/-- The links with all signs changed: how the opposite charge reads them. -/
def mirror (p : Site X) : Site X := (p.1, fun j x => -p.2 j x)

/-- Both charges hop in one tick: the first by `a`, the opposite one by `b`. -/
def both (a b : Way) (s : X × X × (Fin 3 → X → ℤ)) : X × X × (Fin 3 → X → ℤ) :=
  let p := go d a (s.1, s.2.2)
  let r := mirror (go d b (mirror (s.2.1, p.2)))
  (p.1, r.1, r.2)

omit [AddCommGroup X] [DecidableEq X] in
theorem mirror_mirror (p : Site X) : mirror (mirror p) = p := by simp [mirror]

/-- The two hops do not disturb each other, also on one link. -/
theorem both_apart (a b : Way) (s : X × X × (Fin 3 → X → ℤ)) : both d a b s = (let r := mirror (go d b (mirror (s.2.1, s.2.2))); let p := go d a (s.1, r.2); (p.1, r.1, p.2)) := by
  obtain ⟨x, y, n⟩ := s
  obtain ⟨i, u⟩ := a
  obtain ⟨j, v⟩ := b
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext l z
  cases u <;> cases v <;> simp only [both, go, mirror, writes, WholeRate.carry, Bool.false_eq_true, ite_false, ite_true] <;> abel

/-- **The step back** has the two ways turned. So the allowed pairs of ways, those whose result fits, come in pairs, there and back, and the pair of charges can hop in each tick on finite links with no loss. -/
theorem both_back (a b : Way) (s : X × X × (Fin 3 → X → ℤ)) : both d (JointStep.flip a) (JointStep.flip b) (both d a b s) = s := by
  obtain ⟨x, y, n⟩ := s
  rw [both_apart d (JointStep.flip a) (JointStep.flip b)]
  simp only [both]
  have e1 (r : Site X) : ((mirror r).1, (mirror r).2) = mirror r := rfl
  rw [e1, mirror_mirror, go_back d b, mirror_mirror]
  have k : go d (JointStep.flip a) (go d a (x, n)) = (x, n) := go_back d a (x, n)
  exact Prod.ext (congrArg Prod.fst k :) (Prod.ext rfl (congrArg Prod.snd k :))

/-- **The smallest case**: one place, room for one unit. The number of the link swings `0, -1, 0, 1, 0` and the charge turns twice. A world with no room does not move it. -/
theorem smallest : let d : Fin 3 → ZMod 1 := fun _ => 0; let s : Charge (ZMod 1) := ((0, 0), (0, true))
    s ∈ world d 1 ∧ (List.range 5).map (fun n => ((turn d 1)^[n] s).1.2 0 0) = [0, -1, 0, 1, 0] ∧ (turn d 1)^[4] s = s ∧ world d 0 = ∅ := by
  refine ⟨⟨fun j x => by simp, by decide⟩, by decide, by decide, ?_⟩
  ext ⟨p, a⟩
  simp only [world, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h k
  have := abs_le.1 (ahead_bound (fun _ => (0 : ZMod 1)) h a)
  unfold Open at k; push_cast at this k; omega

end E8Action.FiniteWorld
