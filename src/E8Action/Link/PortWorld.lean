import E8Action.Link.PortCoin
import E8Action.Link.PortRegister
import PersistenceMechanics.Growth
import PersistenceMechanics.Distinguishability

/-!
# One charge and its links, with no top on a link

**This is a model beside the native machine.** Its states are a place, a way and a whole number on each link. No module puts them on the slots of `E8Action.Machine`. What is shown here holds for the model.

**1. What is the state of one charge and its links?**

| Part | Kind | Finite? |
| --- | --- | --- |
| Place in a closed world | Address | Yes |
| Way | Six levels, or six dimensions | Yes |
| Number on a link | A whole number | **No.** For each budget yes (`load_finite`) |
| Phase of a link | An angle | No, but compact. It is the partner of the number and not a second store |
| Amplitude | Complex numbers with the norm one | No. Compact only if the numbers above are finitely many |

**2. A closed world can grow and not spread** (`straight_grows`). Let a charge go straight on in a closed world. Each lap takes one unit off each link of its ring. `straightWorld`: this rule obeys the three requirements of PM: each budget holds finitely many states, nothing merges, each state is reached. `straight_law`: Gauss is exact. **The cost goes past each bound, with finitely many places.** This is the second form of `PersistenceMechanics.Growth.repeat_or_grow`.
* `net_go`, `net_loop`: the sum of the units along an axis changes only by hops. The squares do not change it. So the price of the squares can not bring it back.
* `no_finite_code`: no finite set of contents holds this history. So a list of the ways to grow that asks for finitely many contents at an address does not cover it (`E8Transitions.WaysToGrow`).
* `range_leaks`: this is not special to the straight coin. For each coin, and with any phases of a price, no range of the numbers with one top for all links is kept by the joint step. (Two states of the bounce are closed, `PortPrice.bounce_range`.)
* `governor_reads_norm`: the amplitude has the norm one all the time, and its numbers grow by one in each tick. So a Governor that is read as the norm does not bound the links. `ShortestWave.all_held` and `squares_held` are for the field alone and say nothing here.

**3. What would close it.**
* A cost that is kept. Then finitely many states are left (`load_finite`) and the world comes back. The joint step alone does not keep the cost, and with the price a tick is a product of phases, which keeps a phase and not a cost.
* Numbers that count up to `N` only. `cut_goes`: this goes with the rule for **each** `N`, and Gauss then holds up to multiples of `N`. `cut_returns`: then the world comes back. Nothing here chooses an `N`, and `WholeRate` has none.
* `PersistenceMechanics.CoherentRecord.comes_near`, `readings_bounded`: with finitely many dimensions, compact is enough. The state comes back as near as one wants, and each continuous reading is bounded. With whole numbers without a bound this fails.

**Not covered here.** The price. `PortPrice` has it: the straight coin grows with each price, and for the other coins a finite range is out and a bounded mean is open.

**Premises.** Those of `E8Action.PortRegister`.
-/

noncomputable section
open Finset Filter Topology Matrix
namespace E8Action.PortWorld
open JointStep PortCoin PortRegister PersistenceMechanics

/-! ## A closed world that grows and does not spread -/

section closed
variable {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] (d : Fin 3 → X)

/-- The state of a charge and all links: place, numbers, way. -/
abbrev Charge (X : Type*) := (X × (Fin 3 → X → ℤ)) × Way

/-- Always the same way. -/
def straight (s : Charge X) : Charge X := (go d s.2 s.1, s.2)

/-- The same state for `JointStep`, with nothing else at the node. -/
def bare : Charge X ≃ All X Unit := (Equiv.refl _).prodCongr (Equiv.prodPUnit Way).symm

/-- There and back: `JointStep.swap`, with nothing else at the node. -/
def bounce (s : Charge X) : Charge X := bare.symm (swap d (bare s))

/-- The square of all numbers on the links. The price of `WholeRate` is `q/2` times this. -/
def load (s : Charge X) : ℝ := ∑ j, ∑ x, (s.1.2 j x : ℝ) ^ 2

omit [AddCommGroup X] [DecidableEq X] in
/-- **Each budget holds finitely many states** of a closed world. -/
theorem load_finite (c : ℝ) : {s : Charge X | load s ≤ c}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_ge c
  have f : {m : Fin 3 → X → ℤ | ∀ j x, m j x ∈ Set.Icc (-(N : ℤ)) N}.Finite := by
    have := Set.Finite.pi (ι := Fin 3) (t := fun _ => {m : X → ℤ | ∀ x, m x ∈ Set.Icc (-(N : ℤ)) N}) fun _ => by
      have := Set.Finite.pi (ι := X) (t := fun _ => Set.Icc (-(N : ℤ)) N) fun _ => Set.finite_Icc _ _
      exact this.subset fun m hm x _ => hm x
    exact this.subset fun m hm j _ => hm j
  refine ((Set.finite_univ.prod f).prod Set.finite_univ).subset fun s hs => ⟨⟨trivial, fun j x => ?_⟩, trivial⟩
  have a : (s.1.2 j x : ℝ) ^ 2 ≤ N := by
    refine le_trans ?_ (le_trans hs hN)
    exact (single_le_sum (f := fun x => (s.1.2 j x : ℝ) ^ 2) (fun x _ => sq_nonneg _) (mem_univ x)).trans
      (single_le_sum (f := fun j => ∑ x, (s.1.2 j x : ℝ) ^ 2) (fun j _ => sum_nonneg fun x _ => sq_nonneg _) (mem_univ j))
  have b : (s.1.2 j x) ^ 2 ≤ (N : ℤ) := by exact_mod_cast a
  constructor <;> nlinarith [sq_nonneg (s.1.2 j x - 1), sq_nonneg (s.1.2 j x + 1), Int.le_self_sq (s.1.2 j x), Int.le_self_sq (-(s.1.2 j x))]

omit [Fintype X] in
theorem go_back (a : Way) (s : X × (Fin 3 → X → ℤ)) : go d (JointStep.flip a) (go d a s) = s := (only_six d a (go d a s) s rfl).symm

omit [Fintype X] in
theorem straight_bijective : Function.Bijective (straight d (X := X)) :=
  Function.bijective_iff_has_inverse.2 ⟨fun s => (go d (JointStep.flip s.2) s.1, s.2), fun s => by simp only [straight, go_back], fun s => Prod.ext (met d s.2 s.1) rfl⟩

/-- **The charge that goes straight on obeys the three requirements of PM.** -/
def straightWorld : Requirements.PMRequirements (Charge X) := ⟨straight d, load, load_finite, (straight_bijective d).1, (straight_bijective d).2⟩

/-- All units along one axis. -/
def net (s : Charge X) (j : Fin 3) : ℤ := ∑ x, s.1.2 j x

/-- **A hop changes the sum of all units on its axis by one**, for each rule. -/
theorem net_go (a : Way) (s : X × (Fin 3 → X → ℤ)) (j : Fin 3) : ∑ x, (go d a s).2 j x = ∑ x, s.2 j x - if j = a.1 then (if a.2 then 1 else -1) else 0 := by
  obtain ⟨i, b⟩ := a
  by_cases h : j = i <;> cases b <;> simp [go, writes, WholeRate.carry, h, sum_sub_distrib, sum_add_distrib]

/-- **A square changes no such sum.** So the price of the squares can not bring it back. -/
theorem net_loop (i j l : Fin 3) (x : X) (m : ℤ) (n : Fin 3 → X → ℤ) : ∑ y, WholeRate.loop d i j x m n l y = ∑ y, n l y := by
  have one (k : Fin 3) (z : X) : ∑ y, (if l = k ∧ y = z then (1 : ℤ) else 0) = if l = k then 1 else 0 := by
    by_cases h : l = k <;> simp [h]
  simp only [WholeRate.loop, sum_add_distrib, ← mul_sum, sum_sub_distrib, one]
  ring

theorem straight_net (s : Charge X) (n : ℕ) : ((straight d)^[n] s).2 = s.2 ∧ net ((straight d)^[n] s) s.2.1 = net s s.2.1 - n * if s.2.2 then 1 else -1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨ih.1, ?_⟩
    change ∑ x, (go d ((straight d)^[n] s).2 ((straight d)^[n] s).1).2 s.2.1 x = _
    rw [net_go, ih.1, ite_eq_left rfl]
    have := ih.2
    unfold net at this
    rw [this]; push_cast
    unfold net; ring

theorem straight_new (s : Charge X) {n : ℕ} (hn : 0 < n) : (straight d)^[n] s ≠ s := by
  intro h
  have := (straight_net d s n).2
  rw [h] at this
  split_ifs at this <;> omega

/-- **The cost of a closed world with finitely many places goes past each bound.** Nothing spreads: the charge goes round, and the numbers on its ring of links grow. -/
theorem straight_grows (s : Charge X) : Tendsto (fun n => load ((straight d)^[n] s)) atTop atTop :=
  (Growth.repeat_or_grow (straightWorld d) s).resolve_left fun ⟨_, hn, h⟩ => straight_new d s hn h

omit [Fintype X] in
/-- It obeys Gauss all the time. -/
theorem straight_law (s : Charge X) (n : ℕ) (y : X) : (WholeRate.out d ((straight d)^[n] s).1.2 y - if y = ((straight d)^[n] s).1.1 then 1 else 0) = WholeRate.out d s.1.2 y - if y = s.1.1 then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    set t := (straight d)^[n] s
    change (WholeRate.out d (writes d t.2 t.1.1 t.1.2) y - if y = t.1.1 + hop d t.2 then 1 else 0) = _
    rw [writes_gauss]; ring

/-- **No finite set of contents holds this history.** -/
theorem no_finite_code {A : Type*} [Finite A] (s : Charge X) (code : Charge X → A) : ∃ i j, i < j ∧ code ((straight d)^[i] s) = code ((straight d)^[j] s) ∧ (straight d)^[i] s ≠ (straight d)^[j] s := by
  obtain ⟨i, j, ne, h⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => code ((straight d)^[n] s)
  have far (i j : ℕ) (h : i < j) : (straight d)^[i] s ≠ (straight d)^[j] s := fun e => by
    refine straight_new d ((straight d)^[i] s) (Nat.sub_pos_of_lt h) ?_
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]; exact e.symm
  rcases lt_or_gt_of_ne ne with l | l
  · exact ⟨i, j, l, h, far i j l⟩
  · exact ⟨j, i, l, h.symm, far j i l⟩

omit [Fintype X] in
/-- **The other coin that does not mix comes back**, after two ticks. -/
theorem bounce_returns (s : Charge X) : bounce d (bounce d s) = s := by simp only [bounce, Equiv.apply_symm_apply, swap_swap, Equiv.symm_apply_apply]

/-! ### The amplitude -/

omit [Fintype X] in
/-- `straight` is the joint step with the coin `onward`, read from the end. -/
theorem onward_straight (ψ : All X Unit → ℂ) (n : ℕ) (s : Charge X) : (joint d (kroneckerMap (· * ·) onward (1 : Matrix Unit Unit ℂ)))^[n] ψ (s.1, (s.2, ())) = ψ (((straight d)^[n] s).1, (((straight d)^[n] s).2, ())) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', (three_ways d _).2.1, Function.iterate_succ_apply]
    exact ih (straight d s)

/-- **Norm one, Gauss exact, and the numbers grow without end.** So a Governor that reads the norm does not hold the links. -/
theorem governor_reads_norm (s : Charge X) (ψ : All X Unit → ℂ) (only : ∀ t, ψ t ≠ 0 → t = (s.1, (s.2, ()))) (n : ℕ) :
    weight ((joint d (kroneckerMap (· * ·) onward (1 : Matrix Unit Unit ℂ)))^[n] ψ) = weight ψ ∧
    ∀ t : Charge X, (joint d (kroneckerMap (· * ·) onward (1 : Matrix Unit Unit ℂ)))^[n] ψ (t.1, (t.2, ())) ≠ 0 → net t s.2.1 = net s s.2.1 + n * if s.2.2 then 1 else -1 := by
  constructor
  · induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', joint_norm, ih]
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul, (three_ways d ψ).2.2.1, one_kronecker_one]
  · intro t h
    rw [onward_straight] at h
    have e := only _ h
    have e1 : (straight d)^[n] t = s := Prod.ext (congrArg (fun r : All X Unit => r.1) e) (congrArg (fun r : All X Unit => r.2.1) e)
    have k := straight_net d t n
    rw [e1] at k
    rw [k.1, k.2]; ring

/-- All numbers on the links are in a range. -/
def InRange (B : ℕ) (m : Fin 3 → X → ℤ) : Prop := ∀ j x, |m j x| ≤ B

open scoped Classical in
/-- **No range of numbers is kept by the joint step**, for any coin that is not zero, and with any phases after it. So a cut at a fixed number is not a part of this rule. -/
theorem range_leaks {G : Matrix (Way × Unit) (Way × Unit) ℂ} (hG : G ≠ 0) (B : ℕ) (θ : All X Unit → ℂ) (hθ : ∀ s, θ s ≠ 0) :
    ∃ s t : All X Unit, InRange B s.1.2 ∧ ¬InRange B t.1.2 ∧ θ t * joint d G (fun r => if r = s then 1 else 0) t ≠ 0 := by
  obtain ⟨⟨b, ⟨⟩⟩, ⟨c, ⟨⟩⟩, h⟩ : ∃ b c, G b c ≠ 0 := by
    by_contra k; push Not at k; exact hG (by ext b c; exact k b c)
  let m : Fin 3 → X → ℤ := fun _ _ => if b.2 then -(B : ℤ) else B
  refine ⟨((0, m), (c, ())), swap d ((0, m), (b, ())), fun j x => ?_, fun k => ?_, mul_ne_zero (hθ _) ?_⟩
  · simp only [m]; split_ifs <;> simp
  · obtain ⟨i, u⟩ := b
    cases u
    · have := k i (0 - d i)
      simp [swap, writes, m] at this
      have := le_abs_self ((B : ℤ) + 1); omega
    · have := k i 0
      simp [swap, writes, m, WholeRate.carry] at this
      have := neg_le_abs (-(B : ℤ) - 1); omega
  · rw [joint, jointAt, swap_swap]
    change ∑ e, G (b, ()) e * (if (((0 : X), m), e) = ((0, m), (c, ())) then (1 : ℂ) else 0) ≠ 0
    rw [sum_eq_single (c, ()) (fun e _ h => by rw [ite_eq_right fun k => h (Prod.mk.inj k).2, mul_zero]) (by simp), ite_eq_left rfl, mul_one]
    exact h

/-! ### Numbers that count up to `N` only -/

/-- The straight rule with numbers that are read up to multiples of `N`. -/
def straightMod (N : ℕ) (s : (X × (Fin 3 → X → ZMod N)) × Way) : (X × (Fin 3 → X → ZMod N)) × Way :=
  ((s.1.1 + hop d s.2, fun i y => s.1.2 i y + if s.2.2 then (if i = s.2.1 ∧ y = s.1.1 then -1 else 0) else if i = s.2.1 ∧ y = s.1.1 - d s.2.1 then 1 else 0), s.2)

/-- Read the numbers up to multiples of `N`. -/
def cut (N : ℕ) (s : Charge X) : (X × (Fin 3 → X → ZMod N)) × Way := ((s.1.1, fun i y => (s.1.2 i y : ZMod N)), s.2)

omit [Fintype X] in
/-- **This cut goes with the rule**, for each `N`. -/
theorem cut_goes (N : ℕ) (s : Charge X) : cut N (straight d s) = straightMod d N (cut N s) := by
  obtain ⟨⟨x, m⟩, i, b⟩ := s
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext j y
  cases b <;> simp only [cut, straight, straightMod, go, writes, WholeRate.carry, ite_true, ite_false, Bool.false_eq_true] <;> by_cases h : j = i ∧ y = x <;> by_cases h' : j = i ∧ y = x - d i <;> (simp [h, h', sub_eq_add_neg]; try split_ifs) <;> simp

/-- **Then the world comes back.** -/
theorem cut_returns (N : ℕ) [NeZero N] (s : (X × (Fin 3 → X → ZMod N)) × Way) : ∃ n, 0 < n ∧ (straightMod d N)^[n] s = s := by
  refine Distinguishability.returns _ (fun s t h => ?_) s
  obtain ⟨⟨x, m⟩, a⟩ := s
  obtain ⟨⟨y, k⟩, b⟩ := t
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨h3, h4⟩ := Prod.mk.inj h1
  simp only at h2 h3 h4
  subst h2
  have := add_right_cancel h3
  subst this
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext i z
  exact add_right_cancel (congrFun (congrFun h4 i) z)

end closed

end E8Action.PortWorld
