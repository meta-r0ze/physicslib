import PMSubstrate.E8Values
import PMSubstrate.Sectors
import PMSubstrate.Channels
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Remaining premises as persistence statements

* **State identity** (`state_identity_card`). A transition preserves the defect when its internal
  configuration returns to the reference up to the defect's own invisible symmetry, the reversal of
  its boundary orientation (`Orientation.two_orientations`). Those configurations are the orbit of
  the reference under that involution: exactly two. Toll's valid count `2` and its `1/(32³·5)`
  are this orbit in the internal configuration space.
* **Causal cone** (`causal_cone_card`). In one spatial direction at speed one, the events reachable
  from an origin within one cycle, `{(t, x) : t < Δ, |x| ≤ t}`, number exactly `Δ²`. This is
  Margin's `Δ²`: the causal region of one cycle, not two independent clock labels.
* **Regulators lower counts** (`restriction_lowers`, `merging_lowers`). Governor restricts which
  transitions occur (a subset); Protocol coordinates them (identifying equivalent attempts, a
  merge). Neither can increase the number of transitions, so their net contribution is a
  reduction — the minus sign follows from what the two definitions do.
* **One bit per leg** (`leg_state_binary`). The substrate's local observation of a channel is
  gap-only (`Sectors.obs`): binary by construction, and both values occur in the forced 43-slot
  schedule. A leg carries what can be observed locally about its channel: one bit.
-/

namespace PMSubstrate.PersistencePremises
open Finset

/-! ## State identity -/

/-- The configurations indistinguishable from `r` under an involutive symmetry `ι` with no fixed
point at `r` are exactly two. -/
theorem state_identity_card {C : Type*} [DecidableEq C] (ι : C → C) (r : C) (hr : ι r ≠ r) :
    ({r, ι r} : Finset C).card = 2 := by
  rw [card_pair hr.symm]

/-- The internal configuration space of a vertex: three legs and an interaction direction.
Reversing the boundary orientation flips the lowest bit of the third leg. -/
def flipOrientation (c : Fin 32 × Fin 32 × Fin 32 × Fin 5) : Fin 32 × Fin 32 × Fin 32 × Fin 5 :=
  (c.1, c.2.1, ⟨if (c.2.2.1 : ℕ) % 2 = 0 then (c.2.2.1 : ℕ) + 1 else (c.2.2.1 : ℕ) - 1, by
    have := c.2.2.1.isLt; split_ifs <;> omega⟩, c.2.2.2)

theorem toll_identity :
    ({(0, 0, 0, 0), flipOrientation (0, 0, 0, 0)} : Finset (Fin 32 × Fin 32 × Fin 32 × Fin 5)).card = 2 ∧
      Fintype.card (Fin 32 × Fin 32 × Fin 32 × Fin 5) = 32 ^ 3 * 5 := by
  exact ⟨state_identity_card _ _ (by decide), by simp⟩

/-! ## Causal cone -/


/-- Number of positions reachable at tick `t` at speed one: `2t + 1`. -/
theorem slice_card (t : ℕ) : (Icc (-(t : ℤ)) t).card = 2 * t + 1 := by
  simp; omega

/-- **Margin's `Δ²` is the causal cone of one cycle.** -/
theorem causal_cone_card (Δ : ℕ) :
    ∑ t ∈ range Δ, (Icc (-(t : ℤ)) t).card = Δ ^ 2 := by
  induction Δ with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, slice_card]; ring

namespace CausalCones
section
set_option backward.isDefEq.respectTransparency false
open Finset

/-- Integer k-tuples, represented recursively (Z^0 has its single empty tuple). -/
@[reducible] def Coordinates : ℕ → Type
 | 0 => Unit
 | k+1 => ℤ × Coordinates k
@[reducible] instance coordinatesDecidableEq (k : ℕ) : DecidableEq (Coordinates k) := by
 induction k with
 | zero => exact inferInstanceAs (DecidableEq Unit)
 | succ k ih => exact inferInstanceAs (DecidableEq (ℤ × Coordinates k))

inductive Shape | diamond | box deriving DecidableEq

def radius : Shape → {k : ℕ} → Coordinates k → ℕ
 | _,0,_ => 0
 | .diamond,_+1,(x,xs) => x.natAbs + radius .diamond xs
 | .box,_+1,(x,xs) => max x.natAbs (radius .box xs)

def remainder : Shape → ℕ → ℤ → ℕ
 | .diamond,t,x => t-x.natAbs
 | .box,t,_ => t

/-- All integer tuples in the L1 or L-infinity ball of radius t. -/
def ball (s : Shape) : (k : ℕ) → ℕ → Finset (Coordinates k)
 | 0,_ => {()}
 | k+1,t => (Icc (-(t:ℤ)) t).biUnion fun x =>
     (ball s k (remainder s t x)).image (fun xs => (x,xs))

private theorem abs_bound (x : ℤ) (t : ℕ) :
    x ∈ Icc (-(t:ℤ)) t ↔ x.natAbs ≤ t := by
 simp only [mem_Icc]
 omega

theorem mem_ball (s : Shape) (k t : ℕ) (x : Coordinates k) :
    x ∈ ball s k t ↔ radius s x ≤ t := by
 induction k generalizing t with
 | zero => cases x; simp [ball,radius]
 | succ k ih =>
   rcases x with ⟨x,xs⟩
   simp only [ball,mem_biUnion,mem_image,Prod.mk.injEq]
   constructor
   · rintro ⟨y,hy,ys,hys,hx,heq⟩
     subst y
     subst ys
     have ha := (abs_bound x t).1 hy
     have hb := (ih _ xs).1 hys
     cases s <;> simp only [radius,remainder] at * <;> omega
   · intro h
     have ha : x.natAbs ≤ t := by cases s <;> simp only [radius] at h <;> omega
     refine ⟨x,(abs_bound x t).2 ha,xs,?_,rfl,rfl⟩
     apply (ih _ xs).2
     cases s <;> simp only [radius,remainder] at * <;> omega

/-- The finite event set t<n, radius(x)<=t, not an independent box of clock labels. -/
def cone (s : Shape) (k n : ℕ) : Finset (ℕ × Coordinates k) :=
 (range n).biUnion fun t => (ball s k t).image fun x => (t,x)

theorem mem_cone (s : Shape) (k n t : ℕ) (x : Coordinates k) :
    (t,x) ∈ cone s k n ↔ t<n ∧ radius s x ≤ t := by
 simp [cone,mem_ball]

private theorem disjoint_rows {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (rows : α → Finset β) :
    (s : Set α).PairwiseDisjoint (fun x => (rows x).image fun y => (x,y)) := by
 intro x hx y hy hxy
 apply disjoint_left.2
 rintro z hz hz'
 simp only [mem_image] at hz hz'
 rcases hz with ⟨a,_,rfl⟩
 rcases hz' with ⟨b,_,hb⟩
 exact hxy (congrArg Prod.fst hb).symm

theorem ball_succ_card (s : Shape) (k t : ℕ) :
    (ball s (k+1) t).card = ∑ x ∈ Icc (-(t:ℤ)) t, (ball s k (remainder s t x)).card := by
 rw [ball,card_biUnion (disjoint_rows _ _)]
 apply sum_congr rfl
 intro x _
 exact card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)

theorem cone_card (s : Shape) (k n : ℕ) :
    (cone s k n).card = ∑ t ∈ range n, (ball s k t).card := by
 rw [cone,card_biUnion (disjoint_rows _ _)]
 apply sum_congr rfl
 intro t _
 exact card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)

theorem ball_zero_card (s : Shape) (t : ℕ) : (ball s 0 t).card=1 := rfl

theorem ball_one_card (s : Shape) (t : ℕ) : (ball s 1 t).card=2*t+1 := by
 calc
  _ = ∑ x ∈ Icc (-(t:ℤ)) t, (ball s 0 (remainder s t x)).card := ball_succ_card s 0 t
  _ = ∑ _x ∈ Icc (-(t:ℤ)) t, 1 := by
    apply sum_congr rfl
    intro x hx
    exact ball_zero_card s _
  _ = 2*t+1 := by simp only [sum_const,smul_eq_mul,mul_one]; exact slice_card t

/-- Split an integer interval into zero and its two signed half-intervals. -/
private theorem sum_abs (t : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ Icc (-(t:ℤ)) t, f x.natAbs = f 0 + 2*∑ i ∈ range t, f (i+1) := by
 let pos := (range t).image (fun i => ((i+1:ℕ):ℤ))
 let neg := (range t).image (fun i => -((i+1:ℕ):ℤ))
 have split : Icc (-(t:ℤ)) t = {0} ∪ pos ∪ neg := by
   ext x
   simp only [mem_Icc,mem_union,mem_singleton,mem_image,mem_range,pos,neg]
   constructor
   · intro h
     by_cases hx : x=0
     · exact Or.inl (Or.inl hx)
     · by_cases hp : 0<x
       · exact Or.inl (Or.inr ⟨x.toNat-1,by omega,by omega⟩)
       · exact Or.inr ⟨(-x).toNat-1,by omega,by omega⟩
   · rintro ((rfl | ⟨i,hi,rfl⟩) | ⟨i,hi,rfl⟩) <;> omega
 have hp : Disjoint ({0}:Finset ℤ) pos := by
   simp [pos]; omega
 have hn : Disjoint ({0} ∪ pos) neg := by
   apply disjoint_left.2
   intro x hx hy
   simp only [mem_union,mem_singleton,mem_image,mem_range,pos,neg] at hx hy
   rcases hy with ⟨i,hi,rfl⟩
   rcases hx with h | ⟨j,hj,h⟩ <;> omega
 rw [split,sum_union hn,sum_union hp,sum_singleton]
 have pos_sum : ∑ x ∈ pos, f x.natAbs = ∑ i ∈ range t, f (i+1) := by
   dsimp only [pos]
   rw [sum_image (by intro a ha b hb h; dsimp only at h; omega)]
   simp only [Int.natAbs_natCast]
 have neg_sum : ∑ x ∈ neg, f x.natAbs = ∑ i ∈ range t, f (i+1) := by
   dsimp only [neg]
   rw [sum_image (by intro a ha b hb h; dsimp only at h; have : (a+1:ℤ)=(b+1:ℤ) := neg_injective h; omega)]
   simp only [Int.natAbs_neg,Int.natAbs_natCast]
 rw [pos_sum,neg_sum]
 simp only [Int.natAbs_zero]
 ring

theorem ball_box_two (t : ℕ) : (ball .box 2 t).card=(2*t+1)^2 := by
 calc
  _ = ∑ x ∈ Icc (-(t:ℤ)) t, (ball .box 1 (remainder .box t x)).card := ball_succ_card .box 1 t
  _ = ∑ _x ∈ Icc (-(t:ℤ)) t, (2*t+1) := by
    apply sum_congr rfl
    intro x hx
    exact ball_one_card .box t
  _ = _ := by rw [sum_const,slice_card]; simp only [smul_eq_mul]; ring

theorem ball_diamond_two (t : ℕ) : (ball .diamond 2 t).card=2*t^2+2*t+1 := by
 have rows : (ball .diamond 2 t).card = ∑ x ∈ Icc (-(t:ℤ)) t, (2*(t-x.natAbs)+1) := by
   rw [ball_succ_card]
   apply sum_congr rfl
   intro x hx
   exact ball_one_card .diamond _
 rw [rows,sum_abs t (fun j => 2*(t-j)+1)]
 have rev : (∑ i ∈ range t, (2*(t-(i+1))+1)) = t^2 := by
   have h := causal_cone_card t
   simp only [slice_card] at h
   rw [← h]
   calc
    _ = ∑ i ∈ range t, (2*(t-1-i)+1) := by
      apply sum_congr rfl
      intro i hi
      congr 1
      omega
    _ = _ := sum_range_reflect (fun i => 2*i+1) t
 rw [rev]
 simp only [Nat.sub_zero]
 ring

/-- Worldline and one-dimensional cone, for every period. -/
theorem cone_zero (s : Shape) (n : ℕ) : (cone s 0 n).card=n := by
 rw [cone_card]
 calc
  _ = ∑ _t ∈ range n, 1 := by
    apply sum_congr rfl
    intro t ht
    exact ball_zero_card s t
  _ = n := by simp

theorem cone_one (s : Shape) (n : ℕ) : (cone s 1 n).card=n^2 := by
 rw [cone_card]
 calc
  _ = ∑ t ∈ range n, (Icc (-(t:ℤ)) t).card := by
    apply sum_congr rfl
    intro t ht
    exact (ball_one_card s t).trans (slice_card t).symm
  _ = n^2 := causal_cone_card n

/-- Integer polynomial form avoids any truncated rational interpretation. -/
theorem cone_diamond_two_mul (n : ℕ) : 3*(cone .diamond 2 n).card=2*n^3+n := by
 have rows : (cone .diamond 2 n).card = ∑ t ∈ range n, (2*t^2+2*t+1) := by
   rw [cone_card]
   apply sum_congr rfl
   intro t ht
   exact ball_diamond_two t
 rw [rows]
 clear rows
 induction n with
 | zero => simp
 | succ n ih => rw [sum_range_succ]; nlinarith

theorem cone_box_two_mul (n : ℕ) : 3*(cone .box 2 n).card+n=4*n^3 := by
 have rows : (cone .box 2 n).card = ∑ t ∈ range n, (2*t+1)^2 := by
   rw [cone_card]
   apply sum_congr rfl
   intro t ht
   exact ball_box_two t
 rw [rows]
 clear rows
 induction n with
 | zero => simp
 | succ n ih => rw [sum_range_succ]; nlinarith

theorem cone_diamond_two (n : ℕ) : (cone .diamond 2 n).card=(2*n^3+n)/3 := by
 have h := cone_diamond_two_mul n
 omega

theorem cone_box_two (n : ℕ) : (cone .box 2 n).card=(4*n^3-n)/3 := by
 have h := cone_box_two_mul n
 omega

/-- The two norms define the same interval in one spatial dimension. -/
theorem one_dimension_agrees (n : ℕ) : cone .diamond 1 n=cone .box 1 n := by
 apply Finset.ext
 rintro ⟨t,x⟩
 have hn : radius .diamond x=radius .box x := by
   rcases x with ⟨x,xs⟩
   cases xs
   simp only [radius,add_zero,_root_.max_zero]
 exact (mem_cone .diamond 1 n t x).trans
   ((by rw [hn] : (t<n ∧ radius .diamond x≤t) ↔ (t<n ∧ radius .box x≤t)).trans
     (mem_cone .box 1 n t x).symm)

/-- Counts at the canonical clock period, obtained from the general slice sums. -/
theorem delta_counts (s : Shape) :
 (cone s 0 E8Values.Delta).card=43 ∧
 (cone s 1 E8Values.Delta).card=1849 ∧
 (cone .diamond 2 E8Values.Delta).card=53019 ∧
 (cone .box 2 E8Values.Delta).card=105995 := by
 rw [cone_zero,cone_one,cone_diamond_two,cone_box_two,E8Values.Delta_eq]
 norm_num

/-- Neither two-dimensional lattice cone is a cubic box of independent clock labels. -/
theorem two_dimensions_not_cube :
 (cone .diamond 2 E8Values.Delta).card≠E8Values.Delta^3 ∧
 (cone .box 2 E8Values.Delta).card≠E8Values.Delta^3 := by
 rw [(delta_counts .diamond).2.2.1,(delta_counts .box).2.2.2,E8Values.Delta_eq]
 norm_num

end
end CausalCones

/-! ## Regulators -/

/-- Restriction (Governor) never increases the transition count. -/
theorem restriction_lowers {T : Type*} (B : Finset T) (keep : T → Prop) [DecidablePred keep] :
    (B.filter keep).card ≤ B.card := card_filter_le _ _

/-- Coordination (Protocol) identifies equivalent attempts; merging never increases the count. -/
theorem merging_lowers {T U : Type*} [DecidableEq U] (B : Finset T) (merge : T → U) :
    (B.image merge).card ≤ B.card := card_image_le

/-! ## One bit per leg -/

/-- The local observation of a channel is binary, and both values occur in the forced schedule
(11 idle runs among 32 active slots). -/
theorem leg_state_binary :
    Fintype.card Bool = 2 ∧
      (∃ i : Fin 32, Sectors.obs (fun i : Fin 32 => if (i : ℕ) < 11 then 1 else 0) i = true) ∧
      (∃ i : Fin 32, Sectors.obs (fun i : Fin 32 => if (i : ℕ) < 11 then 1 else 0) i = false) := by
  refine ⟨rfl, ⟨0, by decide⟩, ⟨31, by decide⟩⟩

end PMSubstrate.PersistencePremises
