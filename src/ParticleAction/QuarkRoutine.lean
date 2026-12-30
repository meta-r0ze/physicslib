import ParticleAction.StrangeLine

/-!
# How long a quark needs to go through its states without losing one

A quark has eight left packets. A **routine** is an update that takes each of them to a left packet by one hop to the right and one back (`StrangeLine.ticks`), and merges no two. So it is a permutation of the eight. PM asks for this: nothing is lost.

A hop is **silent** if the clock does not move with it. A packet with a silent hop can hop and come back in no ticks. The others need a whole refresh to come back (`stay`).

* `Cost`: a step from `p` to `q` takes at least `a` ticks if `p` has no silent hop, and `b` more if `q` has none. For d and s these are `1` and `42`, for u and c `42` and `1`.
* `least`: **so each routine takes `43` ticks in all for each packet without a silent hop.** The way does not matter: to go round costs the same as to stay.

| Quark | Packets without a silent hop, of 8 | Least ticks in all | Theorem |
| --- | --- | --- | --- |
| u, d | `1` | `43` | `up`, `down` |
| s, c | `4` | `172 = D Δ` | `strange`, `charm`, `strange_least` |
| b, t | `8` | `344` | `third`. The least by `tools/quark_routines.py`: their steps of `42` ticks break `Cost` |

**What this says.**
* For s and c the least is the number `D Δ` that their rows have as the colour line (ParticleConstants `row_s`, `row_c`). There it comes from one line for each of `D` axes. Here it is a count on the roots.
* It is not a law for all rows. The muon has the link of s and its row has `σ Δ = 215`. The rows of u, d and b do not follow it.
* **A light quark is almost free to stay where it is, and a strange quark is not.** This is the difference between a part of the neutron and a part of Λ.
-/

namespace ParticleAction.QuarkRoutine
open MassHop StrangeLine E8Action.ClockRing E8Action.ClockAlignment ParticleSubstrate.ClockSymmetry E8Constants.PacketGaugeActions
open Finset

/-! ## The rule, for any packets -/

variable {S : Finset V} {out : V → List V} {back : List V} {w : V → ℕ} {a b : ℕ}

/-- `w` is `1` for a packet that is held for a refresh, and `0` for one that is free to stay. -/
def Cost (S : Finset V) (out : V → List V) (back : List V) (w : V → ℕ) (a b : ℕ) : Prop :=
  ∀ p ∈ S, ∀ r ∈ out p, ∀ r' ∈ back, p + r - r' ∈ S → a * w p + b * w (p + r - r') ≤ ticks r r'

/-- An update of the packets that merges none, and the ticks of each step. -/
structure Routine (S : Finset V) (out : V → List V) (back : List V) where
  next : Equiv.Perm S
  time : S → ℕ
  step : ∀ p : S, ∃ r ∈ out p.1, ∃ r' ∈ back, (next p).1 = p.1 + r - r' ∧ time p = ticks r r'

/-- **The least time in all.** -/
theorem least (h : Cost S out back w a b) (R : Routine S out back) : (a + b) * ∑ p ∈ S, w p ≤ ∑ p, R.time p := by
  have k (p : S) : a * w p.1 + b * w (R.next p).1 ≤ R.time p := by
    obtain ⟨r, hr, r', hr', e, t⟩ := R.step p
    have q := (R.next p).2
    rw [e] at q
    rw [e, t]
    exact h p.1 p.2 r hr r' hr' q
  have s := sum_le_sum fun p (_ : p ∈ univ) => k p
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, Equiv.sum_comp R.next fun p => w p.1, sum_coe_sort S w] at s
  rw [add_mul]; exact s

/-- **To stay is one of the cheapest ways**: a hop and the same hop back take no ticks if it is silent, and one refresh if not. -/
theorem stay (r : V) : ticks r r = if clockReading r = 0 then 0 else 43 := by
  unfold ticks
  generalize clockReading r = x
  revert x
  decide

/-! ## The quarks -/

/-- Has a silent hop. -/
def silent (g : Fin 3) (cL cR : Channels) (p : V) : Bool := (branchesC g cL cR p).any fun r => clockReading r = 0

/-- The rule for one quark: which packets are held is read from the part along time. -/
def Rule (g : Fin 3) (cL cR : Channels) (t : ℤ) (a b n : ℕ) : Prop :=
  (∀ p ∈ packets g cL, silent g cL cR p = !decide (time p = t)) ∧ (packets g cL).countP (fun p => decide (time p = t)) = n ∧
    ∀ p ∈ packets g cL, ∀ r ∈ branchesC g cL cR p, ∀ r' ∈ linkRoots g cL cR, p + r - r' ∈ packets g cL →
      a * (if time p = t then 1 else 0) + b * (if time (p + r - r') = t then 1 else 0) ≤ ticks r r'

instance (g : Fin 3) (cL cR : Channels) (t : ℤ) (a b n : ℕ) : Decidable (Rule g cL cR t a b n) := by unfold Rule; infer_instance

theorem strange : ∀ c : Fin 3, Rule 0 (.inl (c, 1)) (.inr (.inl (c, 1))) (-1) 1 42 4 := by decide +kernel
theorem charm : ∀ c : Fin 3, Rule 0 (.inl (c, 0)) (.inr (.inl (c, 0))) 1 42 1 4 := by decide +kernel
theorem down : ∀ c : Fin 3, Rule 1 (.inl (c, 1)) (.inr (.inl (c, 1))) (-2) 1 42 1 := by decide +kernel
theorem up : ∀ c : Fin 3, Rule 1 (.inl (c, 0)) (.inr (.inl (c, 0))) 2 42 1 1 := by decide +kernel

/-- No packet of b or t has a silent hop. -/
theorem third : ∀ c : Fin 3, ∀ s : Fin 2, ∀ p ∈ packets 2 (.inl (c, s)), silent 2 (.inl (c, s)) (.inr (.inl (c, s))) p = false := by decide +kernel

theorem lefts_nodup : ∀ c : Fin 3, (lefts c).Nodup := by decide +kernel

/-- **For s it is `D Δ`.** -/
theorem strange_least (c : Fin 3) (R : Routine (lefts c).toFinset (branchesC 0 (.inl (c, 1)) (.inr (.inl (c, 1)))) (linkRoots 0 (.inl (c, 1)) (.inr (.inl (c, 1))))) :
    E8Substrate.E8Values.D * E8Substrate.E8Values.Delta ≤ ∑ p, R.time p := by
  obtain ⟨-, n, k⟩ := strange c
  have l := least (w := fun p => if time p = -1 then 1 else 0) (a := 1) (b := 42) (fun p hp r hr r' hr' q => k p (List.mem_toFinset.1 hp) r hr r' hr' (List.mem_toFinset.1 q)) R
  have e : ∑ p ∈ (lefts c).toFinset, (if time p = -1 then 1 else 0) = 4 := by
    rw [List.sum_toFinset _ (lefts_nodup c), ← n, List.countP_eq_length_filter]
    simp [List.sum_map_ite]
  rw [e] at l
  rw [E8Substrate.E8Values.D_eq, E8Substrate.E8Values.Delta_eq]
  linarith

theorem can_stay : ∀ c : Fin 3, ∀ p ∈ lefts c, ∃ r ∈ branchesC 0 (.inl (c, 1)) (.inr (.inl (c, 1))) p,
    r ∈ linkRoots 0 (.inl (c, 1)) (.inr (.inl (c, 1))) ∧ ticks r r = if time p = -1 then 43 else 0 := by decide +kernel

/-- **The least is reached**: a strange quark that stays in each of its states takes just `D Δ`. -/
theorem strange_stays (c : Fin 3) :
    ∃ R : Routine (lefts c).toFinset (branchesC 0 (.inl (c, 1)) (.inr (.inl (c, 1)))) (linkRoots 0 (.inl (c, 1)) (.inr (.inl (c, 1)))),
      ∑ p, R.time p = E8Substrate.E8Values.D * E8Substrate.E8Values.Delta := by
  refine ⟨⟨1, fun p => if time p.1 = -1 then 43 else 0, fun p => ?_⟩, ?_⟩
  · obtain ⟨r, a, b, e⟩ := can_stay c p.1 (List.mem_toFinset.1 p.2)
    exact ⟨r, a, r, b, by simp, e.symm⟩
  · obtain ⟨-, n, -⟩ := strange c
    change ∑ p : (lefts c).toFinset, (if time p.1 = -1 then 43 else 0) = _
    rw [sum_coe_sort (lefts c).toFinset fun p => if time p = -1 then 43 else 0, List.sum_toFinset _ (lefts_nodup c)]
    rw [E8Substrate.E8Values.D_eq, E8Substrate.E8Values.Delta_eq]
    have e : ((lefts c).map fun p => if time p = -1 then 43 else 0).sum = 43 * (lefts c).countP (fun p => decide (time p = -1)) := by
      induction lefts c with
      | nil => simp
      | cons x l ih => simp only [List.map_cons, List.sum_cons, List.countP_cons, ih, decide_eq_true_eq]; split_ifs <;> ring
    rw [e, show (lefts c).countP (fun p => decide (time p = -1)) = 4 from n]

end ParticleAction.QuarkRoutine
