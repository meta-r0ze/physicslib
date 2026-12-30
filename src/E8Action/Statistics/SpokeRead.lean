import E8Action.Link.LinkWorld
import PersistenceMechanics.HeldRecord
/-!
# Two carriers on three spokes: what tells the rules apart?

Three links go out from one place. Two like charges sit on two of the leaves. There are six states, and they lie on a ring: each step is one hop that writes its link, and after six steps the charges have changed places and all links are as before (`forward`, `backward`). `s` is the sign that is picked up on the way round.

| | Each hops by itself, `s = −1` | A full slot blocks, `s = 1` | One event swaps the ends of a link for all |
| --- | --- | --- | --- |
| Gauss, a kept bill, a held state | Yes (`keeps`, `both_hold`) | Yes | Yes (`swaps`) |
| Two ways of three hops to the far state (`interference`) | They cancel, at any price of the places (`priced`) | They add | They add |
| **Two records that are each held keep their rates side by side** (`rule_test`) | **Yes** | **No** | **No** |

**The last row is the test of a record.** One carrier on the spokes has two waves with the rate zero (`rest_waves`). Two carriers in these waves have a state with the rate zero if each hops by itself. If a full slot blocks there is no such state: each record changes the rate of the other, and no term of the bill says so. For the event that swaps, one carrier has the rates `3` and `2` (`swap_waves`), and no state of two has `5`.

**Premises.** Equal strengths of the three hops, like spins, and no phase of the hops beside `s`.
-/
noncomputable section
namespace E8Action.SpokeRead
open Matrix LinkWorld FieldMoves OnePulse Finsupp PersistenceMechanics.HeldRecord

/-- Three outward links. Charges start on leaves 1 and 2.
The third leaf supplies the vacancy. -/
def centre (_ : Fin 3) : Fin 4 := 0
def leaf (i : Fin 3) : Fin 4 := i.succ
def path : Fin 6 → Dart (Fin 3) :=
  ![(0,false),(2,true),(1,false),(0,true),(2,false),(1,true)]
def initial : World (Fin 4) (Fin 3) := (single 1 1 + single 2 1,0)
def walk : ℕ → World (Fin 4) (Fin 3)
  | 0 => initial
  | n+1 => hop centre leaf (path (Fin.ofNat 6 n)) (walk n)
def atSite (i : Fin 6) := walk i.val

theorem forward (i : Fin 6) :
    atSite (i+1) = hop centre leaf (path i) (atSite i) := by
  fin_cases i <;> first | rfl | skip
  change initial = walk 6
  let h := hop centre leaf
  change initial = h (1,true) (h (2,false) (h (0,true) (h (1,false) (h (2,true) (h (0,false) initial)))))
  apply Prod.ext <;> simp only [h,hop,FieldMoves.head,FieldMoves.tail,FieldMoves.sign,
    Bool.false_eq_true, ite_false, ite_true, Finsupp.single_neg] <;> abel

theorem backward (i : Fin 6) : Move centre leaf (atSite (i+1)) (atSite i) := by
  rw [forward]
  obtain ⟨e,b⟩ := path i
  have h := Move.hop (src := centre) (tgt := leaf) (s := hop centre leaf (e,b) (atSite i)) (e,!b)
  have t : hop centre leaf (e,!b) (hop centre leaf (e,b) (atSite i)) = atSite i := by
    cases b <;> apply Prod.ext <;> simp [hop,FieldMoves.head,FieldMoves.tail,FieldMoves.sign,Finsupp.single_neg]
  rw [t] at h
  exact h

/-- Supplied equal real edge magnitudes and constant diagonal, with
the loop sign on the last edge. Move also allows unequal weights. -/
def H (s : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  !![0,1,0,0,0,s; 1,0,1,0,0,0; 0,1,0,1,0,0; 0,0,1,0,1,0; 0,0,0,1,0,1; s,0,0,0,1,0]

theorem terms (s : ℝ) (i j : Fin 6) (h : H s i j ≠ 0) :
    Move centre leaf (atSite j) (atSite i) := by
  have adj : i = j+1 ∨ j = i+1 := by
    by_contra! bad
    fin_cases i <;> fin_cases j <;> first | exact h rfl | exact bad.1 rfl | exact bad.2 rfl
  rcases adj with rfl | rfl
  · rw [forward]; exact Move.hop _
  · exact backward i

theorem keeps (s : ℝ) :
    (H s)ᴴ = H s ∧ H s * pulse (H s) = pulse (H s) * H s ∧
    ∀ (n : ℕ) (i j : Fin 6), (pulse (H s) ^ n) i j ≠ 0 →
      ∀ v, law centre leaf (atSite i) v = law centre leaf (atSite j) v := by
  refine ⟨?_, pulse_keeps _, fun n i j e => pulse_law _ _ atSite (terms s) n e⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H,conjTranspose_apply]

theorem both_hold :
    Held (H 1) 2 (fun _ => 1) (fun i => decide (i = 0)) ∧
    Held (H (-1)) 0 ![1,0,-1,0,1,0] (fun i => decide (i = 0)) := by
  constructor <;> constructor
  all_goals first
    | (intro e; have t := congrFun e 0; norm_num at t; done)
    | (intro e; have t := congrFun e 1; norm_num [H,cut,mulVec,dotProduct,Fin.sum_univ_succ] at t)
    | (funext i; fin_cases i <;> norm_num [H,mulVec,dotProduct,Fin.sum_univ_succ])

/-- A zero relative frequency is absent for the other loop sign. -/
theorem no_zero (v : Fin 6 → ℂ) (h : H 1 *ᵥ v = 0) : v = 0 := by
  have a := congrFun h 0
  have b := congrFun h 1
  have c := congrFun h 2
  have d := congrFun h 3
  have e := congrFun h 4
  have f := congrFun h 5
  norm_num [H,mulVec,dotProduct,Fin.sum_univ_succ] at a b c d e f
  funext i
  change v i = 0
  fin_cases i <;> norm_num
  · linear_combination (b-d+f)/2
  · linear_combination (a+c-e)/2
  · linear_combination (b+d-f)/2
  · linear_combination (-a+c+e)/2
  · linear_combination (-b+d+f)/2
  · linear_combination (a-c+e)/2
set_option maxHeartbeats 1000000 in
/-- The two three-hop alternatives end at the same configuration.
The sign is their relative phase for equal magnitudes. -/
theorem interference (s : ℝ) : (H s ^ 3) 3 0 = 1 + (s : ℂ) := by
  norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_succ, H]
/-- Each edge swaps the occupancy at its ends. The three permutations
on configurations have a fixed point contribution at every configuration. -/
theorem swaps :
    let P := fun f : Fin 6 → Fin 6 => Matrix.of fun i j => if f j = i then (1 : ℂ) else 0
    P ![1,0,2,4,3,5] + P ![5,1,3,2,4,0] + P ![0,2,1,3,5,4] = H 1 + 1 := by
  intro P
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P,H,Matrix.one_apply]

set_option maxHeartbeats 1500000 in
/-- Diagonal prices, including a field bill, do not enter the first
coefficient that connects opposite configurations. -/
theorem priced (s : ℝ) (d : Fin 6 → ℂ) :
    ((H s + diagonal d) ^ 3) 3 0 = 1 + (s : ℂ) := by
  norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_succ, H, Matrix.diagonal_apply]

/-- One carrier on the spokes. -/
def one : Matrix (Fin 4) (Fin 4) ℂ := !![0,1,1,1; 1,0,0,0; 1,0,0,0; 1,0,0,0]

/-- **One carrier has two waves with the rate zero**, and they are at a right angle. -/
theorem rest_waves : one *ᵥ ![0,1,-1,0] = 0 ∧ one *ᵥ ![0,1,1,-2] = 0 ∧ (![0,1,-1,0] : Fin 4 → ℂ) ⬝ᵥ ![0,1,1,-2] = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · funext i; fin_cases i <;> norm_num [one, mulVec, dotProduct, Fin.sum_univ_succ]
  · funext i; fin_cases i <;> norm_num [one, mulVec, dotProduct, Fin.sum_univ_succ]
  · norm_num [dotProduct, Fin.sum_univ_succ]

/-- The three swaps of the ends of a link, on one carrier: it goes over, or it is at another link and stays. -/
def swapped : Matrix (Fin 4) (Fin 4) ℂ := one + diagonal ![0,2,2,2]

theorem swap_waves : swapped *ᵥ (fun _ => 1) = (3 : ℂ) • (fun _ => 1) ∧ swapped *ᵥ ![0,1,-1,0] = (2 : ℂ) • ![0,1,-1,0] := by
  constructor <;> funext i <;> fin_cases i <;> norm_num [swapped, one, mulVec, dotProduct, Fin.sum_univ_succ, diagonal]

/-- Two carriers under the swaps have no state with the rate `5`. -/
theorem no_five (v : Fin 6 → ℂ) (h : (H 1 + 1) *ᵥ v = (5 : ℂ) • v) : v = 0 := by
  replace h : H 1 *ᵥ v = (4 : ℂ) • v := by
    rw [add_mulVec, one_mulVec] at h
    rw [eq_sub_of_add_eq h]; module
  have a := congrFun h 0
  have b := congrFun h 1
  have c := congrFun h 2
  have d := congrFun h 3
  have e := congrFun h 4
  have f := congrFun h 5
  norm_num [H, mulVec, dotProduct, Fin.sum_univ_succ] at a b c d e f
  funext i
  change v i = 0
  fin_cases i <;> norm_num
  · linear_combination (-13/45) * a + (-7/90) * b + (-1/45) * c + (-1/90) * d + (-1/45) * e + (-7/90) * f
  · linear_combination (-7/90) * a + (-13/45) * b + (-7/90) * c + (-1/45) * d + (-1/90) * e + (-1/45) * f
  · linear_combination (-1/45) * a + (-7/90) * b + (-13/45) * c + (-7/90) * d + (-1/45) * e + (-1/90) * f
  · linear_combination (-1/90) * a + (-1/45) * b + (-7/90) * c + (-13/45) * d + (-7/90) * e + (-1/45) * f
  · linear_combination (-1/45) * a + (-1/90) * b + (-1/45) * c + (-7/90) * d + (-13/45) * e + (-7/90) * f
  · linear_combination (-7/90) * a + (-1/45) * b + (-1/90) * c + (-1/45) * d + (-7/90) * e + (-13/45) * f

/-- **Do two held records keep their rates side by side?** With own hops there is a state with the sum of the two rates, `0 + 0`. If a full slot blocks there is none. For the event that swaps there is none with `3 + 2`. -/
theorem rule_test : (∃ v, v ≠ 0 ∧ H (-1) *ᵥ v = 0) ∧ (∀ v, H 1 *ᵥ v = 0 → v = 0) ∧ ∀ v, (H 1 + 1) *ᵥ v = ((3 : ℂ) + 2) • v → v = 0 := by
  refine ⟨⟨_, both_hold.2.there, ?_⟩, no_zero, fun v h => no_five v (by rw [h]; norm_num)⟩
  simpa using both_hold.2.turns

end E8Action.SpokeRead
