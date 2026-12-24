import E8Substrate.Splitting
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Growth as addresses that come into use

E8 is the set of addresses. It is fixed. What grows is the number of addresses in use.

A message of twice the least cost splits into two minima for free, in 7 ways that are all alike (`E8Substrate.Splitting`).

**The split.**
* `even_split`: if nothing prefers one of the ways, every half has the same amplitude.
* `split_entangled`: then the two ends are entangled. No amplitude for one end and amplitude for the other end give it.
* `local_moves_keep`: a reversible move of each end by itself cannot end that.
* `recorded_plain`: with the first end specified, what is left is one plain pair: two nodes at definite addresses.

**The limit.** `nodes_le`: with a total cost `E` there are at most `E/2` messages. So free splitting ends.
**The place.** `Splitting.midpoint`: the projection along the message is halfway. The half need not lie on its line.

**Readings:** a node is an address in use. Its message costs the norm of the address step.
**Not derived:** how often a split is recorded (`SplitRecord` shows what can do it), and what pays for growth after the free splits are used up.
-/

noncomputable section
open Matrix
namespace E8Transitions.Split
open E8Substrate E8Substrate.E8Unique E8Substrate.Splitting

variable {A : Matrix (Fin 8) (Fin 8) ℤ} {x : Fin 8 → ℤ}

/-- An amplitude on the ways to split that every reflection which leaves the message alone leaves alone too. -/
def Fair (A : Matrix (Fin 8) (Fin 8) ℤ) (x : Fin 8 → ℤ) (ψ : (Fin 8 → ℤ) → ℂ) : Prop :=
  ∀ r, B A r r = 2 → flip A r x = x → ∀ a, ψ (flip A r a) = ψ a

/-- **All ways alike.** -/
theorem even_split (h : Hyp A) (hx : B A x x = 4) {ψ : (Fin 8 → ℤ) → ℂ} (fair : Fair A x ψ) {a c : Fin 8 → ℤ}
    (ha : Half A x a) (hc : Half A x c) : ψ a = ψ c := by
  classical
  have step {a c} (ha : Half A x a) (hc : Half A x c) (n : a + c ≠ x) : ψ a = ψ c := by
    rcases alike h hx ha hc with e | e | ⟨r, hr, h1, h2⟩
    · rw [e]
    · exact absurd e n
    · rw [← h2, fair r hr h1]
  by_cases e : a + c = x
  · -- a third half, neither `a` nor `c`
    have : ∃ d, Half A x d ∧ d ≠ a ∧ d ≠ c := by
      by_contra hn
      push Not at hn
      have hle : Nat.card {d // Half A x d} ≤ Nat.card {d // d ∈ ({a, c} : Finset (Fin 8 → ℤ))} :=
        Nat.card_le_card_of_injective
          (fun d => ⟨d.1, by
            by_cases q : d.1 = a
            · simp [q]
            · simp [hn d.1 d.2 q]⟩)
          fun _ _ e => Subtype.ext (congrArg (fun z => z.1) e)
      rw [halves_card h hx, Nat.card_eq_fintype_card, Fintype.card_coe] at hle
      exact absurd (hle.trans Finset.card_le_two) (by norm_num)
    obtain ⟨d, hd, da, dc⟩ := this
    refine (step ha hd fun q => dc ?_).trans (step hd hc fun q => da ?_)
    · exact add_left_cancel (q.trans e.symm)
    · exact add_right_cancel (q.trans e.symm)
  · exact step ha hc e

open Classical in
/-- The joint amplitude of the two ends: one end is a half and the other end is the rest. -/
def pair (A : Matrix (Fin 8) (Fin 8) ℤ) (x : Fin 8 → ℤ) (ψ : (Fin 8 → ℤ) → ℂ) (a b : Fin 8 → ℤ) : ℂ :=
  if Half A x a ∧ b = x - a then ψ a else 0

/-- **A free split is entangled.** -/
theorem split_entangled (h : Hyp A) (hx : B A x x = 4) {ψ : (Fin 8 → ℤ) → ℂ} (fair : Fair A x ψ)
    (some_ : ∃ a, Half A x a ∧ ψ a ≠ 0) : ¬ ∃ u v : (Fin 8 → ℤ) → ℂ, ∀ a b, pair A x ψ a b = u a * v b := by
  rintro ⟨u, v, e⟩
  obtain ⟨a, ha, h0⟩ := some_
  have hc := ha.rest
  have hne : a ≠ x - a := fun q => by
    have := (half_iff h hx).1 ha
    have hxa : x = a + a := by rw [← sub_eq_iff_eq_add.1 q.symm]
    rw [hxa, Q_add h] at hx
    omega
  have h1 := e a (x - a)
  have h2 := e (x - a) a
  have h3 := e a a
  rw [pair, ite_eq_left ⟨ha, rfl⟩] at h1
  rw [pair, ite_eq_left ⟨hc, by abel⟩, ← even_split h hx fair ha hc] at h2
  rw [pair, ite_eq_right fun q => hne q.2] at h3
  rcases mul_eq_zero.1 h3.symm with z | z
  · rw [z, zero_mul] at h1; exact h0 h1
  · rw [z, mul_zero] at h2; exact h0 h2

/-- **Moves of each end by itself keep it entangled.** `P` and `Q` are reversible moves of the two ends. -/
theorem local_moves_keep {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (P : Matrix m m ℂ)
    (Q : Matrix n n ℂ) (hP : IsUnit P.det) (hQ : IsUnit Q.det) (M : Matrix m n ℂ) :
    (∃ u v, P * M * Q = vecMulVec u v) ↔ ∃ u v, M = vecMulVec u v := by
  constructor
  · rintro ⟨u, v, e⟩
    refine ⟨P⁻¹ *ᵥ u, v ᵥ* Q⁻¹, ?_⟩
    rw [← mul_vecMulVec, ← vecMulVec_mul, ← Matrix.mul_assoc, ← e]
    simp only [← Matrix.mul_assoc, nonsing_inv_mul _ hP, Matrix.one_mul]
    rw [Matrix.mul_assoc, mul_nonsing_inv _ hQ, Matrix.mul_one]
  · rintro ⟨u, v, rfl⟩
    exact ⟨P *ᵥ u, v ᵥ* Q, by rw [mul_vecMulVec, vecMulVec_mul]⟩

open Classical in
/-- **A record leaves a plain pair.** Keep only the way in which the first end is `c`. -/
theorem recorded_plain (ψ : (Fin 8 → ℤ) → ℂ) (c : Fin 8 → ℤ) (hc : Half A x c) (a b : Fin 8 → ℤ) :
    (if a = c then pair A x ψ a b else 0) = (if a = c then ψ c else 0) * (if b = x - c then 1 else 0) := by
  by_cases q : a = c
  · subst q; simp [pair, hc]
  · simp [q]

/-- **Free splitting ends.** Messages that are not zero and together cost `E` are at most `E/2`. -/
theorem nodes_le (h : Hyp A) {ι : Type*} (s : Finset ι) (p : ι → Fin 8 → ℤ) (hp : ∀ i ∈ s, p i ≠ 0) :
    2 * (s.card : ℤ) ≤ ∑ i ∈ s, B A (p i) (p i) := by
  have := Finset.card_nsmul_le_sum s (fun i => B A (p i) (p i)) 2 fun i hi => least h (hp i hi)
  rw [nsmul_eq_mul] at this
  linarith

end E8Transitions.Split
