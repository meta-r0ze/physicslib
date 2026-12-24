import PersistenceMechanics.Distinguishability
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Every site alike

If the start is the same at every site, two things follow without a further choice.

* `alike_stays`: it stays the same at every site. The update has no place to prefer.
* `alike_form`: its metric has one clock factor and one length factor, both the same everywhere, and nothing
  off the diagonal. The slices are flat because lattice steps commute.

* `no_single_place`: so an exact update of an alike world does the same thing at every site. It cannot pick one place to act.
* `pattern_returns`: a state that repeats in space, with finitely many values per site, repeats in time. This
  holds on a lattice without end. So an alike vacuum does not grow a record.
* `return_stops`: if the length factor is part of what returns, a constant rate is zero. An alike vacuum then
  has `Λ = 0`.

So a difference between places cannot start later in an exact update. It is in the start, or in which
outcome is registered.
-/

namespace E8Transitions.Alike

/-- **Alike stays alike.** An update that commutes with a move of the lattice keeps every state that the move
leaves alone. -/
theorem alike_stays {S : Type*} (step move : S → S) (h : ∀ s, step (move s) = move (step s)) {s : S}
    (hs : move s = s) (n : ℕ) : move (step^[n] s) = step^[n] s := by
  induction n with
  | zero => simpa
  | succ n ih => rw [Function.iterate_succ_apply', ← h, ih]

/-- **No single place.** Start with the same value at every site and use an update that is the same at every site. After any
number of ticks all sites still have one value. -/
theorem no_single_place {G A : Type*} [AddGroup G] (step : (G → A) → (G → A))
    (same : ∀ s w, step (fun x => s (x + w)) = fun x => step s (x + w)) (r : A) (n : ℕ) (x : G) :
    step^[n] (fun _ => r) x = step^[n] (fun _ => r) 0 := by
  have h := congrFun (alike_stays step (fun s y => s (y + x)) (fun s => same s x) (s := fun _ => r) rfl n) 0
  simpa only [zero_add] using h

/-- **One clock and one length.** A metric on the lattice that is unchanged by every step in space, every flip
of a space axis and every swap of space axes has one time entry and one space entry, which depend on the
tick only. -/
theorem alike_form (g : (Fin 4 → ℤ) → Fin 4 → Fin 4 → ℝ)
    (steps : ∀ x w, w 0 = 0 → g (x + w) = g x)
    (flips : ∀ x k, k ≠ 0 → ∀ i j,
      g x i j = (if i = k then -1 else 1) * (if j = k then -1 else 1) * g x i j)
    (swaps : ∀ x (σ : Equiv.Perm (Fin 4)), σ 0 = 0 → ∀ i j, g x (σ i) (σ j) = g x i j) :
    ∃ N b : ℤ → ℝ, ∀ x i j,
      g x i j = if i = j then (if i = 0 then N (x 0) else b (x 0)) else 0 := by
  refine ⟨fun t => g ![t, 0, 0, 0] 0 0, fun t => g ![t, 0, 0, 0] 1 1, fun x i j => ?_⟩
  have hx : g x = g ![x 0, 0, 0, 0] := by
    have := steps x ![0, -x 1, -x 2, -x 3] rfl
    rw [← this]
    congr 1
    funext i; fin_cases i <;> simp
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, hx]
    by_cases hi : i = 0
    · subst hi; simp
    · rw [ite_eq_right hi]
      have := swaps ![x 0, 0, 0, 0] (Equiv.swap 1 i)
        (Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hi)) 1 1
      simpa using this
  · rw [ite_eq_right hij]
    by_cases hi : i = 0
    · have hj : j ≠ 0 := fun h => hij (hi.trans h.symm)
      have := flips x j hj i j
      rw [ite_eq_right hij, ite_eq_left rfl] at this
      linarith
    · have := flips x i hi i j
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm hij)] at this
      linarith

/-- **A pattern returns.** Sites of `ℤᵈ` hold finitely many values and the update is the same everywhere. A
state that repeats in space with period `L` comes back exactly. `L = 1` is the alike vacuum. -/
theorem pattern_returns {d L : ℕ} (hL : 0 < L) {A : Type*} [Finite A]
    (step : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (keep : Function.Injective step)
    (same : ∀ s w, step (fun x => s (x + w)) = fun x => step s (x + w)) (s : (Fin d → ℤ) → A)
    (hs : ∀ x w, s (x + (L : ℤ) • w) = s x) : ∃ n, 0 < n ∧ step^[n] s = s := by
  let P := {s : (Fin d → ℤ) → A // ∀ x w, s (x + (L : ℤ) • w) = s x}
  have : Finite P := by
    refine Finite.of_injective (fun s : P => fun r : Fin d → Fin L => s.1 fun i => (r i : ℤ)) ?_
    intro s t h
    ext x
    have hL' : (0 : ℤ) < L := by exact_mod_cast hL
    let r : Fin d → Fin L := fun i =>
      ⟨(x i % L).toNat, by have := Int.emod_lt_of_pos (x i) hL'; have := Int.emod_nonneg (x i) hL'.ne'; omega⟩
    have hx : x = (fun i => (r i : ℤ)) + (L : ℤ) • fun i => x i / L := by
      funext i
      have := Int.emod_nonneg (x i) hL'.ne'
      simp only [r, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.toNat_of_nonneg this]
      exact (Int.emod_add_mul_ediv _ _).symm
    rw [hx, s.2, t.2]
    exact congrFun h r
  let f : P → P := fun s => ⟨step s.1, fun x w => by
    have e : (fun y => s.1 (y + (L : ℤ) • w)) = s.1 := funext fun y => s.2 y w
    have := congrFun (same s.1 ((L : ℤ) • w)) x
    rw [e] at this
    exact this.symm⟩
  obtain ⟨n, hn, h⟩ := PersistenceMechanics.Distinguishability.returns f
    (fun a b hab => Subtype.ext (keep (congrArg Subtype.val hab))) ⟨s, hs⟩
  refine ⟨n, hn, ?_⟩
  have it : ∀ m, (f^[m] ⟨s, hs⟩).1 = step^[m] s := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  rw [← it, h]

/-- **What returns does not grow.** A length factor with a constant rate `h` that is back at its start after a
time `T` has `h = 0`. -/
theorem return_stops {a : ℝ → ℝ} {h T : ℝ} (ha : ∀ t, HasDerivAt a (h * a t) t) (h0 : a 0 ≠ 0)
    (hT : T ≠ 0) (back : a T = a 0) : h = 0 := by
  have hd (t : ℝ) : HasDerivAt (fun s => a s * Real.exp (-h * s)) 0 t := by
    refine ((ha t).fun_mul (((hasDerivAt_id' t).const_mul (-h)).exp)).congr_deriv ?_
    ring
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) T 0
  simp only [back, mul_zero, Real.exp_zero, mul_one] at this
  have : Real.exp (-h * T) = 1 := by
    apply mul_left_cancel₀ h0; rw [this, mul_one]
  rw [Real.exp_eq_one_iff] at this
  simpa [hT] using this

end E8Transitions.Alike
