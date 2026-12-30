import E8Transitions.SilentPair
import Mathlib.Tactic

/-!
# The current of a hop is the speed of the wave

The matter of the silent hops has the total `V(k)·α + L(k) β` (`RootHop.total`), with the odd part `V` and the even part `L`. If the links get a small phase that is the same at each place, the total changes by its current.

* `links`: the current is what the hops give, both ways of each link, and nothing is put in.
* `velocity`: **on an upper wave its mean is the change of the rate with the momentum**, in each direction, for each spin state. So a charge pulls on light with its group speed. No long wave is asked for.
* The even part has a part of the current. Without it the pull of a moving charge comes out wrong.
* `polar`: the reason is that the total and its change have a sum of products that is a number (`total² = rate²`).
-/

noncomputable section
namespace E8Transitions.Current
open Matrix E8Action ConcreteFermion PinAction RootHop SilentLight Real

/-- The two ways to multiply two totals add up to a number. -/
theorem polar (v w : Fin 3 → ℝ) (h b : ℝ) :
    total v h * total w b + total w b * total v h =
      ((2 * (∑ i, v i * w i) + 2*h*b : ℝ) : ℂ) • (1 : Spin) := by
  have a : total (v+w) (h+b) = total v h + total w b := by
    simp [total, spatial, add_smul, Finset.sum_add_distrib]
    abel
  have s (u : Fin 3 → ℝ) (z : ℝ) : rate u z ^ 2 = ∑ i, u i ^ 2 + z^2 :=
    Real.sq_sqrt (by positivity)
  have t := rate_square (v+w) (h+b)
  rw [a, add_mul, mul_add, mul_add, rate_square, rate_square,s,s,s] at t
  rw [show (∑ i, (v+w) i ^ 2) + (h+b)^2 =
      ((∑ i, v i ^ 2) + h^2) + ((∑ i, w i ^ 2) + b^2) +
      (2 * (∑ i, v i * w i) + 2*h*b) by simp [Fin.sum_univ_three]; ring] at t
  exact add_left_cancel (a := (((∑ i, v i ^ 2) + h^2 : ℝ) : ℂ) • (1:Spin) +
      (((∑ i, w i ^ 2) + b^2 : ℝ) : ℂ) • (1:Spin)) (by rw [← add_smul, ← add_smul, ← Complex.ofReal_add, ← Complex.ofReal_add, ← t, Complex.ofReal_add (_ + h^2 : ℝ) (_ + b^2 : ℝ), add_smul]; abel)

/-- The mean of a change of the total on an upper wave. The two spin states have one rate, and no choice between them is made. -/
theorem current (v w : Fin 3 → ℝ) (h b : ℝ) (ψ : Fin 4 → ℂ)
    (pos : 0 < rate v h) (unit : star ψ ⬝ᵥ ψ = 1)
    (eig : total v h *ᵥ ψ = (rate v h : ℂ) • ψ) :
    star ψ ⬝ᵥ (total w b *ᵥ ψ) =
      (((2 * (∑ i, v i * w i) + 2*h*b) / (2*rate v h) : ℝ) : ℂ) := by
  have herm : (total v h)ᴴ = total v h := by
    simp [total, spatial_hermitian v |>.eq, beta_hermitian.eq]
  have left : star ψ ᵥ* total v h = (rate v h : ℂ) • star ψ := by
    simpa [star_mulVec, herm] using congrArg star eig
  have t := congrArg (fun M : Spin => star ψ ⬝ᵥ (M *ᵥ ψ)) (polar v w h b)
  simp only [add_mulVec, ← mulVec_mulVec, dotProduct_add, smul_mulVec, one_mulVec,
    dotProduct_smul, unit, eig, mulVec_smul] at t
  rw [dotProduct_mulVec, left, smul_dotProduct] at t
  simp only [smul_eq_mul, mul_one] at t
  rw [Complex.ofReal_div, eq_div_iff (by exact_mod_cast (show 2 * rate v h ≠ 0 by positivity))]
  rw [← t, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- The part of `k` along the link `a`. -/
def along (a : Fin 6) (k : Fin 3 → ℝ) := ∑ i, k i * (six a i : ℝ)

/-- Coefficients of the odd and even current in the hop. -/
def odd (c : ℝ) (k u : Fin 3 → ℝ) (j : Fin 3) :=
  c * ∑ a, 2 * (cos (along a k) * along a u) * (six a j / √2)
def even (c : ℝ) (k u : Fin 3 → ℝ) :=
  c * ∑ a, 2 * (sin (along a k) * along a u)

/-- They are the changes of the two parts of the total. -/
theorem derivatives (c m : ℝ) (k u : Fin 3 → ℝ) :
    (∀ j, HasDerivAt (fun t : ℝ => motion c (k + t • u) j) (odd c k u j) 0) ∧
    HasDerivAt (fun t : ℝ => lift c m (k + t • u)) (even c k u) 0 := by
  have d (a : Fin 6) : HasDerivAt (fun t : ℝ => along a (k + t • u)) (along a u) 0 := by
    simpa [along, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc] using (((hasDerivAt_id' (0:ℝ)).mul_const (along a u)).const_add (along a k))
  constructor
  · intro j
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro a _
    simpa [along] using (((d a).sin.const_mul 2).mul_const ((six a j : ℝ) / √2))
  · apply HasDerivAt.const_mul
    apply HasDerivAt.const_add
    apply HasDerivAt.fun_sum
    intro a _
    simpa [along] using (((d a).cos.const_sub 1).const_mul 2)

/-- **The mean current is the group speed.** -/
theorem velocity (c m : ℝ) (k u : Fin 3 → ℝ) (ψ : Fin 4 → ℂ)
    (pos : 0 < lift c m k) (unit : star ψ ⬝ᵥ ψ = 1)
    (eig : total (motion c k) (lift c m k) *ᵥ ψ =
      (rate (motion c k) (lift c m k) : ℂ) • ψ) :
    HasDerivAt (fun t : ℝ => rate (motion c (k + t • u)) (lift c m (k + t • u)))
      (star ψ ⬝ᵥ (total (odd c k u) (even c k u) *ᵥ ψ)).re 0 := by
  obtain ⟨dv,dh⟩ := derivatives c m k u
  have ds := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (dv j).pow 2)
  have d := ds.add (dh.pow 2)
  have p : 0 < rate (motion c k) (lift c m k) := by unfold rate; positivity
  rw [current _ _ _ _ _ p unit eig, Complex.ofReal_re]
  have t := d.sqrt (by simp only [Pi.add_apply, Pi.pow_apply, zero_smul, add_zero]; positivity)
  simp only [zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one] at t
  unfold rate
  convert t using 1
  simp only [Finset.mul_sum, mul_assoc, Pi.add_apply, Pi.pow_apply, zero_smul, add_zero]

set_option maxHeartbeats 1500000 in
/-- **It is the current of the links**: minus the change of the total with an even phase on them. -/
theorem links (k u : Fin 3 → ℝ) :
    (∑ a, let x := along a k
          let S := link 1 (fun j => six a j / √2)
          (2 * Complex.I * (along a u : ℂ)) •
           (Complex.exp (-((x : ℂ) * Complex.I)) • S -
            Complex.exp ((x : ℂ) * Complex.I) • Sᴴ)) =
    -total (odd 1 k u) (even 1 k u) := by
  simp only [SilentPair.paired_link, total, odd, even, spatial, one_mul,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul, smul_add, Finset.sum_add_distrib,
    neg_add, ← Finset.sum_neg_distrib, Finset.smul_sum]
  apply congrArg₂ (· + ·)
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    rw [smul_smul, smul_smul, ← neg_smul]
    congr 1
    push_cast
    ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul, ← neg_smul]
    congr 1
    push_cast
    ring

end E8Transitions.Current
