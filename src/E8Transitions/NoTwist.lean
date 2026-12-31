import E8Transitions.SilentLight
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Does the plane of light turn on its way?

Light with a plane is the sum of a wave that turns to the left and one that turns to the right. If the two have different rates, the plane turns on the way. The sky may show such a turn, `0.28` degrees by one count (cosmic birefringence, Minami and Komatsu 2020 and later). This is a test and no input.

* `legs`: the flux of a wave through a triangle, with each link read at its middle. The triangle taken the other way round has the conjugate (`turned`).
* `bill_real`: so the bill of all triangles has no imaginary part, for each momentum, long or short.
* `both_hands`: **a wave and its mirror wave have the same rate.** So the plane of light on the silent links does not turn at all.
* `plane_kept`: two such waves together keep their form, up to one common factor.

**What this leaves out.** Light alone, for weak waves, with no matter in the pulse. A turn needs something that tells left from right and that changes while the light is on its way. In smooth space this is the handed phase of the mass of a charge. If that phase goes by `θ` for one charge, the plane turns by `α θ/(2π)`. Whether an operation of E8 changes such a phase is open ([PMCosmology](../PMCosmology/TODO.md)).
-/

noncomputable section
namespace E8Transitions.NoTwist
open Matrix SilentLight

/-- Half of the phase of a wave with the momentum `q` along a link. -/
def half (q : Fin 3 → ℝ) (a : Fin 6) : ℝ := (∑ i, q i * (six a i : ℝ)) / 2

/-- The three legs of the triangle `a = b + c`, first `b` and then `c`, seen from the middle of `a`. -/
def legs (q : Fin 3 → ℝ) (t : Fin 4) (l : Fin 6) : ℂ :=
  (if l = (triangle t).2.1 then Complex.exp (-(half q (triangle t).2.2 : ℂ) * Complex.I) else 0) +
    (if l = (triangle t).2.2 then Complex.exp ((half q (triangle t).2.1 : ℂ) * Complex.I) else 0) - (if l = (triangle t).1 then 1 else 0)

/-- The same triangle, first `c` and then `b`. -/
def back (q : Fin 3 → ℝ) (t : Fin 4) (l : Fin 6) : ℂ :=
  (if l = (triangle t).2.2 then Complex.exp (-(half q (triangle t).2.1 : ℂ) * Complex.I) else 0) +
    (if l = (triangle t).2.1 then Complex.exp ((half q (triangle t).2.2 : ℂ) * Complex.I) else 0) - (if l = (triangle t).1 then 1 else 0)

/-- **The way back is the mirror of the way there.** -/
theorem turned (q : Fin 3 → ℝ) (t : Fin 4) (l : Fin 6) : back q t l = star (legs q t l) := by
  have e (x : ℝ) : star (Complex.exp ((x : ℂ) * Complex.I)) = Complex.exp (-(x : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp
  have e' (x : ℝ) : star (Complex.exp (-(x : ℂ) * Complex.I)) = Complex.exp ((x : ℂ) * Complex.I) := by rw [← e, star_star]
  unfold back legs
  simp only [star_sub, star_add, apply_ite star, e, e', star_zero, star_one]
  ring

/-- The bill of the fluxes, as a matrix on the six links. -/
def bill (q : Fin 3 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ := fun a b => ∑ t, (star (legs q t a) * legs q t b + star (back q t a) * back q t b)

/-- **The bill has no imaginary part**, at each momentum. -/
theorem bill_real (q : Fin 3 → ℝ) (a b : Fin 6) : star (bill q a b) = bill q a b := by
  unfold bill
  rw [star_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [turned, star_add, star_mul', star_star]
  ring

/-- **Left and right have one rate.** -/
theorem both_hands (q : Fin 3 → ℝ) {v : Fin 6 → ℂ} {w : ℝ} (wave : bill q *ᵥ v = (w : ℂ) • v) : bill q *ᵥ star v = (w : ℂ) • star v := by
  ext a
  have h := congrArg star (congrFun wave a)
  simp only [mulVec, dotProduct, star_sum, star_mul', bill_real, Pi.smul_apply, smul_eq_mul] at h
  simpa [mulVec, dotProduct] using h

/-- So a wave with a plane, the sum of both, has the one rate too. -/
theorem plane_kept (q : Fin 3 → ℝ) {v : Fin 6 → ℂ} {w : ℝ} (wave : bill q *ᵥ v = (w : ℂ) • v) (x y : ℂ) :
    bill q *ᵥ (x • v + y • star v) = (w : ℂ) • (x • v + y • star v) := by
  rw [mulVec_add, mulVec_smul, mulVec_smul, wave, both_hands q wave, smul_add, smul_comm x, smul_comm y]

end E8Transitions.NoTwist
