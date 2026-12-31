import E8Transitions.SilentLight
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Does the plane of light turn on its way?

Light with a plane is the sum of a wave that turns to the left and one that turns to the right. If the two have different rates, the plane turns on the way. The sky may show such a turn, `0.28` degrees by one count (cosmic birefringence, Minami and Komatsu 2020 and later). This is a test and no input.

* `legs`: the flux of a wave through a triangle, with each link read at its middle. The triangle taken the other way round has the conjugate (`turned`).
* `bill_real`: so the bill of all triangles has no imaginary part, for each momentum, long or short.
* `both_hands`: **a wave and its mirror wave have the same rate.** So the plane of light on the silent links does not turn at all.
* `plane_kept`: two such waves together keep their form, up to one common factor.
* `two_waves`: **why the two planes of light have one rate at each momentum** (`corner` and `edges`). The six links are the six edges of a tetrahedron, with the corners `0, (0,1,1), (1,0,1), (1,1,0)`. A wave is a pair of numbers on the corners, `u_i k_j − u_j k_i`. Here `u` has the value `μ` under the matrix of the cosines, and `k` has the value zero. That matrix is made of two vectors only (`gram`), so there are two such `k`, and the rate `8 − 2μ` does not see which one is taken. (Codex found this by number.)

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

/-! ## Two waves with one rate -/

/-- The half phase at the four corners of the tetrahedron. -/
def corner (q : Fin 3 → ℝ) : Fin 4 → ℝ := ![0, half q 0, half q 1, half q 2]

/-- The two ends of each link. -/
def edges : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (2, 3), (1, 3), (1, 2)]

/-- The link from corner to corner has the difference of the phases. -/
theorem half_edges (q : Fin 3 → ℝ) (a : Fin 6) : half q a = corner q (edges a).2 - corner q (edges a).1 := by
  fin_cases a <;> simp [half, corner, edges, six, Fin.sum_univ_three] <;> ring

/-- The matrix of the cosines is made of two vectors. -/
theorem gram (f : Fin 4 → ℝ) (i j : Fin 4) : Real.cos (f i - f j) = Real.cos (f i) * Real.cos (f j) + Real.sin (f i) * Real.sin (f j) := Real.cos_sub _ _

/-- The bill in real numbers. -/
def realBill (f : Fin 4 → ℝ) (v : Fin 6 → ℝ) : Fin 6 → ℝ := ![
  4 * v 0 + 2 * (-Real.cos (f 1 - f 2) * v 1 - Real.cos (f 1 - f 3) * v 2 + Real.cos (f 0 - f 2) * v 5 + Real.cos (f 0 - f 3) * v 4),
  4 * v 1 + 2 * (-Real.cos (f 1 - f 2) * v 0 - Real.cos (f 2 - f 3) * v 2 - Real.cos (f 0 - f 1) * v 5 + Real.cos (f 0 - f 3) * v 3),
  4 * v 2 + 2 * (-Real.cos (f 1 - f 3) * v 0 - Real.cos (f 2 - f 3) * v 1 - Real.cos (f 0 - f 1) * v 4 - Real.cos (f 0 - f 2) * v 3),
  4 * v 3 + 2 * (Real.cos (f 0 - f 3) * v 1 - Real.cos (f 0 - f 2) * v 2 - Real.cos (f 1 - f 2) * v 4 + Real.cos (f 1 - f 3) * v 5),
  4 * v 4 + 2 * (Real.cos (f 0 - f 3) * v 0 - Real.cos (f 0 - f 1) * v 2 - Real.cos (f 1 - f 2) * v 3 - Real.cos (f 2 - f 3) * v 5),
  4 * v 5 + 2 * (Real.cos (f 0 - f 2) * v 0 - Real.cos (f 0 - f 1) * v 1 + Real.cos (f 1 - f 3) * v 3 - Real.cos (f 2 - f 3) * v 4)]

/-- **The bill of the triangles is this one.** -/
theorem bill_is (q : Fin 3 → ℝ) (v : Fin 6 → ℝ) : (bill q *ᵥ fun a => (v a : ℂ)) = fun a => (realBill (corner q) v a : ℂ) := by
  have h3 : half q 3 = half q 2 - half q 1 := half_edges q 3
  have h4 : half q 4 = half q 2 - half q 0 := half_edges q 4
  have h5 : half q 5 = half q 1 - half q 0 := half_edges q 5
  have ez (x : ℝ) : (Real.cos x : ℂ) = (Complex.exp ((x : ℂ) * Complex.I) + (Complex.exp ((x : ℂ) * Complex.I))⁻¹) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, ← Complex.exp_neg, neg_mul]
  have en (x : ℝ) : Complex.exp (-(x : ℂ) * Complex.I) = (Complex.exp ((x : ℂ) * Complex.I))⁻¹ := by rw [neg_mul, Complex.exp_neg]
  have ed (x y : ℝ) : Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) = Complex.exp ((x : ℂ) * Complex.I) * (Complex.exp ((y : ℂ) * Complex.I))⁻¹ := by
    rw [Complex.ofReal_sub, sub_mul, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg]
  have n0 := Complex.exp_ne_zero ((half q 0 : ℂ) * Complex.I)
  have n1 := Complex.exp_ne_zero ((half q 1 : ℂ) * Complex.I)
  have n2 := Complex.exp_ne_zero ((half q 2 : ℂ) * Complex.I)
  have plain (a b : Fin 6) : bill q a b = ∑ t, (back q t a * legs q t b + legs q t a * back q t b) := by
    unfold bill
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← turned, turned q t a, star_star]
  ext a
  simp only [mulVec, dotProduct, plain, realBill, corner]
  have E3 := ed (half q 2) (half q 1)
  have E4 := ed (half q 2) (half q 0)
  have E5 := ed (half q 1) (half q 0)
  rw [← h3] at E3
  rw [← h4] at E4
  rw [← h5] at E5
  simp only [legs, back, en, Fin.sum_univ_four, Fin.sum_univ_six, triangle]
  have c3 : Real.cos (half q 1 - half q 2) = Real.cos (half q 3) := by rw [h3, ← Real.cos_neg, neg_sub]
  have c4 : Real.cos (half q 0 - half q 2) = Real.cos (half q 4) := by rw [h4, ← Real.cos_neg, neg_sub]
  have c5 : Real.cos (half q 0 - half q 1) = Real.cos (half q 5) := by rw [h5, ← Real.cos_neg, neg_sub]
  have z0 := ez (half q 0); have z1 := ez (half q 1); have z2 := ez (half q 2)
  have z3 := ez (half q 3); have z4 := ez (half q 4); have z5 := ez (half q 5)
  rw [E3] at z3; rw [E4] at z4; rw [E5] at z5
  fin_cases a <;>
    simp [c3, c4, c5, -Complex.ofReal_cos, z0, z1, z2, z3, z4, z5, E3, E4, E5] <;>
    generalize Complex.exp ((half q 0 : ℂ) * Complex.I) = A at * <;>
    generalize Complex.exp ((half q 1 : ℂ) * Complex.I) = B at * <;>
    generalize Complex.exp ((half q 2 : ℂ) * Complex.I) = C at * <;>
    field_simp <;> ring

/-- A pair of numbers on the corners gives one on each edge. -/
def wedge (u k : Fin 4 → ℝ) (a : Fin 6) : ℝ := u (edges a).1 * k (edges a).2 - u (edges a).2 * k (edges a).1

/-- **Each `k` with the value zero gives a wave with the rate `8 − 2μ`.** There are two of them, so there are two waves. -/
theorem two_waves (f u k : Fin 4 → ℝ) (μ : ℝ) (hu : ∀ i, ∑ j, Real.cos (f i - f j) * u j = μ * u i) (hk : ∀ i, ∑ j, Real.cos (f i - f j) * k j = 0) :
    realBill f (wedge u k) = fun a => (8 - 2 * μ) * wedge u k a := by
  have c (i j : Fin 4) : Real.cos (f i - f j) = Real.cos (f j - f i) := by rw [← Real.cos_neg, neg_sub]
  simp only [Fin.sum_univ_four] at hu hk
  have u0 := hu 0; have u1 := hu 1; have u2 := hu 2; have u3 := hu 3
  have k0 := hk 0; have k1 := hk 1; have k2 := hk 2; have k3 := hk 3
  simp only [sub_self, Real.cos_zero, c 1 0, c 2 0, c 3 0, c 2 1, c 3 1, c 3 2] at u0 u1 u2 u3 k0 k1 k2 k3
  ext a
  fin_cases a <;> simp [realBill, wedge, edges]
  · linear_combination (-2) * (k 1 * u0 - u 1 * k0 + u 0 * k1 - k 0 * u1)
  · linear_combination (-2) * (k 2 * u0 - u 2 * k0 + u 0 * k2 - k 0 * u2)
  · linear_combination (-2) * (k 3 * u0 - u 3 * k0 + u 0 * k3 - k 0 * u3)
  · linear_combination (-2) * (k 3 * u2 - u 3 * k2 + u 2 * k3 - k 2 * u3)
  · linear_combination (-2) * (k 3 * u1 - u 3 * k1 + u 1 * k3 - k 1 * u3)
  · linear_combination (-2) * (k 2 * u1 - u 2 * k1 + u 1 * k2 - k 1 * u2)

end E8Transitions.NoTwist
