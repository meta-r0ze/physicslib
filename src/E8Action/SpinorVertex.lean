import E8Action.NativeExternal
import E8Action.FiniteVertex

/-!
# The conserved spinor vertex of a wall block

`FiniteVertex.ward` gives the conserved finite-`q` vertex of the scalar link Laplacian. The muon and
electron are wall modes of the fermion line; one wall's block at momentum `k` is a matrix `H k`.
Gauging its hops with a link phase gives the electromagnetic vertex between `k` and `k + q`, and
the contracted vertex is the block's finite difference `H (k + q) − H k`. This module states the
Ward identity for any block function; the aligned-root line's block and its vertex gap are in
ParticleSubstrate `RootVertex`.

* `propagator_ward`: with `S(k) = (z − H(k))⁻¹`, exactly `S(k + q) · (H(k + q) − H(k)) · S(k) =
  S(k + q) − S(k)`. A photon of momentum `q` inserted in an internal wall line is the difference
  of that line at the two momenta.
* `coeff_gap`: `2 sin(t/2) cos w` is `t` up to `|t|³/24 + |t| w²/2` (the per-root vertex
  coefficient).
* `alpha_entry_bound`: every entry of `αⱼ` has modulus at most one.

So the one-loop vertex and self-energy integrands obey the Ward–Takahashi identity at every
loop momentum, including momenta near the cutoff. The cancellation `Z₁ = Z₂` therefore holds on
the substrate itself, not only in the continuum limit. The density component `J 0 = 1` needs no
correction: the update conserves the norm.
-/

noncomputable section
namespace E8Action.SpinorVertex
open Real ConcreteFermion Matrix

/-- **The vertex coefficient.** `2 sin(q/2) cos w` is `q` up to `|q|³/24 + |q| w²/2`. -/
theorem coeff_gap (q w : ℝ) :
    |2 * sin (q / 2) * cos w - q| ≤ |q| ^ 3 / 24 + |q| * w ^ 2 / 2 := by
  have hs : |sin (q / 2) - q / 2| ≤ |q / 2| ^ 3 / 6 := by
    rw [abs_sub_comm]; exact abs_sub_sin_le _
  have hc : |cos w - 1| ≤ w ^ 2 / 2 := by
    have h1 := one_sub_sq_div_two_le_cos (x := w)
    have h2 := cos_le_one w
    rw [abs_le]; constructor <;> linarith
  have hcos : |cos w| ≤ 1 := abs_cos_le_one w
  have e : 2 * sin (q / 2) * cos w - q =
      2 * (sin (q / 2) - q / 2) * cos w + q * (cos w - 1) := by ring
  rw [e]
  calc |2 * (sin (q / 2) - q / 2) * cos w + q * (cos w - 1)|
      ≤ |2 * (sin (q / 2) - q / 2) * cos w| + |q * (cos w - 1)| := abs_add_le _ _
    _ = 2 * |sin (q / 2) - q / 2| * |cos w| + |q| * |cos w - 1| := by
        rw [abs_mul, abs_mul, abs_mul, abs_two]
    _ ≤ 2 * (|q / 2| ^ 3 / 6) * 1 + |q| * (w ^ 2 / 2) := by
        gcongr
    _ = |q| ^ 3 / 24 + |q| * w ^ 2 / 2 := by
        rw [abs_div, abs_two]; ring

lemma alpha_entry_bound (j : Fin 3) (a b : Fin 4) : ‖alpha j a b‖ ≤ 1 := by
  fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [alpha]

/-- The wall propagator of the block function `H` at complex energy `z`. -/
def prop (H : (Fin 3 → ℝ) → Spin) (z : ℂ) (k : Fin 3 → ℝ) : Spin := (z • (1 : Spin) - H k)⁻¹

/-- **Ward–Takahashi identity for the propagator, exact at finite `q`.** Inserting the
contracted vertex `H (k + q) − H k` between the two propagators gives their difference. -/
theorem propagator_ward (H : (Fin 3 → ℝ) → Spin) (z : ℂ) (k q : Fin 3 → ℝ)
    (hA : IsUnit (z • (1 : Spin) - H (k + q)).det)
    (hB : IsUnit (z • (1 : Spin) - H k).det) :
    prop H z (k + q) * (H (k + q) - H k) * prop H z k = prop H z (k + q) - prop H z k := by
  set A := z • (1 : Spin) - H (k + q)
  set B := z • (1 : Spin) - H k
  have hBA : B - A = H (k + q) - H k := by simp only [A, B]; abel
  have hAinv : A⁻¹ * A = 1 := nonsing_inv_mul A hA
  have hBinv : B * B⁻¹ = 1 := mul_nonsing_inv B hB
  simp only [prop]
  change A⁻¹ * (H (k + q) - H k) * B⁻¹ = A⁻¹ - B⁻¹
  rw [← hBA, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hBinv, Matrix.mul_one,
    hAinv, Matrix.one_mul]

end E8Action.SpinorVertex
