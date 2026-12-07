import PMConstants.LinkMass
import PMConstants.CarrierActions

/-!
# The weak action on the sign pair

`CarrierActions.same_axis_iff`: two carriers share an axis exactly when they are equal or
sign-exchanged, so a refresh that keeps the reference's axis acts on the sign pair. Its moves on
the pair are the exchange (`exch`, the sign exchange) and the relative phase of the two members
(`phase`: each member is a record that keeps its own phase). A refresh is an update `exp(-i tau H)`
with `H` Hermitian, continuous in `tau`.

* `comm_is_third`: the commutator of the two moves is the third generator `sigY`. So the moves
  close on `exch`, `sigY`, `phase`: the Pauli matrices, the Lie algebra `su(2)`.
* `pair_generator`: every Hermitian generator on the pair is `x exch + y sigY + z phase + w 1`.
  The traceless part is `su(2)`; the trace part is one overall phase, the hypercharge's
  (`ReferenceAxis.bl_unique`, counted separately).
* `transport_form`: so every Hermitian generator on the pair is `LinkMass.thetaY`'s form
  `(g/2) W·sigma + (g'/2) Y B`, for any nonzero normalizations. The form is not put in by hand; the
  normalizations `g/2`, `g'/2` are the stiffness per unit charge (PMConstants TODO).

Reading: the two members of the pair keep independent phases (each is its own record).
-/

noncomputable section
namespace PMConstants.WeakPair
open Matrix

abbrev Pair := Matrix (Fin 2) (Fin 2) ℂ

/-- The exchange of the two members of the pair. -/
def exch : Pair := !![0, 1; 1, 0]

/-- The relative phase of the two members. -/
def phase : Pair := !![1, 0; 0, -1]

/-- The third generator. -/
def sigY : Pair := !![0, -Complex.I; Complex.I, 0]

/-- **The two moves close on a third.** `[phase, exch] = 2i sigY`. -/
theorem comm_is_third : phase * exch - exch * phase = (2 * Complex.I) • sigY := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [phase, exch, sigY, Complex.ext_iff] <;>
    (try norm_num)

/-- **Every Hermitian generator on the pair** is a real combination of the three moves and the
identity. -/
theorem pair_generator (H : Pair) (hH : H.IsHermitian) :
    ∃ x y z w : ℝ, H = (x : ℂ) • exch + (y : ℂ) • sigY + (z : ℂ) • phase + (w : ℂ) • (1 : Pair) := by
  have h00 : star (H 0 0) = H 0 0 := hH.apply 0 0
  have h11 : star (H 1 1) = H 1 1 := hH.apply 1 1
  have h01 : star (H 1 0) = H 0 1 := hH.apply 0 1
  have r00 : (H 0 0).im = 0 := by
    have := congrArg Complex.im h00
    simp at this
    linarith
  have r11 : (H 1 1).im = 0 := by
    have := congrArg Complex.im h11
    simp at this
    linarith
  refine ⟨(H 1 0).re, (H 1 0).im, ((H 0 0).re - (H 1 1).re) / 2, ((H 0 0).re + (H 1 1).re) / 2, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [exch, sigY, phase, ← h01] <;> linarith [r00, r11]

theorem thetaY_pauli (g gp Y W₁ W₂ W₃ B : ℝ) :
    LinkMass.thetaY g gp Y W₁ W₂ W₃ B =
      ((g/2 * W₁ : ℝ) : ℂ) • !![0, 1; 1, 0] + ((g/2 * W₂ : ℝ) : ℂ) • !![0, -Complex.I; Complex.I, 0] +
      ((g/2 * W₃ : ℝ) : ℂ) • !![1, 0; 0, -1] + ((gp/2 * Y * B : ℝ) : ℂ) • (1 : Pair) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [LinkMass.thetaY] <;> ring

/-- **The transport form.** For any nonzero normalizations, every Hermitian generator on the pair
is `LinkMass.thetaY` for some fields `W₁, W₂, W₃, B`. -/
theorem transport_form (g gp Y : ℝ) (hg : g ≠ 0) (hgp : gp ≠ 0) (hY : Y ≠ 0) (H : Pair)
    (hH : H.IsHermitian) : ∃ W₁ W₂ W₃ B : ℝ, H = LinkMass.thetaY g gp Y W₁ W₂ W₃ B := by
  obtain ⟨x, y, z, w, rfl⟩ := pair_generator H hH
  refine ⟨2 * x / g, 2 * y / g, 2 * z / g, 2 * w / (gp * Y), ?_⟩
  have e : ∀ u : ℝ, g / 2 * (2 * u / g) = u := fun u => by
    rw [show g / 2 * (2 * u / g) = u * (g / g) by ring, div_self hg, mul_one]
  have eB : gp / 2 * Y * (2 * w / (gp * Y)) = w := by
    rw [show gp / 2 * Y * (2 * w / (gp * Y)) = w * ((gp * Y) / (gp * Y)) by ring,
      div_self (mul_ne_zero hgp hY), mul_one]
  rw [thetaY_pauli, e, e, e, eB]
  rfl

end PMConstants.WeakPair
