import E8Transitions.LinkPair

/-!
# What a hop writes on a link when the link takes momentum

`Current.velocity` reads the current of a wave that keeps its momentum, and sees no spin in it. Here the wave goes from the momentum `−p` to `p`, and the link takes the rest.

* `magnetic`: **then the write turns the spin.** The two parts across the way are `−i J σ_z` and `i J σ_y`, with `J` the odd part of the hop over the rate. They are zero at rest.
* `exchange`: a second quark that reads this link gives a price at second order, with this sign.
* `colour`: the product of the two colours is `−2/3` for a pair in a whole of three, and `−4/3` for a quark and an antiquark.
* `contact`: so spins alike cost more in both, and in a meson two times as much as in a pair of a baryon.

**The signs are right and the size is small.** By number (`tools/spin_contact.py`) the gap from the nucleon to the Δ is about `4 · 10⁻⁵` for a tick, and the row has `14.1`. That number takes both quarks at one place, a weak field with no colour of its own, and a field that follows at once. `HadronAction.SpinRoom` has a bound with none of these.

**Premises.** The two waves meet a response of the link of the same positive size for each direction. The antiquark writes with the conjugate colour. `contact` compares equal waves.
-/

noncomputable section
namespace E8Transitions.SpinWrite
open Matrix E8Action.ConcreteFermion SilentPair LinkPair

/-- A field transferring 2p from -p to p samples the mean matter
momentum zero on the midpoint links. -/
def entry (m p : ℝ) (a : Fin 3) (i j : Fin 2) :=
  star (upper m p i) ⬝ᵥ (vertex a 0 *ᵥ upper m (-p) j)

theorem even (m p : ℝ) : omega m (-p) = omega m p := by
  simp [OpenRoom.axis_rate, OpenRoom.square]

theorem magnetic {m : ℝ} (hm : 0 < m) (p : ℝ) (i j : Fin 2) :
    entry m p 1 i j = -(A 0 : ℂ) * Complex.I * ((odd p / omega m p : ℝ) : ℂ) *
       (if i = j then if i = 0 then 1 else -1 else 0) ∧
    entry m p 2 i j = (A 0 : ℂ) * ((odd p / omega m p : ℝ) : ℂ) *
       (if i = j then 0 else if i = 0 then 1 else -1) := by
  have hs : size m (-p) = size m p := by simp [size,even,evn]
  have he : evn m (-p) = evn m p := by simp [evn]
  have ho : odd (-p) = -odd p := by simp [odd]
  have h : (4:ℂ) * size m p ^ 2 * (omega m p + evn m p) * odd p =
      ((odd p / omega m p : ℝ) : ℂ) := by
    norm_cast
    apply (eq_div_iff (omega_pos hm p).ne').2
    linear_combination odd p * size_square hm p
  rw [← h]
  fin_cases i <;> fin_cases j <;> constructor <;>
    simp [entry,(transverse 0).1,(transverse 0).2,upper,hs,he,ho,even,
      alpha,mulVec,dotProduct,Fin.sum_univ_four] <;> ring

/-- Two orders with intermediate excess w. The second source has
opposite transfer. The shared factor is the squared mode amplitude. -/
theorem exchange (u J w : ℝ) :
    2 * (Complex.I * (u*J : ℝ)) * (-Complex.I * (u*J : ℝ)) / (-(w:ℂ)) =
    -2 * (u:ℂ)^2 * (J:ℂ)^2 / w := by
  push_cast
  rw [div_neg_eq_neg_div, ← neg_div]
  congr 1
  linear_combination 2*(u:ℂ)^2*(J:ℂ)^2 * Complex.I_sq

/-- Cross term in the square of the total colour. The two quarks
carry the third's conjugate. A neutral pair has zero total. -/
theorem colour (qq qa : ℝ)
    (third : 4/3 + 4/3 + 2*qq = 4/3)
    (neutral : 4/3 + 4/3 + 2*qa = 0) :
    qq = -2/3 ∧ qa = -4/3 := by constructor <;> linarith

/-- For equal positive static response per spin component, compare
triplet (+1) against singlet (-3) in the two colour sectors. -/
theorem contact (r : ℝ) (positive : 0 < r) :
    let gap := fun c : ℝ => -c*r*1 - (-c*r*(-3))
    0 < gap (-2/3) ∧ gap (-4/3) = 2 * gap (-2/3) := by
  dsimp
  constructor <;> linarith

end E8Transitions.SpinWrite
