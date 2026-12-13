import Mathlib.Tactic

/-!
# Coleman–Glashow holds for every one-body plus pairwise rule

The isospin test of HadronsSubstrate TODO §2: `Ξ⁻ − Ξ⁰ = (Σ⁻ − Σ⁺) − (n − p)` (data `6.85` against
`6.79` MeV). Take any baryon mass that is a sum of one-body terms `a q` (content, self-energy)
and pair terms `b q q'` (spin, electromagnetism, any pair price) over its three quarks, each listed
in the order `u, d, s`. Then the relation holds exactly (`coleman_glashow`).

So the relation cannot select among pairwise rules: content per quark, the pair spin price
(`SpinFlip`) and the electromagnetic pair energy all pass it (HadronsSubstrate TODO §0, item 6). It tests
only terms that are not sums over pairs (three-body terms, or a rest that depends on the whole).

The decuplet's isospin steps obey one relation for the same rules (`decuplet_third_difference`):
`Δ⁻ − 3Δ⁰ + 3Δ⁺ − Δ⁺⁺ = 0`. So of the three steps a pairwise rule fixes two; the third difference
tests non-pairwise terms, and the two steps test the pair rule itself (HadronsSubstrate TODO §0, item 6).
-/

namespace HadronsSubstrate.ColemanGlashow

/-- A baryon mass from one-body terms `a` and pair terms `b`, quarks listed in a fixed order. -/
def pairMass {F : Type*} (a : F → ℝ) (b : F → F → ℝ) (x y z : F) : ℝ :=
  a x + a y + a z + b x y + b x z + b y z

/-- **Coleman–Glashow** for every one-body plus pairwise rule: with `p = uud`, `n = udd`,
`Σ⁺ = uus`, `Σ⁻ = dds`, `Ξ⁰ = uss`, `Ξ⁻ = dss`. -/
theorem coleman_glashow {F : Type*} (a : F → ℝ) (b : F → F → ℝ) (u d s : F) :
    pairMass a b d s s - pairMass a b u s s =
      (pairMass a b d d s - pairMass a b u u s) - (pairMass a b u d d - pairMass a b u u d) := by
  unfold pairMass
  ring

/-- **Decuplet isospin steps**: for every one-body plus pairwise rule, the third difference of
`Δ⁺⁺ = uuu`, `Δ⁺ = uud`, `Δ⁰ = udd`, `Δ⁻ = ddd` vanishes. -/
theorem decuplet_third_difference {F : Type*} (a : F → ℝ) (b : F → F → ℝ) (u d : F) :
    pairMass a b d d d - 3 * pairMass a b u d d + 3 * pairMass a b u u d - pairMass a b u u u = 0 := by
  unfold pairMass
  ring

end HadronsSubstrate.ColemanGlashow
