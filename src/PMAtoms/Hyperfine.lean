import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# The spin-spin contact term: hydrogen, muonium and positronium hyperfine

A bound pair of spin-half parts holds its spin pattern pair by pair (E8Action `PairSpin`): an
aligned (spin-1) pair holds one orientation, an anti-aligned (spin-0) pair none. One flip is
`S₁·S₂` from `−3/4` to `1/4`, a step of one. In an atom the binding fits inside one line
(`HydrogenInterface.binding_in_one_line`), so the held orientation is not a line of its own: it is
the magnetic coupling of the two moments where the parts coincide (the contact term),

  `E_flip = (8π/3) α (g₁/2m₁)(g₂/2m₂) |ψ(0)|²`   (`contactFlip`),

with the ground density `|ψ(0)|² = (α m_red)³/π` (`bohrDensity`, from `Hydrogen`'s Bohr radius with
the reduced mass). [Reading: the continuum magnetic-dipole contact, as `Hydrogen` reads the Bohr
levels; the only E8 content is `α`.]

* `positronium_magnetic`: equal masses, `g = 2`: `α⁴m/3`.
* `positronium_flip`: with the triplet's one-photon annihilation `α⁴m/4` (`annihilationFlip`; a
  particle–antiparticle pair with the photon's labels and spin can annihilate virtually), `7α⁴m/12`.
* `hydrogen_flip`: `(8/3) α⁴ μ (m₁/m₂) m₁ (m_red/m₁)³`, `μ` the nucleus's moment in its own
  magnetons. Muonium is the same with `μ = 1`.

Comparison (`tools/hyperfine_contact.py`, leading order against the measured splittings):
positronium `+0.5%`, hydrogen `−0.11%` with the measured `μ_p`, muonium `−0.21%` (the rest are the
known `α⁵` and anomaly terms). With HadronsSubstrate' `μ_p` (core `3`, with the pion cloud `2.716`,
`MagneticShare`) the 21-cm line inherits that moment's `+7%` / `−3%`.

**Why hadrons differ.** A hadron's binding lines are full (HadronsSubstrate `MesonLines`), so the held
orientation of an aligned pair needs whole lines, not a contact share of one: E8Action
`PairSubRecord`. The atomic and nuclear (`pn` link) spin terms stay in this sub-line contact form.
-/

noncomputable section
namespace PMAtoms.Hyperfine

/-- Reduced mass. -/
def reducedMass (m₁ m₂ : ℝ) : ℝ := m₁ * m₂ / (m₁ + m₂)

/-- Ground-state density at coincidence, `(α m_red)³/π`. -/
def bohrDensity (α mred : ℝ) : ℝ := (α * mred) ^ 3 / Real.pi

/-- **The contact flip energy**, `(8π/3) α (g₁/2m₁)(g₂/2m₂) ρ₀`. -/
def contactFlip (α g₁ g₂ m₁ m₂ ρ₀ : ℝ) : ℝ :=
  8 * Real.pi / 3 * α * (g₁ / (2 * m₁)) * (g₂ / (2 * m₂)) * ρ₀

/-- The triplet's one-photon annihilation, `α⁴m/4` (particle–antiparticle pairs only). -/
def annihilationFlip (α m : ℝ) : ℝ := α ^ 4 * m / 4

theorem reducedMass_self {m : ℝ} (hm : m ≠ 0) : reducedMass m m = m / 2 := by
  unfold reducedMass
  have h2 : m + m ≠ 0 := by
    intro h; apply hm; linarith
  field_simp
  ring

/-- **Positronium, magnetic part**: `α⁴m/3`. -/
theorem positronium_magnetic (α : ℝ) {m : ℝ} (hm : m ≠ 0) :
    contactFlip α 2 2 m m (bohrDensity α (reducedMass m m)) = α ^ 4 * m / 3 := by
  rw [reducedMass_self hm]
  unfold contactFlip bohrDensity
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **Positronium**: `7α⁴m/12`. -/
theorem positronium_flip (α : ℝ) {m : ℝ} (hm : m ≠ 0) :
    contactFlip α 2 2 m m (bohrDensity α (reducedMass m m)) + annihilationFlip α m =
      7 * α ^ 4 * m / 12 := by
  rw [positronium_magnetic α hm]
  unfold annihilationFlip
  ring

/-- **Hydrogen-like** (electron of mass `m₁`, `g = 2`; nucleus of mass `m₂` and moment `μ` in its
own magnetons, `g₂ = 2μ`): `(8/3) α⁴ μ (m₁/m₂) m₁ (m_red/m₁)³`. -/
theorem hydrogen_flip (α μ : ℝ) {m₁ m₂ : ℝ} (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0) :
    contactFlip α 2 (2 * μ) m₁ m₂ (bohrDensity α (reducedMass m₁ m₂)) =
      8 / 3 * α ^ 4 * μ * (m₁ / m₂) * m₁ * (reducedMass m₁ m₂ / m₁) ^ 3 := by
  unfold contactFlip bohrDensity
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

end PMAtoms.Hyperfine
