import PersistenceMechanics.PairStates
import PMAction.PairSpin

/-!
# The aligned pair as a sub-record: what one spin flip costs in a hadron

An aligned (spin-1) pair holds one orientation; a spin-0 pair holds none (`PairSpin`). Inside a
composite the pair is a sub-record (Paper III's nested rules, one level below the whole): its held
orientation is re-established every refresh (PersistenceMechanics `StateIdentity`).

**On how many states.** The pair does not hold its colour state: a colour has no invariant
reading alone (KA `ColourMap.lone_colour_no_readout`), and the whole's singlet is a constraint on
the whole, not a reading the pair holds. An unheld reading leaves every candidate valid
(`StateIdentity.no_reading_all`), so the orientation is held on every colour state of the pair that
exchange does not exclude (`PersistenceMechanics.PairStates`):

* two quarks (identical colour triplets; space and spin–flavour symmetric in the ground state, so
  colour antisymmetric): `C(3, 2) = 3` states (`quarkPairStates`);
* a quark and an antiquark (never identical): `3 · 3 = 9` (`quarkAntiquarkPairStates`);
* two colour singlets (nucleons in one link): `1 · 1 = 1` (`singletPairStates`).

**At what price per state.** [Reading: a hadron's binding lines are full (PMHadrons `MesonLines`:
the charged mesons' and the nucleon's), so each held state needs a line of its own, `πΔ` electron
masses per tick (PMAction `ModeRecord.single_line_iff`).] A part's held orientation is its moment,
which scales as `1/m` (PMHadrons `MagneticShare`), so a pair's price carries `rᵢ rⱼ`, each part's
light mass over its own mass (`flipPrice`). An atom's binding fits inside one line
(PMAtoms `HydrogenInterface.binding_in_one_line`): there the flip is a contact share of a line
(PMAtoms `Hyperfine`), not whole lines; so is a nuclear link's.

* `baryon_flip`: one light flip in a baryon is `3` lines; `meson_flip`: in a meson, `9` lines;
  `meson_over_baryon`: `3`.
* `delta_minus_nucleon_lines`: Δ − N is `3/2` flips, `9/2` lines.

No fitted input. Comparison (`tools/pair_spin_flip.py`; one line is `69.03` MeV, `r = m_l/m_s =
0.6413` from PMHadrons' strange share): one baryon flip `207.1` MeV against spin-averaged
`Σ_b − Λ_b` `206.5` (+0.3%), `Σ_c − Λ_c` `210.5` (−1.6%) and lattice bad − good `ud` `198(4)`;
K* − K `398.4` against `398.0` (+0.1%); ρ − π `621.3` against `637.2` (−2.5%; the pion is the
light pseudoscalar); Δ − N `310.6` against `293.1` Breit–Wigner (+6%); Σ − Λ `74.3` against `77.5`
(−4%); Σ* − Σ `199.2` against `191.4` (+4%); Ξ* − Ξ `199.2` against `215.1` (−7%).
-/

namespace PMAction.PairSubRecord
open PersistenceMechanics.PairStates

/-- Colour states of one part. -/
def colours : ℕ := 3

/-- Two quarks: the antisymmetric colour states. -/
def quarkPairStates : ℕ := antisymmetricStates colours
/-- A quark and an antiquark: every colour state. -/
def quarkAntiquarkPairStates : ℕ := unlikeStates colours
/-- Two colour singlets. -/
def singletPairStates : ℕ := unlikeStates 1

theorem quarkPairStates_eq : quarkPairStates = 3 := by decide
theorem quarkAntiquarkPairStates_eq : quarkAntiquarkPairStates = 9 := by decide
theorem singletPairStates_eq : singletPairStates = 1 := by decide

/-- **The price per spin unit** `σᵢ·σⱼ` with full lines: a quarter of a flip (one flip is `4` units,
`PairSpin.flip_units`). A spin-0 pair (`−3` units) is credited, an aligned one (`+1`) pays: the
signed form, as the atomic contact term is signed in `S₁·S₂` (PMAtoms `Hyperfine`). Within one
flavour content only flips matter; across contents the credit of the spin-0 pairs does
(PMHadrons `SpinFlip`). -/
noncomputable def unitPrice (states : ℕ) (line rᵢ rⱼ : ℝ) : ℝ := (states : ℝ) * line * rᵢ * rⱼ / 4

/-- **The price of one flip** with full lines: one line per held state, scaled by the parts' mass
ratios `rᵢ = m_l/mᵢ`. -/
def flipPrice (states : ℕ) (line rᵢ rⱼ : ℝ) : ℝ := (states : ℝ) * line * rᵢ * rⱼ

theorem flipPrice_eq_four_units (states : ℕ) (line rᵢ rⱼ : ℝ) :
    flipPrice states line rᵢ rⱼ = 4 * unitPrice states line rᵢ rⱼ := by
  unfold flipPrice unitPrice; ring

theorem baryon_flip (line : ℝ) : flipPrice quarkPairStates line 1 1 = 3 * line := by
  simp [flipPrice, quarkPairStates_eq]

theorem meson_flip (line : ℝ) : flipPrice quarkAntiquarkPairStates line 1 1 = 9 * line := by
  simp [flipPrice, quarkAntiquarkPairStates_eq]

theorem meson_over_baryon (line : ℝ) :
    flipPrice quarkAntiquarkPairStates line 1 1 = 3 * flipPrice quarkPairStates line 1 1 := by
  rw [baryon_flip, meson_flip]; ring

/-- **Δ − N in lines**: `3/2` light flips at `3` lines each. -/
theorem delta_minus_nucleon_lines (line : ℝ) :
    ((PairSpin.alignedPairs 3 3 - PairSpin.alignedPairs 1 3 : ℚ) : ℝ) *
      flipPrice quarkPairStates line 1 1 = 9 / 2 * line := by
  rw [PairSpin.delta_minus_nucleon, baryon_flip]; push_cast; ring

end PMAction.PairSubRecord
