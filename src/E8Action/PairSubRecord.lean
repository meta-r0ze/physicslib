import PersistenceMechanics.PairStates
import PersistenceMechanics.StateIdentity
import PersistenceMechanics.ReversibleEncoding
import E8Action.PairSpin

/-!
# The aligned pair as a sub-record: what one spin flip costs in a hadron

An aligned (spin-1) pair holds one orientation; a spin-0 pair holds none (`PairSpin`). Inside a
composite the pair is a proposed sub-record (Paper III's nested rules, one level below the whole): a held
orientation would be re-established every refresh (PersistenceMechanics `StateIdentity`).

**On how many states.** The held orientation's reading is colour-blind: a lone colour has no
invariant readout, and the pair's readout is invariant under the common colour rotation (KA
`ColourMap.lone_colour_no_readout`, `pair_readout_invariant`; cited, not imported). So by
`StateIdentity` every candidate colour state is a valid return (`held_on_all_colours`): 3 for two
quarks (`quark_pair_held_on_three`), 9 for a quark and an antiquark
(`quark_antiquark_held_on_nine`). Colour-blindness (`hblind`) is the one hypothesis; it is KA's
result read on the pair. Two colour singlets have one state (`singletPairStates`). Three quarks
have one antisymmetric colour state (`baryonColourStates`, `baryon_held_on_one`).

**Reservation versus occupation.** Each of the N held states is a distinct record the whole reads
alike, so an injective encoding needs at least N levels (`held_states_need_levels`). Reading a
level as a line reserves N lines. This does not fill them: Capacity Partitioning bounds occupation
by reservation (`occupied_le_reserved`) but does not select the pair's orientation demand.
`flipPrice` retains the proposed product `rᵢ rⱼ`, motivated by a borrowed moment `1/m` reading;
its algebraic identities are not a pillar derivation of that product. The drift, service schedule
and allocation of a multi-line part's orientation record remain open (HadronConstants TODO §2;
`tools/spin_level_occupancy.py`). A single colour-singlet state needs no separating metadata
(`singlet_pair_contact`); the physical contact price is still an application input.

* `baryon_flip`: one light flip in a baryon is `3` lines; `meson_flip`: in a meson, `9` lines;
  `meson_over_baryon`: `3`.
* `delta_minus_nucleon_lines`: Δ − N is `3/2` flips, `9/2` lines.

These conditional counting/encoding statements supply neither an admitted pair execution nor
independence of overlapping pairs. For three parts, colour marginals can share joint state and
pair triplet projectors need not commute. A whole-held orientation is compatible with the same
`StateIdentity` theorem; its candidate state space and demand must be supplied. The canonical
spin-alignment sum is `PairSpin.alignedPairs`, not a count of simultaneous classical pair records.

No fitted input. Comparison (`tools/pair_spin_flip.py`; one line is `69.03` MeV, `r = m_l/m_s =
0.6413` from HadronSubstrate' strange share): one baryon flip `207.1` MeV against spin-averaged
`Σ_b − Λ_b` `206.5` (+0.3%), `Σ_c − Λ_c` `210.5` (−1.6%) and lattice bad − good `ud` `198(4)`;
K* − K `398.4` against `398.0` (+0.1%); ρ − π `621.3` against `637.2` (−2.5%; the pion is the
light pseudoscalar); Δ − N `310.6` against `293.1` Breit–Wigner (+6%); Σ − Λ `74.3` against `77.5`
(−4%); Σ* − Σ `199.2` against `191.4` (+4%); Ξ* − Ξ `199.2` against `215.1` (−7%).
-/

namespace E8Action.PairSubRecord
open PersistenceMechanics.PairStates
open PersistenceMechanics.StateIdentity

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

/-- The exchange-antisymmetric colour states of two quarks. -/
def quarkPairColours : Finset (Fin 3 × Fin 3) := Finset.univ.filter (fun p => p.1 < p.2)

/-- Every colour state of a quark and an antiquark. -/
def quarkAntiquarkColours : Finset (Fin 3 × Fin 3) := Finset.univ

theorem quarkPairColours_card : quarkPairColours.card = quarkPairStates := by decide +kernel
theorem quarkAntiquarkColours_card : quarkAntiquarkColours.card = quarkAntiquarkPairStates := by decide +kernel

/-- **A colour-blind held reading accepts every candidate colour state.** -/
theorem held_on_all_colours {H : Type*} [DecidableEq H] (held : Fin 3 × Fin 3 → H)
    (cands : Finset (Fin 3 × Fin 3)) (r : Fin 3 × Fin 3) (hr : r ∈ cands)
    (hblind : ∀ c ∈ cands, held c = held r) :
    validReturns held cands r = cands :=
  PersistenceMechanics.StateIdentity.constant_reading_all held cands r hr hblind

theorem quark_pair_held_on_three {H : Type*} [DecidableEq H]
    (held : Fin 3 × Fin 3 → H) (r : Fin 3 × Fin 3) (hr : r ∈ quarkPairColours)
    (hblind : ∀ c ∈ quarkPairColours, held c = held r) :
    (validReturns held quarkPairColours r).card = 3 := by
  rw [held_on_all_colours held quarkPairColours r hr hblind, quarkPairColours_card,
    quarkPairStates_eq]

theorem quark_antiquark_held_on_nine {H : Type*} [DecidableEq H]
    (held : Fin 3 × Fin 3 → H) (r : Fin 3 × Fin 3) (hr : r ∈ quarkAntiquarkColours)
    (hblind : ∀ c ∈ quarkAntiquarkColours, held c = held r) :
    (validReturns held quarkAntiquarkColours r).card = 9 := by
  rw [held_on_all_colours held quarkAntiquarkColours r hr hblind, quarkAntiquarkColours_card,
    quarkAntiquarkPairStates_eq]

/-- Three quarks: the antisymmetric colour states, `3.choose 3 = 1` (the three-colour singlet;
HadronSubstrate `AxialCount` uses the same antisymmetry). -/
def baryonColourStates : ℕ := exclusiveStates colours 3

theorem baryonColourStates_eq : baryonColourStates = 1 := by decide

/-- The antisymmetric colour states of three quarks, as ordered triples. -/
def baryonColours : Finset (Fin 3 × Fin 3 × Fin 3) :=
  Finset.univ.filter (fun p => p.1 < p.2.1 ∧ p.2.1 < p.2.2)

theorem baryonColours_card : baryonColours.card = baryonColourStates := by decide +kernel

/-- **A colour-blind reading of a baryon whole has one valid return.** With "held once per valid
return" (ParticleConstants `MassHop.held_return_counts`) the charged baryon's electric reading
is paid once; a q q̄ meson's nine times (`quark_antiquark_held_on_nine`). -/
theorem baryon_held_on_one {H : Type*} [DecidableEq H]
    (held : Fin 3 × Fin 3 × Fin 3 → H) (r : Fin 3 × Fin 3 × Fin 3) (hr : r ∈ baryonColours)
    (hblind : ∀ c ∈ baryonColours, held c = held r) :
    (validReturns held baryonColours r).card = 1 := by
  rw [PersistenceMechanics.StateIdentity.constant_reading_all held baryonColours r hr hblind,
    baryonColours_card, baryonColourStates_eq]

/-- **The price per spin unit** `σᵢ·σⱼ` with full lines: a quarter of a flip (one flip is `4` units,
`PairSpin.flip_units`). A spin-0 pair (`−3` units) is credited, an aligned one (`+1`) pays: the
signed form, as the atomic contact term is signed in `S₁·S₂` (PMAtoms `Hyperfine`). Within one
flavor content only flips matter; across contents the credit of the spin-0 pairs does
(HadronConstants `SpinFlip`). -/
noncomputable def unitPrice (states : ℕ) (line rᵢ rⱼ : ℝ) : ℝ := (states : ℝ) * line * rᵢ * rⱼ / 4

/-- **The proposed price of one flip**: reserved lines times the product reading
`rᵢ rⱼ`. The pillars do not derive this occupation fraction. -/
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


/-- **Held states need levels.** On `states` colour states that the whole reads alike, an
injective encoding needs at least `states` metadata levels. -/
theorem held_states_need_levels (states : ℕ) {Q M : Type*} [Fintype M] [DecidableEq Q]
    (q : Fin states → Q) (m : Fin states → M) (a : Q)
    (hmerge : ∀ x, q x = a)
    (hinj : Function.Injective (PersistenceMechanics.ReversibleEncoding.encode q m)) :
    states ≤ Fintype.card M := by
  simpa using PersistenceMechanics.ReversibleEncoding.levels_needed q m a hmerge hinj

/-- **A meson needs nine levels.** -/
theorem meson_needs_nine {Q M : Type*} [Fintype M] [DecidableEq Q]
    (q : Fin quarkAntiquarkPairStates → Q) (m : Fin quarkAntiquarkPairStates → M) (a : Q)
    (hmerge : ∀ x, q x = a)
    (hinj : Function.Injective (PersistenceMechanics.ReversibleEncoding.encode q m)) :
    (9 : ℕ) ≤ Fintype.card M := by
  have h := held_states_need_levels quarkAntiquarkPairStates q m a hmerge hinj
  rwa [quarkAntiquarkPairStates_eq] at h

/-- **A baryon needs three levels.** -/
theorem baryon_needs_three {Q M : Type*} [Fintype M] [DecidableEq Q]
    (q : Fin quarkPairStates → Q) (m : Fin quarkPairStates → M) (a : Q)
    (hmerge : ∀ x, q x = a)
    (hinj : Function.Injective (PersistenceMechanics.ReversibleEncoding.encode q m)) :
    (3 : ℕ) ≤ Fintype.card M := by
  have h := held_states_need_levels quarkPairStates q m a hmerge hinj
  rwa [quarkPairStates_eq] at h

/-- **A singlet pair needs no level.** One held state remains a contact share. -/
theorem singlet_pair_contact {Q M : Type*} (q : Fin singletPairStates → Q)
    (m : Fin singletPairStates → M) :
    Function.Injective (PersistenceMechanics.ReversibleEncoding.encode q m) := by
  have hunique : Unique (Fin singletPairStates) := by
    rw [singletPairStates_eq]; infer_instance
  exact @PersistenceMechanics.ReversibleEncoding.one_state_no_metadata
    (Fin singletPairStates) Q M hunique q m



end E8Action.PairSubRecord
