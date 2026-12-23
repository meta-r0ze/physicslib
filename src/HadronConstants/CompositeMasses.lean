import HadronConstants.CompositeTemplate

/-! # Composite mass exports and enclosures
All six values evaluate the same proposed row. The two parameter scans change
only its binding coefficients. Measurement comparisons live in e8p.
-/

noncomputable section
namespace HadronConstants.CompositeMasses
open ParticleAction E8Substrate E8Substrate.E8Values
open HadronSubstrate HadronSubstrate.Units HadronAction.HadronForm CompositeTemplate
export ParticleAction.SharedUnits (me hbarc pi_b a_b)

def proton : ℝ := row Composite.proton
def neutron : ℝ := row Composite.neutron
def pion0 : ℝ := row Composite.pion0
def pionPlus : ℝ := row Composite.pionPlus
def kaon0 : ℝ := row Composite.kaon0
def kaonPlus : ℝ := row Composite.kaonPlus

def protonWith (k j : ℕ) : ℝ :=
  row Composite.proton { proposed Composite.proton with tollLegs := k, marginDivisor := j }

def neutronWith (k j : ℕ) : ℝ :=
  row Composite.neutron { proposed Composite.neutron with tollLegs := k, marginDivisor := j }

local macro "reduce_mass" : tactic => `(tactic| simp only [proton, neutron, pion0, pionPlus, kaon0, kaonPlus, row, template, hold,
    covering, lineCost, strangeStep, rest, reference, binding, margin, chargedReturns_proton,
    chargedReturns_pionPlus, chargedReturns_kaonPlus, Int.cast_sub, Int.cast_natCast, Int.cast_zero, boundary, proposed, inverseD,
    proton_closes, neutron_closes, pion0_open, pionPlus_open, kaon0_open, kaonPlus_open,
    charged_switches.1, charged_switches.2.1, charged_switches.2.2.1, charged_switches.2.2.2.1,
    charged_switches.2.2.2.2.1, charged_switches.2.2.2.2.2, lineParts_proton, lineParts_neutron,
    lineParts_pion0, lineParts_pionPlus, lineParts_kaon0, lineParts_kaonPlus, one_ne_zero,
    ChannelShares.unitShare, ChannelShares.halfTurnShare, ChannelShares.quarkChannels_eq,
    CausalCone.causalCone_eq_sq, Nat.cast_pow, ↓reduceIte, Nat.cast_zero, Nat.cast_one,
    zero_mul, one_mul, div_zero, div_one, sub_zero, add_zero, zero_add])

theorem pion0_pos : 0 < pion0 := by
  reduce_mass
  simp only [E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.sigma_eq,
    E8Substrate.E8Values.nu_eq]
  have hg := E8Substrate.geometricIndex_bounds
  linarith

theorem kaon0_pos : 0 < kaon0 := by
  reduce_mass
  simp only [E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.sigma_eq,
    E8Substrate.E8Values.nu_eq, E8Substrate.E8Values.D_eq]
  have hg := E8Substrate.geometricIndex_bounds; have hp := pi_b
  linarith

theorem kaonPlus_pos : 0 < kaonPlus := by
  reduce_mass
  simp only [E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.sigma_eq,
    E8Substrate.E8Values.D_eq]
  have hg := E8Substrate.geometricIndex_bounds; have hp := pi_b; have ha := a_b
  have hs : (0.7071067811 : ℝ) < 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 < 0.7071067812 := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hpos := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)
    constructor
    · rw [lt_div_iff₀ hpos]; nlinarith
    · rw [div_lt_iff₀ hpos]; nlinarith
  nlinarith [hg.1, hp.1, ha.1, hs.1]

theorem proton_value : 1836.152673444 < proton ∧ proton < 1836.152673445 := by
  have hp := pi_b; have ha := a_b
  reduce_mass
  simp only [E8Substrate.tollTerm_val, E8Substrate.marginTerm_val, E8Substrate.E8Values.Delta_eq, E8Substrate.E8Values.D_eq,
    E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.chi_eq]
  constructor <;> nlinarith [hp.1, hp.2, ha.1, ha.2]

theorem neutron_value : 1838.6836620 < neutron ∧ neutron < 1838.6836621 := by
  have hp := pi_b
  reduce_mass
  simp only [E8Substrate.tollTerm_val, E8Substrate.marginTerm_val, E8Substrate.E8Values.Delta_eq, E8Substrate.E8Values.D_eq,
    E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.chi_eq]
  constructor <;> nlinarith [hp.1, hp.2]

theorem kaonPlus_value : (966 : ℝ) < kaonPlus ∧ kaonPlus < (967 : ℝ) := by
  have hg := E8Substrate.geometricIndex_bounds; have hp := pi_b; have ha := a_b
  have hs : (0.7071067811 : ℝ) < 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 < 0.7071067812 := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hpos := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)
    constructor
    · rw [lt_div_iff₀ hpos]; nlinarith
    · rw [div_lt_iff₀ hpos]; nlinarith
  reduce_mass
  simp only [E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.sigma_eq,
    E8Substrate.E8Values.D_eq]
  constructor <;> nlinarith [hg.1, hg.2, hp.1, hp.2, hs.1, hs.2, ha.1, ha.2]

/-- Direct two-sided enclosure of the neutral pion in `m_e` units. -/
theorem pion0_value : (264.1 : ℝ) < pion0 ∧ pion0 < (264.2 : ℝ) := by
  have hg := E8Substrate.geometricIndex_bounds; have ha := a_b
  reduce_mass
  simp only [E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.sigma_eq,
    E8Substrate.E8Values.nu_eq]
  constructor <;> nlinarith [hg.1, hg.2, ha.1, ha.2]

/-! ## Masses in MeV and the proton radius (`m_e`, `ħc` as unit inputs)

Direct enclosures of the E8 values, so the comparison layer does not have to read them off a
pull against the measurement. -/

/-- E8 neutral pion in MeV: `134.97701…`. -/
theorem pion0_mev_value : (134.977014 : ℝ) < pion0 * me ∧ pion0 * me < 134.977015 := by
  have hg := E8Substrate.geometricIndex_bounds
  unfold me E8Substrate.SIUnits.electronMassMeV
  reduce_mass
  simp only [E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.sigma_eq,
    E8Substrate.E8Values.nu_eq]
  constructor <;> nlinarith [hg.1, hg.2]

/-- The charged pion in `m_e` units. -/
theorem pionPlus_value : (273.1 : ℝ) < pionPlus ∧ pionPlus < 273.2 := by
  have hg := E8Substrate.geometricIndex_bounds; have ha := a_b
  reduce_mass
  simp only [E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.sigma_eq,
    E8Substrate.E8Values.nu_eq, E8Substrate.E8Values.D_eq]
  constructor <;> nlinarith [hg.1, hg.2, ha.1, ha.2]

/-- E8 charged pion in MeV: `139.5704112…`. -/
theorem pionPlus_mev_value : (139.570411 : ℝ) < pionPlus * me ∧ pionPlus * me < 139.570412 := by
  have hg := E8Substrate.geometricIndex_bounds; have ha := a_b
  unfold me E8Substrate.SIUnits.electronMassMeV
  reduce_mass
  simp only [E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.sigma_eq,
    E8Substrate.E8Values.nu_eq, E8Substrate.E8Values.D_eq]
  constructor <;> nlinarith [hg.1, hg.2, ha.1, ha.2]

/-- E8 neutral kaon in MeV: `497.61241…`. -/
theorem kaon0_mev_value : (497.612411 : ℝ) < kaon0 * me ∧ kaon0 * me < 497.612412 := by
  have hg := E8Substrate.geometricIndex_bounds; have hp := pi_b
  unfold me E8Substrate.SIUnits.electronMassMeV
  reduce_mass
  simp only [E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.D_eq,
    E8Substrate.E8Values.nu_eq]
  constructor <;> nlinarith [hg.1, hg.2, hp.1, hp.2]

/-- E8 charged kaon in MeV: `493.67624…`. -/
theorem kaonPlus_mev_value :
    (493.676245 : ℝ) < kaonPlus * me ∧ kaonPlus * me < 493.676246 := by
  have hg := E8Substrate.geometricIndex_bounds; have hp := pi_b; have ha := a_b
  have hs : (0.7071067811 : ℝ) < 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 < 0.7071067812 := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hpos := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)
    constructor
    · rw [lt_div_iff₀ hpos]; nlinarith
    · rw [div_lt_iff₀ hpos]; nlinarith
  unfold me E8Substrate.SIUnits.electronMassMeV
  reduce_mass
  simp only [E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.D_eq]
  constructor <;> nlinarith [hg.1, hg.2, hp.1, hp.2, hs.1, hs.2, ha.1, ha.2]

/-- E8 proton charge radius `4ħ/(m_p c)` in fm: `0.84123564…`. [Reading: this is the charge
radius of the whole dressed proton, the three-carrier core and its charged pion cloud, about its
centre of mass. `HadronTransitions.PionCloud` uses it to fix the carrier cube's spacing,
`a = 0.692` fm (`tools/carrier_pion_cloud.py`).] -/
theorem protonRadius_value :
    (0.8412356 : ℝ) < 4 * hbarc / (proton * me) ∧ 4 * hbarc / (proton * me) < 0.8412357 := by
  have h := proton_value
  have hpos : 0 < proton * me := by unfold me E8Substrate.SIUnits.electronMassMeV; nlinarith
  constructor
  · rw [lt_div_iff₀ hpos]; unfold hbarc E8Substrate.SIUnits.hbarcMeVFm me E8Substrate.SIUnits.electronMassMeV; nlinarith
  · rw [div_lt_iff₀ hpos]; unfold hbarc E8Substrate.SIUnits.hbarcMeVFm me E8Substrate.SIUnits.electronMassMeV; nlinarith

end HadronConstants.CompositeMasses
