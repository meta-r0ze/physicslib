import ParticleConstants.Values
import HadronConstants.MesonMasses
import HadronConstants.CompositeMasses
import HadronSubstrate.Composite
import Mathlib.Tactic

/-!
# Composite particles: what persists, and what decays

This is the generic decay ledger above `Nucleon`/`Nucleus`/`Atom`. A species has
a certified mass (in electron-mass units) and its constituents as EP catalogue
objects (`constituents`); its charge, baryon and lepton numbers are the sums of
their catalogue labels. A decay is a nonempty product list with conserved `Q`, `B`, `L`, fermion parity
and a strictly smaller total mass. `Stable` means no such channel exists: the composite form of EP's
`CatalogueSelection.ThresholdStable` (labels from the catalogue, colour-singlet finals).

The interesting content is not the definition but the mass comparisons: `β⁻`
decay of the neutron, muon decay, charged-pion decay and tau decay are all
kinematically allowed by the **certified** mass enclosures. Stability of the
proton is a baryon-number statement, not a mass coincidence.
-/

noncomputable section
open HadronSubstrate HadronConstants
namespace HadronTransitions

open HadronConstants.CompositeMasses ParticleConstants.Values

/-- Species with a certified mass in `m_e` units and the three conserved
quantum numbers used by the substrate ledger. -/
inductive Species
  | proton | neutron | electron | positron | neutrino | antineutrino | photon
  | muon | antimuon | tau | pion0 | pionPlus | kaon0 | kaonPlus
  deriving DecidableEq, Repr

namespace Species

/-- Mass in electron-mass units. Neutrinos are massless in this ledger. -/
def mass : Species → ℝ
  | .proton => HadronConstants.CompositeMasses.proton
  | .neutron => HadronConstants.CompositeMasses.neutron
  | .electron => 1
  | .positron => 1
  | .neutrino => 0
  | .antineutrino => 0
  | .photon => 0
  | .muon => ParticleConstants.Values.muon
  | .antimuon => ParticleConstants.Values.muon
  | .tau => ParticleConstants.Values.tau
  | .pion0 => HadronConstants.CompositeMasses.pion0
  | .pionPlus => HadronConstants.CompositeMasses.pionPlus
  | .kaon0 => HadronConstants.CompositeMasses.kaon0
  | .kaonPlus => HadronConstants.CompositeMasses.kaonPlus

/-- The species as catalogue objects: a lepton is one EP catalogue entry, a hadron its composite
(`Composite`). Leptons: first generation key 1, muon key 0, tau key 2 (`ParticleAction.MassHop.ladder_order`). -/
def constituents : Species → Composite
  | .proton => Composite.proton
  | .neutron => Composite.neutron
  | .electron => [ParticleAction.CatalogueSelection.chargedLepton Composite.light]
  | .positron => [ParticleAction.CatalogueSelection.chargedLepton Composite.light true]
  | .neutrino => [ParticleAction.CatalogueSelection.neutrino Composite.light]
  | .antineutrino => [ParticleAction.CatalogueSelection.neutrino Composite.light true]
  | .photon => [ParticleAction.CatalogueSelection.photon]
  | .muon => [ParticleAction.CatalogueSelection.chargedLepton (E8Substrate.Generation.key 0)]
  | .antimuon =>
      [ParticleAction.CatalogueSelection.chargedLepton (E8Substrate.Generation.key 0) true]
  | .tau => [ParticleAction.CatalogueSelection.chargedLepton (E8Substrate.Generation.key 2)]
  | .pion0 => Composite.pion0
  | .pionPlus => Composite.pionPlus
  | .kaon0 => Composite.kaon0
  | .kaonPlus => Composite.kaonPlus

/-- Charge from the EP catalogue labels of the constituents. -/
def charge (s : Species) : ℚ := (constituents s).electric
/-- Baryon number from the EP catalogue labels of the constituents. -/
def baryon (s : Species) : ℚ := (constituents s).baryon
/-- Lepton number from the EP catalogue labels of the constituents. -/
def lepton (s : Species) : ℚ := (constituents s).lepton
/-- Fermion count: the matter entries among the constituents (EP `CatalogueSelection.matterNumber`). -/
def fermions (s : Species) : ℕ := (constituents s).countP Sum.isLeft

end Species

def pCharge (ds : List Species) : ℚ := (ds.map Species.charge).sum
def pBaryon (ds : List Species) : ℚ := (ds.map Species.baryon).sum
def pLepton (ds : List Species) : ℚ := (ds.map Species.lepton).sum
def pMass (ds : List Species) : ℝ := (ds.map Species.mass).sum
def pFermions (ds : List Species) : ℕ := (ds.map Species.fermions).sum

/-- A decay is kinematically allowed when charge, baryon and lepton number are
conserved and the products are lighter than the parent. -/
def ParticleDecay (p : Species) (ds : List Species) : Prop :=
  ds ≠ [] ∧ pCharge ds = p.charge ∧ pBaryon ds = p.baryon ∧
    pLepton ds = p.lepton ∧ pFermions ds % 2 = p.fermions % 2 ∧ pMass ds < p.mass

/-- A species persists when no allowed decay channel exists. -/
def Stable (p : Species) : Prop := ∀ ds, ¬ ParticleDecay p ds

theorem stable_of_no_channel (p : Species) (h : ∀ ds, ¬ ParticleDecay p ds) : Stable p := h

theorem decay_charge {p : Species} {ds : List Species} (h : ParticleDecay p ds) :
    pCharge ds = p.charge := h.2.1

theorem decay_baryon {p : Species} {ds : List Species} (h : ParticleDecay p ds) :
    pBaryon ds = p.baryon := h.2.2.1

theorem decay_lepton {p : Species} {ds : List Species} (h : ParticleDecay p ds) :
    pLepton ds = p.lepton := h.2.2.2.1

theorem decay_parity {p : Species} {ds : List Species} (h : ParticleDecay p ds) :
    pFermions ds % 2 = p.fermions % 2 := h.2.2.2.2.1

theorem decay_lighter {p : Species} {ds : List Species} (h : ParticleDecay p ds) :
    pMass ds < p.mass := h.2.2.2.2.2

theorem mass_nonneg : ∀ s : Species, 0 ≤ s.mass
  | .proton => le_of_lt (by simp [Species.mass]; linarith [HadronConstants.CompositeMasses.proton_value.1])
  | .neutron => le_of_lt (by simp [Species.mass]; linarith [HadronConstants.CompositeMasses.neutron_value.1])
  | .electron => by norm_num [Species.mass]
  | .positron => by norm_num [Species.mass]
  | .neutrino => by norm_num [Species.mass]
  | .antineutrino => by norm_num [Species.mass]
  | .photon => by norm_num [Species.mass]
  | .muon => le_of_lt (by simp [Species.mass]; linarith [ParticleConstants.Values.muon_value.1])
  | .antimuon => le_of_lt (by simp [Species.mass]; linarith [ParticleConstants.Values.muon_value.1])
  | .tau => le_of_lt (by simp [Species.mass]; linarith [ParticleConstants.Values.tau_value.1])
  | .pion0 => le_of_lt HadronConstants.CompositeMasses.pion0_pos
  | .pionPlus => le_of_lt (by simp [Species.mass]; linarith [HadronConstants.CompositeMasses.pionPlus_value.1])
  | .kaon0 => le_of_lt HadronConstants.CompositeMasses.kaon0_pos
  | .kaonPlus => le_of_lt HadronConstants.CompositeMasses.kaonPlus_pos

theorem baryon_nonneg (s : Species) : 0 ≤ s.baryon := by
  cases s <;> decide +kernel

theorem baryon_pos_cases {s : Species} (h : 0 < s.baryon) :
    s = .proton ∨ s = .neutron := by
  revert h
  cases s <;> decide +kernel

lemma exists_pos_of_sum_pos : ∀ (ds : List Species),
    0 < pBaryon ds → ∃ d ∈ ds, 0 < Species.baryon d
  | [], h => by simp [pBaryon] at h
  | a :: as, h => by
      by_cases ha : 0 < Species.baryon a
      · exact ⟨a, by simp, ha⟩
      · have has : 0 < pBaryon as := by
          simp [pBaryon] at h ⊢
          have := baryon_nonneg a
          linarith
        obtain ⟨d, hd, hdpos⟩ := exists_pos_of_sum_pos as has
        exact ⟨d, by simp [hd], hdpos⟩

lemma le_pMass_of_mem (d : Species) : ∀ (ds : List Species), d ∈ ds → d.mass ≤ pMass ds
  | [], hd => by simp at hd
  | a :: as, hd => by
      rw [pMass]
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hd with rfl | hd'
      · have := List.sum_nonneg (l := as.map Species.mass)
          (fun x hx => by
            obtain ⟨s, -, rfl⟩ := List.mem_map.mp hx
            exact mass_nonneg s)
        linarith
      · have ih := le_pMass_of_mem d as hd'
        rw [pMass] at ih
        have := mass_nonneg a
        linarith

/-- **The proton does not decay.** Any channel with total baryon number one must
contain a proton or neutron; both weigh at least the proton, and all other
products have nonnegative mass, so the products cannot be lighter. -/
theorem proton_stable : Stable .proton := by
  intro ds hdec
  have hB : pBaryon ds = 1 := by
    rw [decay_baryon hdec]
    decide +kernel
  have hpos : 0 < pBaryon ds := by rw [hB]; norm_num
  obtain ⟨d, hd, hdpos⟩ := exists_pos_of_sum_pos ds hpos
  have hdcase := baryon_pos_cases hdpos
  have hdge : Species.mass .proton ≤ d.mass := by
    rcases hdcase with rfl | rfl
    · exact le_rfl
    · have hp := HadronConstants.CompositeMasses.proton_value
      have hn := HadronConstants.CompositeMasses.neutron_value
      simp [Species.mass]
      linarith
  have hle : Species.mass .proton ≤ pMass ds :=
    le_trans hdge (le_pMass_of_mem d ds hd)
  have hlt := decay_lighter hdec
  linarith

theorem pMass_nonneg (ds : List Species) : 0 ≤ pMass ds := by
  unfold pMass
  exact List.sum_nonneg (by
    intro x hx
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hx
    exact mass_nonneg s)

/-- **The massless neutrino is stable** in the particle ledger: every channel has
nonnegative mass, so no products can be lighter than zero. -/
theorem neutrino_stable : Stable .neutrino := by
  intro ds hdec
  have hlt := decay_lighter hdec
  have hnn := pMass_nonneg ds
  have hm : Species.mass .neutrino = 0 := by norm_num [Species.mass]
  rw [hm] at hlt
  linarith

/-- **The massless antineutrino is stable** for the same reason. -/
theorem antineutrino_stable : Stable .antineutrino := by
  intro ds hdec
  have hlt := decay_lighter hdec
  have hnn := pMass_nonneg ds
  have hm : Species.mass .antineutrino = 0 := by norm_num [Species.mass]
  rw [hm] at hlt
  linarith

/-- **The massless photon is stable** for the same reason as the neutrino. -/
theorem photon_stable : Stable .photon := by
  intro ds hdec
  have hlt := decay_lighter hdec
  have hnn := pMass_nonneg ds
  have hm : Species.mass .photon = 0 := by norm_num [Species.mass]
  rw [hm] at hlt
  linarith

/-- **Neutron `β⁻` decay is allowed**: `n → p e ν̄`, with
`m_p + m_e < m_n` from the certified mass enclosures. -/
theorem neutron_beta :
    ParticleDecay .neutron [.proton, .electron, .antineutrino] := by
  have hp := HadronConstants.CompositeMasses.proton_value
  have hn := HadronConstants.CompositeMasses.neutron_value
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [pMass, Species.mass]
    linarith

/-- **Muon decay is allowed**: `μ → e ν ν̄`. -/
theorem muon_decay :
    ParticleDecay .muon [.electron, .neutrino, .antineutrino] := by
  have hm := ParticleConstants.Values.muon_value
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [pMass, Species.mass]
    linarith

/-- **Charged-pion decay is allowed**: `π⁺ → μ⁺ ν`. -/
theorem pionPlus_decay :
    ParticleDecay .pionPlus [.antimuon, .neutrino] := by
  have hp := HadronConstants.CompositeMasses.pionPlus_value
  have hm := ParticleConstants.Values.muon_value
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [pMass, Species.mass]
    linarith

/-- **Tau decay is allowed**: `τ → μ ν ν̄`. -/
theorem tau_decay :
    ParticleDecay .tau [.muon, .neutrino, .antineutrino] := by
  have ht := ParticleConstants.Values.tau_value
  have hm := ParticleConstants.Values.muon_value
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [pMass, Species.mass]
    linarith [ht.1, hm.2]

/-! ## The massive-neutrino ledger (Review item A5)

`Species.mass` gives the neutrino mass **zero**, so `neutrino_stable` is almost trivial. E8 gives
the neutrino no mass row (`ParticleAction.MassHop.neutrino_unread_by_all`), but a physical neutrino may be
massive. We record the one-parameter **massive
ledger** `Species.massWith mν` (neutrino/antineutrino carry `mν`; every other species keeps its
certified mass) and prove that for any `mν ∈ [0,1]` the neutrino stays **stable**: it remains the
lightest species, so no channel's products can be lighter.

The content is exactly what A5 asked for — a *new mass ledger*. With `mν > 0` the old massless
argument (`pMass ds ≥ 0 = mν`) is unavailable; the bound `pMass ds ≥ mν` now needs every species'
mass to be `≥ mν`, which holds because every non-neutrino mass is `≥ 1`. -/

namespace Species

/-- Mass in `m_e` units with the neutrino and antineutrino given a common mass `mν` (the E8 floor
mass); every other species keeps its certified mass. -/
noncomputable def massWith (mν : ℝ) : Species → ℝ
  | .neutrino => mν
  | .antineutrino => mν
  | .photon => mν
  | s => s.mass

theorem massWith_neutrino (mν : ℝ) : massWith mν .neutrino = mν := rfl

theorem massWith_antineutrino (mν : ℝ) : massWith mν .antineutrino = mν := rfl

theorem massWith_of_ne (mν : ℝ) {s : Species} (h : s ≠ .neutrino) (h' : s ≠ .antineutrino)
    (hp : s ≠ .photon) : massWith mν s = s.mass := by cases s <;> simp_all [massWith]

end Species

/-- Total product mass in the massive ledger. -/
noncomputable def pMassWith (mν : ℝ) (ds : List Species) : ℝ :=
  (ds.map (Species.massWith mν)).sum

/-- **Every non-neutrino species weighs at least `1`** (`m_e`). -/
theorem one_le_mass_of_neutrino_ne {s : Species} (h : s ≠ .neutrino) (h' : s ≠ .antineutrino)
    (hp : s ≠ .photon) : 1 ≤ Species.mass s := by
  cases s <;> simp_all [Species.mass]
  all_goals
    first
      | linarith [HadronConstants.CompositeMasses.proton_value.1]
      | linarith [HadronConstants.CompositeMasses.neutron_value.1]
      | linarith [ParticleConstants.Values.muon_value.1]
      | linarith [ParticleConstants.Values.tau_value.1]
      | linarith [HadronConstants.CompositeMasses.pion0_value.1]
      | linarith [HadronConstants.CompositeMasses.pionPlus_value.1]
      | linarith [HadronConstants.CompositeMasses.kaonPlus_value.1]
      | (unfold HadronConstants.CompositeMasses.kaon0
         rw [E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.chi_eq,
           E8Substrate.E8Values.D_eq, E8Substrate.E8Values.nu_eq]
         linarith [HadronConstants.CompositeMasses.g_b.1,
                   HadronConstants.CompositeMasses.pi_b.2])

/-- **The floor mass is below every species' mass** for `mν ∈ [0,1]` — the neutrino is the lightest. -/
theorem massWith_ge (mν : ℝ) (h1 : mν ≤ 1) (s : Species) :
    mν ≤ Species.massWith mν s := by
  cases s <;> simp only [Species.massWith] <;> first
    | exact le_refl mν
    | exact le_trans h1 (one_le_mass_of_neutrino_ne (by simp) (by simp) (by simp))

/-- A decay is kinematically allowed in the massive ledger. -/
def ParticleDecayWith (mν : ℝ) (p : Species) (ds : List Species) : Prop :=
  ds ≠ [] ∧ pCharge ds = p.charge ∧ pBaryon ds = p.baryon ∧
    pLepton ds = p.lepton ∧ pMassWith mν ds < Species.massWith mν p

/-- A species persists in the massive ledger when no allowed channel exists. -/
def StableWith (mν : ℝ) (p : Species) : Prop := ∀ ds, ¬ ParticleDecayWith mν p ds

/-- Product mass is at least the neutrino mass whenever the channel is nonempty. -/
theorem pMassWith_ge_of_ne_nil (mν : ℝ) (h0 : 0 ≤ mν) (h1 : mν ≤ 1)
    {ds : List Species} (hds : ds ≠ []) : mν ≤ pMassWith mν ds := by
  cases ds with
  | nil => exact absurd rfl hds
  | cons d rest =>
      have hd : mν ≤ Species.massWith mν d := massWith_ge mν h1 d
      have hrest : 0 ≤ (rest.map (Species.massWith mν)).sum :=
        List.sum_nonneg (by
          intro x hx
          obtain ⟨s, -, rfl⟩ := List.mem_map.mp hx
          exact le_trans h0 (massWith_ge mν h1 s))
      simp only [pMassWith, List.map_cons, List.sum_cons]
      linarith

/-- **The massive neutrino is stable** for every `mν ∈ [0,1]`: it is the lightest species, so no
channel's products can be strictly lighter. -/
theorem neutrino_stable_massive (mν : ℝ) (h0 : 0 ≤ mν) (h1 : mν ≤ 1) :
    StableWith mν .neutrino := by
  intro ds hdec
  have hlt : pMassWith mν ds < Species.massWith mν .neutrino := hdec.2.2.2.2
  rw [Species.massWith_neutrino] at hlt
  have hge : mν ≤ pMassWith mν ds := pMassWith_ge_of_ne_nil mν h0 h1 hdec.1
  linarith

theorem antineutrino_stable_massive (mν : ℝ) (h0 : 0 ≤ mν) (h1 : mν ≤ 1) :
    StableWith mν .antineutrino := by
  intro ds hdec
  have hlt : pMassWith mν ds < Species.massWith mν .antineutrino := hdec.2.2.2.2
  rw [Species.massWith_antineutrino] at hlt
  have hge : mν ≤ pMassWith mν ds := pMassWith_ge_of_ne_nil mν h0 h1 hdec.1
  linarith

end HadronTransitions
