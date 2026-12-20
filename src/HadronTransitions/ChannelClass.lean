import HadronTransitions.Particle

/-!
# The first open channel's class, read from labels

A lighter cohort with the same conserved labels is an allowed kinematic comparison, not by
itself a proof of failure of a specified six-pillar Margin. This module assigns a proposed
channel class from catalogue labels: strong (`O(1)`),
electromagnetic (`α²`) or weak (`G_F²`). This module reads the class from labels:

* weak: a neutrino is produced, or the net quark-flavor count changes (`flavorKept` fails), or a
  charged lepton's generation changes (`leptonGenKept` fails: a photon exchange is a zero-key step and
  keeps the glue generation, EP `FootprintNoGo.zero_key_preserves`; a generation change needs the
  charged-current event, ParticleTransfer `EventTransfer`);
* strong: flavor kept, no neutrino, all products hadrons;
* electromagnetic: flavor kept, no neutrino, some product not a hadron.

`pion0_ee_em`, `pion0_gammagamma_em`, `pionPlus_enu_weak`, `kaonPlus_enu_weak`,
`pionPlus_munu_weak`, `neutron_beta_weak`, `kaonPlus_pipi_weak`: the classes of allowed channels
(each also proved allowed, `ParticleDecay`). `ChannelClass.rank` and `FastestClass` order them;
`pion0_fastest` proves π⁰'s fastest class is electromagnetic. `pionPlus_fastest`: π⁺ is the
lightest species carrying light flavor (`pionPlus_le_light`), so a flavor-keeping final needs a
product at least as heavy as the parent (`flavored_product`) and every allowed channel is weak.
`kaonPlus_fastest`: a strange final is K⁺ itself (too heavy) or the lighter K⁰
(`kaon_strange_cases`), and the K⁰ branch is ruled out by charge, lepton number and the residual
mass budget. `kaon0_fastest`, `neutron_fastest`: the kept strange count (K⁰) or the baryon
number (n) needs the parent itself (too heavy) or K⁺ / the proton, whose up quarks no species
cancels (`up_nonneg`). The Δ (strong) is not a `Species`.
-/

open HadronSubstrate HadronConstants
namespace HadronTransitions.ChannelClass
open HadronSubstrate

set_option linter.dupNamespace false

inductive ChannelClass | strong | electromagnetic | weak
  deriving DecidableEq, Repr

/-- `+1` for a quark of key `g` and weak sign `w`, `−1` for its antiquark, else `0`. -/
def flavorOn (g : E8Substrate.Generation) (w : Fin 2) : ParticleAction.Catalogue.Object → ℤ
  | .inl (anti, g', .inl (_, w')) => if g' = g ∧ w' = w then (if anti then -1 else 1) else 0
  | _ => 0

def flavorCount (x : Composite) (g : E8Substrate.Generation) (w : Fin 2) : ℤ :=
  (x.map (flavorOn g w)).sum

/-- Products' total flavor count. -/
def pFlavor (ds : List Species) (g : E8Substrate.Generation) (w : Fin 2) : ℤ :=
  (ds.map fun s => flavorCount s.constituents g w).sum

def flavorKept (p : Species) (ds : List Species) : Prop :=
  ∀ g ∈ [Composite.light, Composite.strange], ∀ w : Fin 2,
    pFlavor ds g w = flavorCount p.constituents g w

instance (p : Species) (ds : List Species) : Decidable (flavorKept p ds) := by
  unfold flavorKept; infer_instance

def isHadron : Species → Bool
  | .proton | .neutron | .pion0 | .pionPlus | .kaon0 | .kaonPlus => true
  | _ => false

/-- `+1` for a charged lepton of key `g`, `−1` for its antiparticle, else `0`. -/
def chargedLeptonOn (g : E8Substrate.Generation) : ParticleAction.Catalogue.Object → ℤ
  | .inl (anti, g', .inr (.inr (.inl k))) => if g' = g ∧ k = 1 then (if anti then -1 else 1) else 0
  | _ => 0

def leptonGenCount (x : Composite) (g : E8Substrate.Generation) : ℤ :=
  (x.map (chargedLeptonOn g)).sum

/-- Products' total charged-lepton count of generation key `g`. -/
def pLeptonGen (ds : List Species) (g : E8Substrate.Generation) : ℤ :=
  (ds.map fun s => leptonGenCount s.constituents g).sum

/-- Every charged-lepton generation count is kept (keys: electron, muon, tau). -/
def leptonGenKept (p : Species) (ds : List Species) : Prop :=
  ∀ g ∈ [Composite.light, E8Substrate.Generation.key 0, E8Substrate.Generation.key 2],
    pLeptonGen ds g = leptonGenCount p.constituents g

instance (p : Species) (ds : List Species) : Decidable (leptonGenKept p ds) := by
  unfold leptonGenKept; infer_instance

def hasNeutrino (ds : List Species) : Bool :=
  ds.contains .neutrino || ds.contains .antineutrino

def channelClass (p : Species) (ds : List Species) : ChannelClass :=
  if hasNeutrino ds = true ∨ ¬ flavorKept p ds ∨ ¬ leptonGenKept p ds then .weak
  else if ds.all isHadron = true then .strong
  else .electromagnetic

theorem pion0_ee_allowed : ParticleDecay .pion0 [.electron, .positron] := by
  have hp := HadronConstants.CompositeMasses.pion0_value
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [pMass, Species.mass]
    linarith

theorem kaonPlus_pipi_allowed : ParticleDecay .kaonPlus [.pionPlus, .pion0] := by
  have hk := HadronConstants.CompositeMasses.kaonPlus_value
  have h1 := HadronConstants.CompositeMasses.pionPlus_value
  have h2 := HadronConstants.CompositeMasses.pion0_value
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [pMass, Species.mass]
    linarith

theorem pion0_ee_em : channelClass .pion0 [.electron, .positron] = .electromagnetic := by
  decide +kernel

theorem pionPlus_munu_weak : channelClass .pionPlus [.antimuon, .neutrino] = .weak := by
  decide +kernel

theorem neutron_beta_weak : channelClass .neutron [.proton, .electron, .antineutrino] = .weak := by
  decide +kernel

theorem kaonPlus_pipi_weak : channelClass .kaonPlus [.pionPlus, .pion0] = .weak := by
  decide +kernel

theorem pionPlus_enu_allowed : ParticleDecay .pionPlus [.positron, .neutrino] := by
  have hp := HadronConstants.CompositeMasses.pionPlus_value
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [pMass, Species.mass]
    linarith

theorem pionPlus_enu_weak : channelClass .pionPlus [.positron, .neutrino] = .weak := by
  decide +kernel

theorem kaonPlus_enu_allowed : ParticleDecay .kaonPlus [.positron, .neutrino] := by
  have hk := HadronConstants.CompositeMasses.kaonPlus_value
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [pMass, Species.mass]
    linarith

theorem kaonPlus_enu_weak : channelClass .kaonPlus [.positron, .neutrino] = .weak := by
  decide +kernel

theorem pion0_gammagamma_allowed : ParticleDecay .pion0 [.photon, .photon] := by
  have hp := HadronConstants.CompositeMasses.pion0_value
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [pMass, Species.mass]
    linarith

theorem pion0_gammagamma_em : channelClass .pion0 [.photon, .photon] = .electromagnetic := by
  decide +kernel

/-- Strong is fastest, then electromagnetic, then weak. -/
def ChannelClass.rank : ChannelClass → ℕ
  | .strong => 0 | .electromagnetic => 1 | .weak => 2

/-- `c` is the fastest class of `p`: some allowed channel has class `c`, and no allowed channel has
a faster class. -/
def FastestClass (p : Species) (c : ChannelClass) : Prop :=
  (∃ ds, ParticleDecay p ds ∧ channelClass p ds = c) ∧
  ∀ ds, ParticleDecay p ds → c.rank ≤ (channelClass p ds).rank

theorem hadron_mass_ge_pion0 (s : Species) (h : isHadron s = true) :
    Species.mass .pion0 ≤ Species.mass s := by
  cases s <;> simp [isHadron, Species.mass] at h ⊢
  all_goals
    first
      | linarith [HadronConstants.CompositeMasses.proton_value.1,
          HadronConstants.CompositeMasses.pion0_value.2]
      | linarith [HadronConstants.CompositeMasses.neutron_value.1,
          HadronConstants.CompositeMasses.pion0_value.2]
      | linarith [HadronConstants.CompositeMasses.pionPlus_value.1,
          HadronConstants.CompositeMasses.pion0_value.2]
      | linarith [HadronConstants.CompositeMasses.kaonPlus_value.1,
          HadronConstants.CompositeMasses.pion0_value.2]
      | (have hk := HadronConstants.CompositeMasses.kaon0_mev_value
         unfold HadronConstants.CompositeMasses.me E8Substrate.SIUnits.electronMassMeV at hk
         nlinarith [hk.1, HadronConstants.CompositeMasses.pion0_value.2])

theorem pMass_ge_of_all_hadron {ds : List Species} (hne : ds ≠ [])
    (hall : ds.all isHadron = true) :
    Species.mass .pion0 ≤ pMass ds := by
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil ds hne
  exact le_trans (hadron_mass_ge_pion0 d ((List.all_eq_true.mp hall) d hd))
    (le_pMass_of_mem d ds hd)

theorem pion0_fastest : FastestClass .pion0 .electromagnetic := by
  refine ⟨⟨[.photon, .photon], pion0_gammagamma_allowed, pion0_gammagamma_em⟩, ?_⟩
  intro ds hdec
  by_cases hweak : hasNeutrino ds = true ∨ ¬ flavorKept .pion0 ds ∨
      ¬ leptonGenKept .pion0 ds
  · have hc : channelClass .pion0 ds = .weak := by simp [channelClass, hweak]
    rw [hc]; decide
  · by_cases hstrong : ds.all isHadron = true
    · exfalso
      have hge := pMass_ge_of_all_hadron hdec.1 hstrong
      linarith [decay_lighter hdec]
    · have hc : channelClass .pion0 ds = .electromagnetic := by
        simp [channelClass, hweak, hstrong]
      rw [hc]

theorem kaon0_decay_allowed : ParticleDecay .kaon0 [.pionPlus, .electron, .antineutrino] := by
  have hk := HadronConstants.CompositeMasses.kaon0_mev_value
  have h1 := HadronConstants.CompositeMasses.pionPlus_value
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [pMass, Species.mass]
    unfold HadronConstants.CompositeMasses.me E8Substrate.SIUnits.electronMassMeV at hk
    nlinarith [hk.1, h1.2]

theorem kaon0_decay_weak : channelClass .kaon0 [.pionPlus, .electron, .antineutrino] = .weak := by
  decide +kernel

theorem muon_decay_weak : channelClass .muon [.electron, .neutrino, .antineutrino] = .weak := by
  decide +kernel

/-! ## π⁺ and K⁺: every allowed channel is weak -/

/-- Species carrying a light-quark flavor count. -/
def lightFlavored : Species → Bool
  | .pionPlus | .kaon0 | .kaonPlus | .proton | .neutron => true
  | _ => false

/-- Species carrying a strange-quark flavor count. -/
def strangeFlavored : Species → Bool
  | .kaon0 | .kaonPlus => true
  | _ => false

theorem light_zero (s : Species) (h : lightFlavored s = false) (w : Fin 2) :
    flavorCount s.constituents Composite.light w = 0 := by
  cases s <;> simp [lightFlavored] at h <;> revert w <;> decide +kernel

theorem strange_zero (s : Species) (h : strangeFlavored s = false) (w : Fin 2) :
    flavorCount s.constituents Composite.strange w = 0 := by
  cases s <;> simp [strangeFlavored] at h <;> revert w <;> decide +kernel

/-- **π⁺ is the lightest light-flavored species.** -/
theorem pionPlus_le_light (s : Species) (h : lightFlavored s = true) :
    Species.mass .pionPlus ≤ Species.mass s := by
  cases s <;> simp [lightFlavored, Species.mass] at h ⊢
  all_goals
    first
      | linarith [HadronConstants.CompositeMasses.proton_value.1,
          HadronConstants.CompositeMasses.pionPlus_value.2]
      | linarith [HadronConstants.CompositeMasses.neutron_value.1,
          HadronConstants.CompositeMasses.pionPlus_value.2]
      | linarith [HadronConstants.CompositeMasses.kaonPlus_value.1,
          HadronConstants.CompositeMasses.pionPlus_value.2]
      | (have hk := HadronConstants.CompositeMasses.kaon0_mev_value
         unfold HadronConstants.CompositeMasses.me E8Substrate.SIUnits.electronMassMeV at hk
         nlinarith [hk.1, HadronConstants.CompositeMasses.pionPlus_value.2])

/-- The strange-flavored species are exactly K⁺ and K⁰. With the derived kaon rows K⁰
is lighter than K⁺, so no "K⁺ is lightest strange" order lemma is available. -/
theorem kaon_strange_cases (s : Species) (h : strangeFlavored s = true) :
    s = .kaonPlus ∨ s = .kaon0 := by
  cases s <;> simp [strangeFlavored] at h ⊢

/-- Two distinct members contribute both masses to a product list's total mass. -/
private theorem two_mass_le_pMass {a b : Species} (hab : a ≠ b) :
    ∀ ls : List Species, a ∈ ls → b ∈ ls →
      Species.mass a + Species.mass b ≤ pMass ls := by
  intro ls
  induction ls with
  | nil => simp
  | cons x xs ih =>
      intro ha hb
      rw [pMass]
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp ha with rfl | ha'
      · have hbx : b ∈ xs := by
          rcases List.mem_cons.mp hb with hEq | hb'
          · exact (hab hEq.symm).elim
          · exact hb'
        have hble : Species.mass b ≤ pMass xs := le_pMass_of_mem b xs hbx
        have hble' : Species.mass b ≤ (xs.map Species.mass).sum := by
          simpa [pMass] using hble
        linarith
      · rcases List.mem_cons.mp hb with rfl | hb'
        · have hale : Species.mass a ≤ pMass xs := le_pMass_of_mem a xs ha'
          have hale' : Species.mass a ≤ (xs.map Species.mass).sum := by
            simpa [pMass] using hale
          linarith
        · have ihle := ih ha' hb'
          have ihle' : Species.mass a + Species.mass b ≤ (xs.map Species.mass).sum := by
            simpa [pMass] using ihle
          have hnon : 0 ≤ Species.mass x := mass_nonneg x
          linarith

/-- Species whose mass is below six electron masses are photons, electrons, positrons or
massless neutrinos. -/
private theorem small_final_species (s : Species) (hs : Species.mass s < 6) :
    s = .photon ∨ s = .electron ∨ s = .positron ∨ s = .neutrino ∨ s = .antineutrino := by
  have hk0 : (6 : ℝ) < HadronConstants.CompositeMasses.kaon0 := by
    have hk := HadronConstants.CompositeMasses.kaon0_mev_value
    unfold HadronConstants.CompositeMasses.me E8Substrate.SIUnits.electronMassMeV at hk
    nlinarith [hk.1]
  cases s <;> simp [Species.mass] at hs ⊢
  · exfalso; linarith [HadronConstants.CompositeMasses.proton_value.1]
  · exfalso; linarith [HadronConstants.CompositeMasses.neutron_value.1]
  · exfalso; linarith [ParticleConstants.Values.muon_value.1]
  · exfalso; linarith [ParticleConstants.Values.muon_value.1]
  · exfalso; linarith [ParticleConstants.Values.tau_value.1]
  · exfalso; linarith [HadronConstants.CompositeMasses.pion0_value.1]
  · exfalso; linarith [HadronConstants.CompositeMasses.pionPlus_value.1]
  · exfalso; linarith [hk0]
  · exfalso; linarith [HadronConstants.CompositeMasses.kaonPlus_value.1]

/-- On a final list of photons, electrons, positrons and neutral kaons, charge is the
negative of lepton number. -/
private theorem charge_eq_neg_lepton_of_small (ds : List Species)
    (h : ∀ s ∈ ds, s = .photon ∨ s = .electron ∨ s = .positron ∨ s = .kaon0) :
    pCharge ds = -pLepton ds := by
  induction ds with
  | nil => simp [pCharge, pLepton]
  | cons a as ih =>
      have ha := h a (by simp)
      have has : ∀ s ∈ as, s = .photon ∨ s = .electron ∨ s = .positron ∨ s = .kaon0 :=
        fun s hs => h s (by simp [hs])
      have hih := ih has
      have hih' : (as.map Species.charge).sum = -(as.map Species.lepton).sum := by
        simpa [pCharge, pLepton] using hih
      rcases ha with rfl | rfl | rfl | rfl
      · have hc : Species.charge .photon = 0 := by decide +kernel
        have hl : Species.lepton .photon = 0 := by decide +kernel
        simp [pCharge, pLepton, List.map_cons, List.sum_cons, hc, hl, hih']
      · have hc : Species.charge .electron = -1 := by decide +kernel
        have hl : Species.lepton .electron = 1 := by decide +kernel
        simp [pCharge, pLepton, List.map_cons, List.sum_cons, hc, hl, hih']
        ring
      · have hc : Species.charge .positron = 1 := by decide +kernel
        have hl : Species.lepton .positron = -1 := by decide +kernel
        simp [pCharge, pLepton, List.map_cons, List.sum_cons, hc, hl, hih']
        ring
      · have hc : Species.charge .kaon0 = 0 := by decide +kernel
        have hl : Species.lepton .kaon0 = 0 := by decide +kernel
        simp [pCharge, pLepton, List.map_cons, List.sum_cons, hc, hl, hih']

/-- **A kept flavor needs a product that carries it.** -/
theorem flavored_product {p : Species} {ds : List Species} {g : E8Substrate.Generation}
    (hg : g ∈ [Composite.light, Composite.strange]) (w : Fin 2) (hk : flavorKept p ds)
    (hp : flavorCount p.constituents g w ≠ 0) :
    ∃ d ∈ ds, flavorCount d.constituents g w ≠ 0 := by
  have hs := hk g hg w
  by_contra hno
  push Not at hno
  apply hp
  rw [← hs]
  unfold pFlavor
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
  exact hno d hd

/-- **π⁺'s fastest class is weak.** -/
theorem pionPlus_fastest : FastestClass .pionPlus .weak := by
  refine ⟨⟨[.positron, .neutrino], pionPlus_enu_allowed, pionPlus_enu_weak⟩, ?_⟩
  intro ds hdec
  by_cases hweak : hasNeutrino ds = true ∨ ¬ flavorKept .pionPlus ds ∨
      ¬ leptonGenKept .pionPlus ds
  · have hc : channelClass .pionPlus ds = .weak := by simp [channelClass, hweak]
    rw [hc]
  · exfalso
    have hk : flavorKept .pionPlus ds := by
      by_contra h
      exact hweak (Or.inr (Or.inl h))
    obtain ⟨w, hw⟩ : ∃ w : Fin 2,
        flavorCount Species.pionPlus.constituents Composite.light w ≠ 0 := by
      decide +kernel
    obtain ⟨d, hd, hd0⟩ := flavored_product (by simp) w hk hw
    have hf : lightFlavored d = true := by
      by_contra hne
      exact hd0 (light_zero d (by simpa using hne) w)
    have h1 := pionPlus_le_light d hf
    have h2 := le_pMass_of_mem d ds hd
    linarith [decay_lighter hdec]

/-- **K⁺'s fastest class is weak.** -/
theorem kaonPlus_fastest : FastestClass .kaonPlus .weak := by
  refine ⟨⟨[.positron, .neutrino], kaonPlus_enu_allowed, kaonPlus_enu_weak⟩, ?_⟩
  intro ds hdec
  by_cases hweak : hasNeutrino ds = true ∨ ¬ flavorKept .kaonPlus ds ∨
      ¬ leptonGenKept .kaonPlus ds
  · have hc : channelClass .kaonPlus ds = .weak := by simp [channelClass, hweak]
    rw [hc]
  · exfalso
    have hk : flavorKept .kaonPlus ds := by
      by_contra h
      exact hweak (Or.inr (Or.inl h))
    obtain ⟨w, hw⟩ : ∃ w : Fin 2,
        flavorCount Species.kaonPlus.constituents Composite.strange w ≠ 0 := by
      decide +kernel
    obtain ⟨d, hd, hd0⟩ := flavored_product (by simp) w hk hw
    have hf : strangeFlavored d = true := by
      by_contra hne
      exact hd0 (strange_zero d (by simpa using hne) w)
    rcases kaon_strange_cases d hf with rfl | rfl
    · have h2 := le_pMass_of_mem .kaonPlus ds hd
      linarith [decay_lighter hdec]
    · -- K⁰ is lighter than K⁺, so rule this branch out by charge, lepton number and
      -- the residual mass budget.
      have hln : ¬ hasNeutrino ds = true := fun hn => hweak (Or.inl hn)
      have hneuFalse : hasNeutrino ds = false := by
        cases h : hasNeutrino ds with
        | false => rfl
        | true => exact (hln h).elim
      have hnoNeu : Species.neutrino ∉ ds := by
        intro hmem
        have hc : ds.contains .neutrino = true := List.contains_iff_mem.mpr hmem
        have : hasNeutrino ds = true := by
          simp [hasNeutrino]
          exact Or.inl hmem
        exact hln this
      have hnoAnti : Species.antineutrino ∉ ds := by
        intro hmem
        have hc : ds.contains .antineutrino = true := List.contains_iff_mem.mpr hmem
        have : hasNeutrino ds = true := by
          simp [hasNeutrino]
          exact Or.inr hmem
        exact hln this
      have hgap : Species.mass .kaonPlus - Species.mass .kaon0 < 6 := by
        have hk := HadronConstants.CompositeMasses.kaon0_mev_value
        unfold HadronConstants.CompositeMasses.me E8Substrate.SIUnits.electronMassMeV at hk
        have hp := HadronConstants.CompositeMasses.kaonPlus_value
        simp [Species.mass]
        nlinarith [hk.2, hp.1]
      have hsmall : ∀ x ∈ ds, x = .photon ∨ x = .electron ∨ x = .positron ∨ x = .kaon0 := by
        intro x hx
        by_cases hx0 : x = .kaon0
        · exact Or.inr (Or.inr (Or.inr hx0))
        · have hsum := two_mass_le_pMass (a := .kaon0) (b := x)
            (fun hEq => hx0 hEq.symm) ds hd hx
          have hlt := decay_lighter hdec
          have hxmass : Species.mass x < 6 := by
            simp [Species.mass] at hsum hlt hgap ⊢
            linarith
          rcases small_final_species x hxmass with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact (hnoNeu hx).elim
          · exact (hnoAnti hx).elim
      have hch := charge_eq_neg_lepton_of_small ds hsmall
      have hc := decay_charge hdec
      have hl := decay_lepton hdec
      have hchp : Species.charge .kaonPlus = 1 := by decide +kernel
      have hlep : Species.lepton .kaonPlus = 0 := by decide +kernel
      rw [hc, hl, hchp, hlep] at hch
      norm_num at hch

/-! ## K⁰ and the neutron: a second flavor closes the case -/

/-- No species carries a net up antiquark: every up count is nonnegative. -/
theorem up_nonneg (s : Species) : 0 ≤ flavorCount s.constituents Composite.light 0 := by
  cases s <;> decide +kernel

/-- A member of a list of nonnegative integers is at most the sum. -/
theorem mem_le_sum_of_nonneg {l : List ℤ} (h : ∀ x ∈ l, 0 ≤ x) {a : ℤ} (ha : a ∈ l) :
    a ≤ l.sum := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.sum_cons]
    have hxs : 0 ≤ xs.sum := List.sum_nonneg (fun y hy => h y (by simp [hy]))
    rcases List.mem_cons.mp ha with hax | hx
    · subst hax
      linarith
    · have hx0 : 0 ≤ x := h x (by simp)
      have := ih (fun y hy => h y (by simp [hy])) hx
      linarith

/-- The up count of a product list is at least that of any product. -/
theorem up_le_products {ds : List Species} {d : Species} (hd : d ∈ ds) :
    flavorCount d.constituents Composite.light 0 ≤ pFlavor ds Composite.light 0 := by
  unfold pFlavor
  apply mem_le_sum_of_nonneg
  · intro x hx
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact up_nonneg e
  · exact List.mem_map.mpr ⟨d, hd, rfl⟩

theorem neutron_beta_allowed : ParticleDecay .neutron [.proton, .electron, .antineutrino] := by
  have hn := HadronConstants.CompositeMasses.neutron_value
  have hp := HadronConstants.CompositeMasses.proton_value
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [pMass, Species.mass]
    linarith

/-- **K⁰'s fastest class is weak.** A kept strange count needs K⁰ (too heavy) or K⁺; K⁺ brings an
up quark that no species can cancel, and K⁰ has none. -/
theorem kaon0_fastest : FastestClass .kaon0 .weak := by
  refine ⟨⟨[.pionPlus, .electron, .antineutrino], kaon0_decay_allowed, kaon0_decay_weak⟩, ?_⟩
  intro ds hdec
  by_cases hweak : hasNeutrino ds = true ∨ ¬ flavorKept .kaon0 ds ∨
      ¬ leptonGenKept .kaon0 ds
  · have hc : channelClass .kaon0 ds = .weak := by simp [channelClass, hweak]
    rw [hc]
  · exfalso
    have hk : flavorKept .kaon0 ds := by
      by_contra h
      exact hweak (Or.inr (Or.inl h))
    have hs0 : flavorCount Species.kaon0.constituents Composite.strange 1 ≠ 0 := by
      decide +kernel
    obtain ⟨d, hd, hd0⟩ := flavored_product (by simp) 1 hk hs0
    have hf : strangeFlavored d = true := by
      by_contra hne
      exact hd0 (strange_zero d (by simpa using hne) 1)
    have hup := hk Composite.light (by simp) 0
    have hk0 : flavorCount Species.kaon0.constituents Composite.light 0 = 0 := by decide +kernel
    cases d <;> simp [strangeFlavored] at hf
    · have h2 := le_pMass_of_mem _ ds hd
      linarith [decay_lighter hdec]
    · have h1 := up_le_products hd
      have hk1 : flavorCount Species.kaonPlus.constituents Composite.light 0 = 1 := by
        decide +kernel
      omega

/-- **The neutron's fastest class is weak.** A product carries the baryon number: the neutron
(too heavy) or the proton, whose two up quarks no species can cancel. -/
theorem neutron_fastest : FastestClass .neutron .weak := by
  refine ⟨⟨[.proton, .electron, .antineutrino], neutron_beta_allowed, neutron_beta_weak⟩, ?_⟩
  intro ds hdec
  by_cases hweak : hasNeutrino ds = true ∨ ¬ flavorKept .neutron ds ∨
      ¬ leptonGenKept .neutron ds
  · have hc : channelClass .neutron ds = .weak := by simp [channelClass, hweak]
    rw [hc]
  · exfalso
    have hk : flavorKept .neutron ds := by
      by_contra h
      exact hweak (Or.inr (Or.inl h))
    have hb : pBaryon ds ≠ 0 := by
      rw [decay_baryon hdec]
      decide +kernel
    obtain ⟨d, hd, hd0⟩ : ∃ d ∈ ds, Species.baryon d ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hb
      unfold pBaryon
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact hno e he
    have hup := hk Composite.light (by simp) 0
    have hn1 : flavorCount Species.neutron.constituents Composite.light 0 = 1 := by decide +kernel
    cases d
    all_goals first
      | (have h2 := le_pMass_of_mem _ ds hd
         linarith [decay_lighter hdec])
      | (have h1 := up_le_products hd
         have hp2 : flavorCount Species.proton.constituents Composite.light 0 = 2 := by
           decide +kernel
         omega)
      | (exfalso; revert hd0; decide +kernel)

/-! ## The muon: a generation change is weak -/

/-- **Only the muon and its antiparticle carry the muon's generation count**, so any species with
that count is at least as heavy as the muon. -/
theorem muon_le_key0 (s : Species)
    (h : leptonGenCount s.constituents (E8Substrate.Generation.key 0) ≠ 0) :
    Species.mass .muon ≤ Species.mass s := by
  cases s
  all_goals
    first
      | (exfalso; revert h; decide +kernel)
      | simp [Species.mass]

/-- **The muon's fastest class is weak.** A final without neutrinos that keeps the muon's
generation count needs a muon-generation product, at least as heavy as the muon; so `μ → eγ` and
every other neutrino-free final either changes the generation (weak) or is closed. -/
theorem muon_fastest : FastestClass .muon .weak := by
  refine ⟨⟨[.electron, .neutrino, .antineutrino], muon_decay, muon_decay_weak⟩, ?_⟩
  intro ds hdec
  by_cases hweak : hasNeutrino ds = true ∨ ¬ flavorKept .muon ds ∨ ¬ leptonGenKept .muon ds
  · have hc : channelClass .muon ds = .weak := by simp [channelClass, hweak]
    rw [hc]
  · exfalso
    have hk : leptonGenKept .muon ds := by
      by_contra h
      exact hweak (Or.inr (Or.inr h))
    have hm : leptonGenCount Species.muon.constituents (E8Substrate.Generation.key 0) ≠ 0 := by
      decide +kernel
    have hs := hk (E8Substrate.Generation.key 0) (by simp)
    obtain ⟨d, hd, hd0⟩ :
        ∃ d ∈ ds, leptonGenCount d.constituents (E8Substrate.Generation.key 0) ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hm
      rw [← hs]
      unfold pLeptonGen
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact hno e he
    have h1 := muon_le_key0 d hd0
    have h2 := le_pMass_of_mem d ds hd
    linarith [decay_lighter hdec]

/-- **`μ → eγ` is a weak channel**: it changes the charged lepton's generation. -/
theorem muon_egamma_weak : channelClass .muon [.electron, .photon] = .weak := by
  decide +kernel

end HadronTransitions.ChannelClass
