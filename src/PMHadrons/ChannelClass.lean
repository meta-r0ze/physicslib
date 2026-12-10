import PMHadrons.Particle

/-!
# The first open channel's class, read from labels

Every composite except the proton has a lighter cohort with the same conserved labels, so it fails
Margin against it (PMHadrons OVERVIEW, "Which pillar fails first"). Its lifetime class is the
Protocol slot of the first open channel (`PersistenceMechanics.DecayChannel`): strong (`O(1)`),
electromagnetic (`α²`) or weak (`G_F²`). This module reads the class from labels:

* weak: a neutrino is produced, or the net quark-flavour count changes (`flavourKept` fails);
* strong: flavour kept, no neutrino, all products hadrons;
* electromagnetic: flavour kept, no neutrino, some product not a hadron.

`pion0_ee_em`, `pionPlus_enu_weak`, `kaonPlus_enu_weak`, `pionPlus_munu_weak`,
`neutron_beta_weak`, `kaonPlus_pipi_weak`: the classes of allowed channels (each also proved
allowed, `ParticleDecay`). The Δ (strong) is not a `Species`.
-/

namespace PMHadrons.ChannelClass
open PMHadrons

set_option linter.dupNamespace false

inductive ChannelClass | strong | electromagnetic | weak
  deriving DecidableEq, Repr

/-- `+1` for a quark of key `g` and weak sign `w`, `−1` for its antiquark, else `0`. -/
def flavourOn (g : PMSubstrate.Generation) (w : Fin 2) : PMElementaryParticles.Catalogue.Object → ℤ
  | .inl (anti, g', .inl (_, w')) => if g' = g ∧ w' = w then (if anti then -1 else 1) else 0
  | _ => 0

def flavourCount (x : Composite) (g : PMSubstrate.Generation) (w : Fin 2) : ℤ :=
  (x.map (flavourOn g w)).sum

/-- Products' total flavour count. -/
def pFlavour (ds : List Species) (g : PMSubstrate.Generation) (w : Fin 2) : ℤ :=
  (ds.map fun s => flavourCount s.constituents g w).sum

def flavourKept (p : Species) (ds : List Species) : Prop :=
  ∀ g ∈ [Composite.light, Composite.strange], ∀ w : Fin 2,
    pFlavour ds g w = flavourCount p.constituents g w

instance (p : Species) (ds : List Species) : Decidable (flavourKept p ds) := by
  unfold flavourKept; infer_instance

def isHadron : Species → Bool
  | .proton | .neutron | .pion0 | .pionPlus | .kaon0 | .kaonPlus => true
  | _ => false

def hasNeutrino (ds : List Species) : Bool :=
  ds.contains .neutrino || ds.contains .antineutrino

def channelClass (p : Species) (ds : List Species) : ChannelClass :=
  if hasNeutrino ds = true ∨ ¬ flavourKept p ds then .weak
  else if ds.all isHadron = true then .strong
  else .electromagnetic

theorem pion0_ee_allowed : ParticleDecay .pion0 [.electron, .positron] := by
  have hp := PMHadrons.CompositeMasses.pion0_value
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [pMass, Species.mass]
    linarith

theorem kaonPlus_pipi_allowed : ParticleDecay .kaonPlus [.pionPlus, .pion0] := by
  have hk := PMHadrons.CompositeMasses.kaonPlus_value
  have h1 := PMHadrons.CompositeMasses.pionPlus_value
  have h2 := PMHadrons.CompositeMasses.pion0_value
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
  have hp := PMHadrons.CompositeMasses.pionPlus_value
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
  have hk := PMHadrons.CompositeMasses.kaonPlus_value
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
  have hp := PMHadrons.CompositeMasses.pion0_value
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [pMass, Species.mass]
    linarith

theorem pion0_gammagamma_em : channelClass .pion0 [.photon, .photon] = .electromagnetic := by
  decide +kernel

end PMHadrons.ChannelClass
