import PMElementaryParticles.CatalogueSelection
import PMElementaryParticlesDecay.MuonRate
import PMElementaryParticlesDecay.DecayLaw
import PersistenceMechanics.DecayChannel

/-!
# Cheaper finals, charged-current-only decay and slow channels

`CheaperGaps` holds the positive energy releases to cheaper finals that the labels allow. A final is
isolated (colour singlets) and does not contain the parent's record, as in
`CatalogueSelection.ThresholdStable`. `NearestGap` is an `IsLeast` certificate for the nearest such
release, if one exists. A ThresholdStable record has no cheaper final (`threshold_no_cheaper`); the
electron instance is `ElectronThreshold`.

Ordering and Q/B/L do NOT prove charged-current-only decay: `radiative_cheaper` admits a heavier
charged lepton going to a lighter one plus a photon. A nonzero radiative amplitude is not asserted,
but excluding it needs dynamics beyond the labels. `ChargedCurrentOnly` is a named decay-operator
hypothesis. The weak three-body final needs its neutrino threshold (`charged_current_gap`).
`SlowChannel` uses an admitted DecayChannel rate with a supplied rate ceiling, not a lifetime
inferred from the energy gap.
-/
noncomputable section
namespace PMElementaryParticlesDecay.SectorStability
open PMElementaryParticles
open Catalogue CatalogueSelection
open PersistenceMechanics

/-- Positive energy distances to cheaper, label-allowed isolated finals without the parent's
record. -/
def CheaperGaps (energy : Object → ℝ) (p : Object) : Set ℝ :=
 {gap | ∃ final : List Object, Allowed p final ∧ (∀ o ∈ final, colourSinglet o) ∧
   (∀ o ∈ final, ¬ sameRecord o p) ∧ gap=energy p-finalRestEnergy energy final ∧ 0<gap}

/-- Nearest cheaper energy distance, when a least positive gap exists. -/
def NearestGap (energy : Object → ℝ) (p : Object) (gap : ℝ) : Prop :=
 IsLeast (CheaperGaps energy p) gap

theorem nearest_gap_positive (energy : Object → ℝ) (p : Object) (gap : ℝ)
    (h : NearestGap energy p gap) : 0<gap := by
 obtain ⟨final,_,_,_,_,hp⟩ := h.1
 exact hp

theorem threshold_no_cheaper (energy : Object → ℝ) (p : Object)
    (hs : ThresholdStable energy p) : CheaperGaps energy p=∅ := by
 ext gap
 simp only [Set.mem_empty_iff_false, iff_false]
 rintro ⟨final,ha,hcol,hrec,hgap,hp⟩
 apply threshold_forbids_decay energy p hs final ha hcol hrec
 linarith

/-- The radiative final is isolated and does not contain the parent's record. -/
theorem radiative_isolated : ∀ g h : PMSubstrate.Generation, g ≠ h →
    (∀ o ∈ [chargedLepton h,photon], colourSinglet o) ∧
      (∀ o ∈ [chargedLepton h,photon], ¬ sameRecord o (chargedLepton g)) := by
 decide +kernel

/-- Q/B/L conserve the labels of a radiative lower-generation final. Hence
those conservation laws cannot alone imply charged-current exclusivity. -/
theorem radiative_cheaper (energy : Object → ℝ) (g h : PMSubstrate.Generation) (hgh : g ≠ h)
    (hph : energy photon=0) (hE : energy (chargedLepton h)<energy (chargedLepton g)) :
    energy (chargedLepton g)-energy (chargedLepton h) ∈ CheaperGaps energy (chargedLepton g) := by
 obtain ⟨hcol,hrec⟩ := radiative_isolated g h hgh
 refine ⟨[chargedLepton h,photon], radiative_template g h, hcol, hrec, ?_, sub_pos.mpr hE⟩
 simp [finalRestEnergy,hph]

/-- The weak three-body final is isolated and does not contain the parent's record. -/
theorem leptonic_isolated : ∀ g h : PMSubstrate.Generation, g ≠ h →
    (∀ o ∈ [chargedLepton h,neutrino g,neutrino h true], colourSinglet o) ∧
      (∀ o ∈ [chargedLepton h,neutrino g,neutrino h true], ¬ sameRecord o (chargedLepton g)) := by
 decide +kernel

/-- The actual weak three-body final needs its own neutrino threshold. -/
theorem charged_current_gap (energy : Object → ℝ) (g h : PMSubstrate.Generation) (hgh : g ≠ h)
    (hE : energy (chargedLepton h)+energy (neutrino g)+energy (neutrino h true)<
      energy (chargedLepton g)) :
    energy (chargedLepton g)-(energy (chargedLepton h)+energy (neutrino g)+
      energy (neutrino h true)) ∈ CheaperGaps energy (chargedLepton g) := by
 obtain ⟨hcol,hrec⟩ := leptonic_isolated g h hgh
 refine ⟨[chargedLepton h,neutrino g,neutrino h true],leptonic_template g h,hcol,hrec,?_,
   sub_pos.mpr hE⟩
 simp [finalRestEnergy]; ring

/-- Operator admission, not a consequence of Q/B/L or of mass ordering. -/
def ChargedCurrentOnly (decays chargedCurrent : Object → List Object → Prop) (p : Object) : Prop :=
 ∀ final, decays p final → chargedCurrent p final

/-- An admitted slow decay channel. Its rate ceiling and physical channel identification are
supplied, not computed from the gap. -/
def SlowChannel (decays chargedCurrent : Object → List Object → Prop) (p : Object)
    (channel : Decay.DecayChannel) (beta hazard ceiling : ℝ) : Prop :=
 ChargedCurrentOnly decays chargedCurrent p ∧ hazard=Decay.rate beta channel ∧
   0<hazard ∧ hazard≤ceiling

theorem decay_through_slow_channel (decays chargedCurrent : Object → List Object → Prop)
    (p : Object) (channel : Decay.DecayChannel) (beta hazard ceiling : ℝ)
    (ht : SlowChannel decays chargedCurrent p channel beta hazard ceiling)
    (final : List Object) (hd : decays p final) : chargedCurrent p final := ht.1 final hd

/-- The tau contact-rate comparison works for supplied mode energies; its
electronic branching fraction and total lifetime remain separate inputs. -/
theorem tau_rate_link (G second third : ℝ) (hG : G≠0) (hm : second≠0) :
    (∫ E in (0:ℝ)..(third/2), MuonRate.rate G third E) /
      (∫ E in (0:ℝ)..(second/2), MuonRate.rate G second E)=(third/second)^5 :=
 MuonRate.rate_ratio G second third hG hm

end PMElementaryParticlesDecay.SectorStability
