import PMElementaryParticles.CatalogueSelection
import PMElementaryParticles.MuonLifetime
import PMElementaryParticles.TauLifetime
import PMElementaryParticles.DecayLaw
import PMKAutomaton.LightSpectrum
import PersistenceMechanics.DecayChannel

/-!
# Operational light-mode Margin and charged-current Toll

Margin is an energy release to a cheaper destructive final state carrying the
same Q/B/L labels. CheaperGaps contains those positive releases; Margin is an
IsLeast certificate for the nearest such release, if one exists. A stable
state has no cheaper final, not a fabricated zero or infinite gap. This is
not the generic real-record deviation W/k and not a carrier-ratio radius.

Mode masses, catalogue identification, nonnegative final energies and the
actual decay operator are explicit inputs. An Economy zero mode is immune
to strictly cheaper finals when all final energies are nonnegative. A general
positive lightest single-particle mass instead needs an all-final threshold:
CatalogueSelection.single_sector_minimum_insufficient already refutes the
single-entry inference. ThresholdStable is sufficient via threshold_forbids_decay.

Ordering and Q/B/L do NOT prove charged-current-only decay. The existing
radiative_template admits a heavier charged lepton going to a lighter one
plus a photon. A nonzero physical radiative amplitude is not asserted, but
excluding it requires dynamics beyond the labels. ChargedCurrentOnly is kept
as a named decay-operator hypothesis. A specified weak final also needs its
neutrino threshold. Toll uses an admitted DecayChannel rate with a supplied
slow-rate ceiling, not a lifetime inferred from the energy gap. Muon and tau
links retain the existing lifetime/rate premises; no legacy mass is identified
with a light-spectrum eigenmode without the supplied mode map.
-/
noncomputable section
namespace PMElementaryParticles.SectorStability
open Catalogue CatalogueSelection
open PersistenceMechanics

/-- Positive energy distances to cheaper, label-allowed destructive finals. -/
def CheaperGaps (energy : Object → ℝ) (p : Object) : Set ℝ :=
 {gap | ∃ final : List Object, Allowed p final ∧ p ∉ final ∧
   gap=energy p-finalRestEnergy energy final ∧ 0<gap}

/-- Nearest cheaper energy distance, when a least positive gap exists. -/
def Margin (energy : Object → ℝ) (p : Object) (gap : ℝ) : Prop :=
 IsLeast (CheaperGaps energy p) gap

theorem margin_positive (energy : Object → ℝ) (p : Object) (gap : ℝ)
    (h : Margin energy p gap) : 0<gap := by
 obtain ⟨final,_,_,_,hp⟩ := h.1
 exact hp

theorem threshold_no_cheaper (energy : Object → ℝ) (p : Object)
    (hs : ThresholdStable energy p) : CheaperGaps energy p=∅ := by
 ext gap
 simp only [Set.mem_empty_iff_false, iff_false]
 rintro ⟨final,ha,hd,hgap,hp⟩
 apply threshold_forbids_decay energy p hs final ha hd
 dsimp [finalRestEnergy] at *
 linarith

/-- At first-order zero energy, nonnegative many-body final energies already
exclude every strictly cheaper state, independently of an arity cut-off. -/
theorem zero_mode_no_cheaper (energy : Object → ℝ) (p : Object)
    (hp : energy p=0) (hn : ∀ o, 0≤energy o) : CheaperGaps energy p=∅ := by
 ext gap
 simp only [Set.mem_empty_iff_false, iff_false]
 rintro ⟨final,_,_,hgap,hpos⟩
 have hf : 0≤finalRestEnergy energy final := by
  unfold finalRestEnergy
  exact List.sum_nonneg (by intro x hx; obtain ⟨o,_,rfl⟩ := List.mem_map.mp hx; exact hn o)
 rw [hp] at hgap
 linarith

/-- The existing forward closed forms give a strict heavy ordering on this
nondegenerate domain; no ordering is inferred at its degenerate points. -/
theorem forward_strict_order (k t : ℝ) (hk : 0<k) (ht : 2≤t) :
    0<PMKAutomaton.LightSpectrum.plusSmall k t ∧
      PMKAutomaton.LightSpectrum.plusSmall k t<PMKAutomaton.LightSpectrum.plusLarge k t := by
 obtain ⟨ha,_,hp,_⟩ := PMKAutomaton.LightSpectrum.plus_masses k t
 have ht0 : 0<t := by linarith
 have hprod : 0<PMKAutomaton.LightSpectrum.plusSmall k t*
     PMKAutomaton.LightSpectrum.plusLarge k t := by
  rw [hp]
  unfold PMKAutomaton.LightSpectrum.plusProduct
  positivity
 have hapos : 0<PMKAutomaton.LightSpectrum.plusSmall k t := by nlinarith
 have hsq : 4≤t^2 := by nlinarith
 have hfour : 1<t^4 := by nlinarith [sq_nonneg (t^2-4)]
 have hgap : 0<k^2*|t^4-1| :=
  mul_pos (sq_pos_of_pos hk) (abs_pos.mpr (by linarith))
 refine ⟨hapos,?_⟩
 dsimp [PMKAutomaton.LightSpectrum.plusSmall,PMKAutomaton.LightSpectrum.plusLarge]
 nlinarith

/-- Strict charged-lepton and neutrino ordering is an admitted mode reading.
LightSpectrum.plus_masses alone is non-strict and permits degeneracy. -/
structure ModeIdentification (energy : Object → ℝ) where
 key : Fin 3 → EPSpine.Generation
 charged : Fin 3 → ℝ
 neutral : Fin 3 → ℝ
 charged_energy : ∀ i, energy (chargedLepton (key i))=charged i
 neutral_energy : ∀ i, energy (neutrino (key i))=neutral i
 charged_zero : charged 0=0
 neutral_zero : neutral 0=0
 charged_order : charged 0<charged 1 ∧ charged 1<charged 2
 neutral_order : neutral 0<neutral 1 ∧ neutral 1<neutral 2

theorem lightest_stable (energy : Object → ℝ) (m : ModeIdentification energy)
    (hn : ∀ o, 0≤energy o) :
    CheaperGaps energy (chargedLepton (m.key 0))=∅ ∧
    CheaperGaps energy (neutrino (m.key 0))=∅ :=
 ⟨zero_mode_no_cheaper energy _ ((m.charged_energy 0).trans m.charged_zero) hn,
  zero_mode_no_cheaper energy _ ((m.neutral_energy 0).trans m.neutral_zero) hn⟩

/-- Q/B/L conserve the labels of a radiative lower-generation final. Hence
those conservation laws cannot alone imply charged-current exclusivity. -/
theorem radiative_cheaper (energy : Object → ℝ) (g h : EPSpine.Generation)
    (hph : energy photon=0) (hE : energy (chargedLepton h)<energy (chargedLepton g)) :
    energy (chargedLepton g)-energy (chargedLepton h) ∈ CheaperGaps energy (chargedLepton g) := by
 have hne : chargedLepton g ≠ chargedLepton h := by
  intro he; rw [he] at hE; exact lt_irrefl _ hE
 refine ⟨[chargedLepton h,photon], radiative_template g h, ?_, ?_, sub_pos.mpr hE⟩
 · have hgh : g≠h := by intro h; apply hne; rw [h]
   simp [chargedLepton,photon,hgh]
 · simp [finalRestEnergy,hph]

theorem heavy_positive_gaps (energy : Object → ℝ) (m : ModeIdentification energy)
    (hph : energy photon=0) :
    (CheaperGaps energy (chargedLepton (m.key 1))).Nonempty ∧
    (CheaperGaps energy (chargedLepton (m.key 2))).Nonempty := by
 have h01 : energy (chargedLepton (m.key 0))<energy (chargedLepton (m.key 1)) := by
  rw [m.charged_energy,m.charged_energy]; exact m.charged_order.1
 have h02 : energy (chargedLepton (m.key 0))<energy (chargedLepton (m.key 2)) := by
  rw [m.charged_energy,m.charged_energy]; exact m.charged_order.1.trans m.charged_order.2
 exact ⟨⟨_,radiative_cheaper energy _ _ hph h01⟩,⟨_,radiative_cheaper energy _ _ hph h02⟩⟩

/-- The actual weak three-body final needs its own neutrino threshold. -/
theorem charged_current_gap (energy : Object → ℝ) (g h : EPSpine.Generation)
    (hE : energy (chargedLepton h)+energy (neutrino g)+energy (neutrino h true)<
      energy (chargedLepton g)) (hne : chargedLepton g ≠ chargedLepton h) :
    energy (chargedLepton g)-(energy (chargedLepton h)+energy (neutrino g)+
      energy (neutrino h true)) ∈ CheaperGaps energy (chargedLepton g) := by
 refine ⟨[chargedLepton h,neutrino g,neutrino h true],leptonic_template g h,?_,?_,sub_pos.mpr hE⟩
 · have hgh : g≠h := by intro h; apply hne; rw [h]
   simp [chargedLepton,neutrino,hgh]
 · simp [finalRestEnergy]; ring

/-- Operator admission, not a consequence of Q/B/L or of mass ordering. -/
def ChargedCurrentOnly (decays chargedCurrent : Object → List Object → Prop) (p : Object) : Prop :=
 ∀ final, decays p final → chargedCurrent p final

/-- Toll is an admitted slow decay channel. Its rate ceiling and physical
channel identification are supplied, not computed from Margin. -/
def Toll (decays chargedCurrent : Object → List Object → Prop) (p : Object)
    (channel : Decay.DecayChannel) (beta hazard ceiling : ℝ) : Prop :=
 ChargedCurrentOnly decays chargedCurrent p ∧ hazard=Decay.rate beta channel ∧
   0<hazard ∧ hazard≤ceiling

theorem decay_through_toll (decays chargedCurrent : Object → List Object → Prop)
    (p : Object) (channel : Decay.DecayChannel) (beta hazard ceiling : ℝ)
    (ht : Toll decays chargedCurrent p channel beta hazard ceiling)
    (final : List Object) (hd : decays p final) : chargedCurrent p final := ht.1 final hd

/-- Link an admitted second-generation rate to the existing muon lifetime;
the equality of rates is the physical mode/legacy-width bridge. -/
theorem muon_lifetime_link (channel : Decay.DecayChannel) (beta : ℝ)
    (h : Decay.rate beta channel=MuonLifetime.muonWidth) :
    1/Decay.rate beta channel=MuonLifetime.muonLifetime := by
 rw [h,MuonLifetime.muonLifetime_eq]

/-- Total tau lifetime bridge with its existing supplied muon-time and
branching inputs; no equality to a new light-spectrum hazard is assumed. -/
theorem tau_lifetime_link (channel : Decay.DecayChannel) (beta muonTime branch : ℝ)
    (h : Decay.rate beta channel=1/TauLifetime.tauLife muonTime branch) :
    1/Decay.rate beta channel=TauLifetime.tauLife muonTime branch := by
 rw [h]
 simp

/-- The tau contact-rate comparison works for supplied mode energies; its
electronic branching fraction and total lifetime remain separate inputs. -/
theorem tau_rate_link (G second third : ℝ) (hG : G≠0) (hm : second≠0) :
    (∫ E in (0:ℝ)..(third/2), MuonRate.rate G third E) /
      (∫ E in (0:ℝ)..(second/2), MuonRate.rate G second E)=(third/second)^5 :=
 TauLifetime.rate_ratio G second third hG hm

end PMElementaryParticles.SectorStability
