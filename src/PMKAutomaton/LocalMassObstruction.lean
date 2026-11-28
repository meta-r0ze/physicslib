import PMKAutomaton.AutonomousCensus
import PMKAutomaton.SiteClockPacket

/-!
# A conditional obstruction to local at-rest mass normalization

Two static-marker one-packet programs have marker separations 12 and 20 on
the 43-ring. Their returns take 24 and 40 ticks, respectively, with two
reversals and zero displacement. Their reversal averages are 43/12 and 43/20.

They have exactly the same multiset of five-site neighbourhoods. Therefore
EVERY homogeneous additive radius-two density has the same sum on both.
No such density can equal the two different reversal averages. This rules
out the stronger normalization on all these at-rest joint patterns, even
before requiring density conservation. It does not rule out a conserved
energy with a different normalization, a nonlocal quantity, or a restriction
to another admitted state family. It is not a choice of physical energy.
-/
noncomputable section
namespace PMKAutomaton.LocalMassObstruction
open PMKAutomaton.AutonomousRing

def trapped (gap : Fin 43) : OnePacket 43 :=
  ((4,false),fun x => decide (x = 0 ∨ x = gap))

def neighbourhood {A : Type*} (s : Fin 43 → A) (x : Fin 43) : Fin 5 → A :=
  fun j => s (x + ⟨j.val,by omega⟩)

def words {A : Type*} (s : Fin 43 → A) : Multiset (Fin 5 → A) :=
  (Finset.univ : Finset (Fin 43)).val.map (neighbourhood s)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem equal_neighbourhood_multisets : words (embed (trapped 12)) = words (embed (trapped 20)) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem trapped_returns : ∀ b,
    (packetStep (explicitRule 0 b))^[24] (trapped 12) = trapped 12 ∧
      nativeReversals (explicitRule 0 b) (trapped 12) 24 = 2 ∧
      displacement (explicitRule 0 b) (trapped 12) 24 = 0 ∧
    (packetStep (explicitRule 0 b))^[40] (trapped 20) = trapped 20 ∧
      nativeReversals (explicitRule 0 b) (trapped 20) 40 = 2 ∧
      displacement (explicitRule 0 b) (trapped 20) 40 = 0 := by decide +kernel

def densitySum {A : Type*} (density : (Fin 5 → A) → ℚ) (s : Fin 43 → A) : ℚ :=
  ∑ x, density (neighbourhood s x)

theorem all_density_sums_equal (density : (Fin 5 → Site) → ℚ) :
    densitySum density (embed (trapped 12)) = densitySum density (embed (trapped 20)) := by
  have h := congrArg (fun m : Multiset (Fin 5 → Site) => (m.map density).sum) equal_neighbourhood_multisets
  simpa [words,Multiset.map_map,densitySum,Finset.sum] using h

/-- Applies only if both at-rest joint patterns must have energy equal to
reversal average. It is not an unconditional no-energy theorem. -/
theorem no_joint_turn_normalization :
    ¬ ∃ density : (Fin 5 → Site) → ℚ,
      densitySum density (embed (trapped 12)) = 43/12 ∧
      densitySum density (embed (trapped 20)) = 43/20 := by
  rintro ⟨density,h12,h20⟩
  have he := all_density_sums_equal density
  rw [h12,h20] at he
  norm_num at he

end PMKAutomaton.LocalMassObstruction

/-!
# Locality obstruction for joint clock/packet at-rest normalization

Both samples have the same stored-clock field (phase five, with a single
phase-six site at zero), one forward packet, and zero markers. The packet
starts at site six or site ten. Every five-site neighbourhood has the same
multiplicity in the two snapshots. Their full native returns nevertheless
have reversal averages 3/2 and 1, with zero displacement in both cases.

Therefore no homogeneous additive radius-two density on the ENTIRE joint
clock/packet/marker alphabet can equal those averages on both samples.
Conservation cannot fix this: equality of all local density sums holds
without any conservation hypothesis. This is conditional on admitting both
joint patterns and imposing the stated normalization on each. It says
nothing against number-normalization restricted to uniform backgrounds,
or an energy that includes a different valuation of motion and background.
-/

namespace PMKAutomaton.LocalMassObstruction
open PMKAutomaton.AutonomousRing

def packet (x : Fin 43) : PhaseTimedRing.Packet 43 := (5,((x,false),fun _ => false))

def sample (x : Fin 43) : SiteClockPacket.State 43 :=
  SiteClockPacket.fromProfile SiteClockPacket.oneError (packet x)

def snapshot (s : SiteClockPacket.State 43) : Fin 43 → Fin 43 × Site :=
  fun x => (s.1 x,embed s.2 x)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem equal_joint_neighbourhoods : words (snapshot (sample 6)) = words (snapshot (sample 10)) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sample_returns :
    (SiteClockPacket.chartStep SiteClockPacket.oneError)^[172] (packet 6) = packet 6 ∧
      SiteClockPacket.chartTurns SiteClockPacket.oneError (packet 6) 172 = 6 ∧
      SiteClockPacket.chartDrift SiteClockPacket.oneError (packet 6) 172 = 0 ∧
    (SiteClockPacket.chartStep SiteClockPacket.oneError)^[86] (packet 10) = packet 10 ∧
      SiteClockPacket.chartTurns SiteClockPacket.oneError (packet 10) 86 = 2 ∧
      SiteClockPacket.chartDrift SiteClockPacket.oneError (packet 10) 86 = 0 := by decide +kernel

theorem native_at_rest_returns :
    SiteClockPacket.step^[172] (sample 6) = sample 6 ∧
      SiteClockPacket.drift (sample 6) 172 = 0 ∧
      average (SiteClockPacket.turns (sample 6) 172) 172 = 3/2 ∧
    SiteClockPacket.step^[86] (sample 10) = sample 10 ∧
      SiteClockPacket.drift (sample 10) 86 = 0 ∧
      average (SiteClockPacket.turns (sample 10) 86) 86 = 1 := by
  simp only [sample,SiteClockPacket.profile_iterate,SiteClockPacket.profile_drift,SiteClockPacket.profile_turns]
  rw [sample_returns.1,sample_returns.2.1,sample_returns.2.2.1,
    sample_returns.2.2.2.1,sample_returns.2.2.2.2.1,sample_returns.2.2.2.2.2]
  norm_num [average,PMSubstrate.E8Values.Delta,PMSubstrate.E8Values.Delta_eq]

theorem joint_density_sums_equal (density : (Fin 5 → (Fin 43 × Site)) → ℚ) :
    densitySum density (snapshot (sample 6)) = densitySum density (snapshot (sample 10)) := by
  have h := congrArg (fun m : Multiset (Fin 5 → (Fin 43 × Site)) => (m.map density).sum) equal_joint_neighbourhoods
  simpa [words,Multiset.map_map,densitySum,Finset.sum] using h

theorem no_joint_at_rest_normalization :
    ¬ ∃ density : (Fin 5 → (Fin 43 × Site)) → ℚ,
      densitySum density (snapshot (sample 6)) = 3/2 ∧
      densitySum density (snapshot (sample 10)) = 1 := by
  rintro ⟨density,h6,h10⟩
  have he := joint_density_sums_equal density
  rw [h6,h10] at he
  norm_num at he


end PMKAutomaton.LocalMassObstruction
