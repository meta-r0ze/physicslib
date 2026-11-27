import PMKAutomaton.LocalMassObstruction
import PMKAutomaton.SiteClockPacket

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
noncomputable section
namespace PMKAutomaton.ClockMassObstruction
open PMKAutomaton.AutonomousRing PMKAutomaton.LocalMassObstruction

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

end PMKAutomaton.ClockMassObstruction
