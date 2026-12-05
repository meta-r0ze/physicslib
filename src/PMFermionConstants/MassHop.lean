import PMElementaryParticles.EPLabelGen
import PMKAutomaton.ClockSymmetry

/-!
# The mass hop: the one generation-dependent step

KA proves that every spacetime update has glue key zero and the same counts at every
key (`PMKAutomaton.LineCount.root_zero_key`, `root_counts_at_key`). So A-side dynamics
cannot tell generations apart. The mass link from a left-handed lepton record to its
right-handed partner does change the key: the two sit in different classes.

`hopRoots g s` are the E8 roots whose internal projection is the difference of the two
carriers (right minus left) of generation `g`, sign `s`. They are exactly the roots that
carry a left packet to a right packet (`hop_moves_packets`).

| EP placed index | Hop key | Clock readings (s = 1) | In-phase hops per sign | Mean advance |
| --- | --- | --- | --- | --- |
| 0 | (0,1), clock | 0, 1 x6, 2 | 1 | 1 |
| 1 | (1,0), reference | 0 x4, 1 x4 | 4 | 1/2 |
| 2 | (1,1), neither | -2 x4, -1 x4 | 0 | 3/2 |

The hop key is EP's placed generation key (PMFlavor OVERVIEW). The in-phase hops over
both signs are 2, 8, 0: the silent-root counts of `GenerationClock.silent_tier_square`.
Those counts are mass-hop facts. Each left packet has four hops (`hops_per_packet`). Only
the reference generation has a rest packet, one whose four hops all stay in phase
(`rest_packet_iff`, `in_phase_per_packet`). These are finite lattice facts; no rate, price or held
region is selected here.
-/
namespace PMFermionConstants.MassHop
open PMKAutomaton.ClockRing PMKAutomaton.ClockAlignment PMKAutomaton.ClockSymmetry
open PMConstants.PacketGaugeActions PMElementaryParticles.EPLabelGen

/-- Left-handed lepton channel of sign `s`. -/
def leptonL (s : Fin 2) : Channels := .inr (.inr (.inl s))

/-- Right-handed lepton channel of sign `s`. -/
def leptonR (s : Fin 2) : Channels := .inr (.inr (.inr s))

/-- The packet roots of a channel: roots whose internal projection is its carrier. -/
def packets (g : Fin 3) (c : Channels) : List V :=
  rootList.filter fun r => internalProjection r = channelE8Gen g c

/-- The mass-hop roots of generation `g`, sign `s`. -/
def hopRoots (g : Fin 3) (s : Fin 2) : List V :=
  rootList.filter fun r => internalProjection r = channelE8Gen g (leptonR s) - channelE8Gen g (leptonL s)

/-- EP's placed generation keys. -/
def placedKey : Fin 3 → ZMod 2 × ZMod 2 := ![(0,1), (1,0), (1,1)]

theorem hop_count : ∀ g s, (hopRoots g s).length = 8 := by decide +kernel

/-- **The hop key is the generation key.** -/
theorem hop_key : ∀ g s, ∀ r ∈ hopRoots g s, glueKey r = placedKey g := by decide +kernel

/-- Every hop root carries some left packet to a right packet. -/
theorem hop_moves_packets : ∀ g s,
    ((hopRoots g s).all fun r =>
      (packets g (leptonL s)).any fun p => decide (p + r ∈ packets g (leptonR s))) = true := by
  decide +kernel

/-- Clock readings of the hop roots, sign 1. -/
theorem hop_readings :
    ((hopRoots 0 1).map clockReading).Perm [0, 1, 1, 1, 1, 1, 1, 2] ∧
    ((hopRoots 1 1).map clockReading).Perm [0, 0, 0, 0, 1, 1, 1, 1] ∧
    ((hopRoots 2 1).map clockReading).Perm [-2, -2, -2, -2, -1, -1, -1, -1] := by
  decide +kernel

/-- The other sign reads the negatives. -/
theorem hop_readings_reverse : ∀ g,
    ((hopRoots g 0).map clockReading).Perm ((hopRoots g 1).map fun r => -clockReading r) := by
  decide +kernel

/-- In-phase hops per sign: 1, 4, 0. -/
theorem in_phase_hops : ∀ s,
    (hopRoots 0 s).countP (fun r => clockReading r = 0) = 1 ∧
    (hopRoots 1 s).countP (fun r => clockReading r = 0) = 4 ∧
    (hopRoots 2 s).countP (fun r => clockReading r = 0) = 0 := by
  decide +kernel

/-- The hops available from one left packet `p`. -/
def hopsFrom (g : Fin 3) (s : Fin 2) (p : V) : List V :=
  (hopRoots g s).filter fun r => p + r ∈ packets g (leptonR s)

/-- The in-phase hops available from one left packet. -/
def inPhaseFrom (g : Fin 3) (s : Fin 2) (p : V) : ℕ :=
  (hopsFrom g s p).countP fun r => clockReading r = 0

/-- Every left packet has four hops. -/
theorem hops_per_packet : ∀ g s, ∀ p ∈ packets g (leptonL s), (hopsFrom g s p).length = 4 := by
  decide +kernel

/-- In-phase hops per left packet, by generation. -/
theorem in_phase_per_packet : ∀ s,
    ((packets 1 (leptonL s)).map (inPhaseFrom 1 s)).Perm [4, 2, 2, 2, 2, 2, 2, 0] ∧
    ((packets 0 (leptonL s)).map (inPhaseFrom 0 s)).Perm [1, 1, 1, 1, 0, 0, 0, 0] ∧
    ((packets 2 (leptonL s)).map (inPhaseFrom 2 s)).Perm [0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- **Only the reference generation has a rest packet.** At placed index 1 there is a left
packet whose four mass hops all stay in phase; at the other indices there is none. -/
theorem rest_packet_iff : ∀ g s,
    ((packets g (leptonL s)).any fun p => (hopsFrom g s p).all fun r => clockReading r = 0) =
      decide (g = 1) := by
  decide +kernel

end PMFermionConstants.MassHop
