import ParticleAction.EPLabelGen
import ParticleSubstrate.ClockSymmetry
import ParticleSubstrate.SilentFrame
import ParticleAction.Catalogue
import E8Transitions.Still
/-!
# The mass hop: the one generation-dependent step

ParticleSubstrate proves that every spacetime update has glue key zero and the same counts at every
key (`ParticleSubstrate.LineCount.root_zero_key`, `root_counts_at_key`). So A-side dynamics
cannot tell generations apart. The mass link from a left-handed lepton record to its
right-handed partner does change the key: the two sit in different classes.

`hopRoots g s` are the E8 roots whose internal projection is the difference of the two
carriers (right minus left) of generation `g`, sign `s`. They are exactly the roots that
carry a left packet to a right packet (`hop_moves_packets`).

| ParticleAction placed index | Hop key | Clock readings (s = 1, charged lepton) | In-phase hops per sign | Mean advance |
| --- | --- | --- | --- | --- |
| 0 | (0,1), clock | 0, 1 x6, 2 | 1 | 1 |
| 1 | (1,0), reference | 0 x4, 1 x4 | 4 | 1/2 |
| 2 | (1,1), neither | -2 x4, -1 x4 | 0 | 3/2 |

The hop key is ParticleAction's placed generation key (ParticleTransfer OVERVIEW). The in-phase hops over
both signs are 2, 8, 0: the silent-root counts of `GenerationClock.silent_tier_square`.
Those counts are mass-hop facts. Each left packet has four hops (`hops_per_packet`). Only
the reference generation has a rest packet, one whose four hops all stay in phase
(`rest_packet_iff`, `in_phase_per_packet`). Sign 0 (T3 = +1/2) and sign 1 (T3 = -1/2) have
antipodal links (`isospin_links_antipodal`), so both have the same phase statistics.
On a forward-only clock the reference generation's link always closes within a tick, the
clock generation's has long and closing branches, the third generation's has only long ones
(`long_round_trips`, `closing_pattern`).

All facts here use the certified placement of `E8Action.ClockAlignment`. They use only
pairings, roots and clock readings. Each of the ten aligned placements is the image of the
certified one under a word of clock-silent reflections: an isometry that keeps every clock
reading (`ClockSymmetry.moveBy_preserves_clockReading`, `moved_placements_aligned`). So every
fact here holds on every placement, with the carriers moved by the same word; only the names
of the glue keys may permute. `tools/mass_hop_placements.py` recomputes the data directly.
-/
namespace ParticleAction.MassHop
open E8Action.ClockRing E8Action.ClockAlignment ParticleSubstrate.ClockSymmetry
open E8Constants.PacketGaugeActions ParticleAction.EPLabelGen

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

/-- ParticleAction's placed generation keys. -/

theorem hop_count : ∀ g s, (hopRoots g s).length = 8 := by decide +kernel

/-- **A packet is a label and not a step.** If it were the step of its particle, the left lepton could stay in place in one generation and in no other. So particles of different generations would
move in different ways. -/
theorem packet_is_not_step : ∀ g : Fin 3, ∀ s : Fin 2, ((packets g (leptonL s)).filter fun p => E8Transitions.Space.place p = 0).length = if g = 1 then 2 else 0 := by decide +kernel

/-- **A message of light changes no hand.** No root of the spacetime D₄ is a mass hop, in any generation. -/
theorem light_has_no_hop : ∀ g s, ∀ r ∈ E8Action.ClockAlignment.spacetimeRoots, r ∉ hopRoots g s := by decide +kernel

/-- **The hidden label of a tick is a hop of one generation.** Two ticks with one place differ by `±cu` (`E8Transitions.Still.hidden_iff`). `cu` changes the hand at the placed index `0`, and at no other. -/
theorem clock_label : ∀ g s, E8Substrate.ClockPlane.cu ∈ hopRoots g s ↔ g = 0 ∧ s = 0 := by decide +kernel

/-- **The hop key is the generation key.** -/
theorem hop_key : ∀ g s, ∀ r ∈ hopRoots g s, glueKey r = (E8Substrate.Generation.key g).val := by decide +kernel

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

/-- **Each packet's four hops are a spacetime frame.** The spacetime parts of the four hops
from a left packet are mutually orthogonal with equal norm (`sectorProjection` is twice the
spacetime part): one hop per spacetime direction, `D = 4`. This holds at every generation
(a numerical check finds the same for the quark channels). -/
theorem hop_frame : ∀ g s, ∀ p ∈ packets g (leptonL s), ∀ r ∈ hopsFrom g s p, ∀ r' ∈ hopsFrom g s p,
    E8Substrate.Lattices.pairing (ParticleSubstrate.ClockSymmetry.sectorProjection r)
        (ParticleSubstrate.ClockSymmetry.sectorProjection r') = if r = r' then 4 else 0 := by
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

/-- **The two isospin links are antipodal.** Sign 0 (T3 = +1/2: the neutrino, and the
up quark on the colour axes) and sign 1 (T3 = -1/2: the electron, the down quark) have
hop roots that are exact negatives: the same root lines, opposite orientation. This is
`E8Constants.SectorLinks.hops` = (h, -h, -h, h) on the actual roots. -/
theorem isospin_links_antipodal : ∀ g,
    (hopRoots g 1).Perm ((hopRoots g 0).map fun r => -r) := by
  decide +kernel

/-- Return hops from a right packet `P` back to some left packet (charged-lepton sign). -/
def returnsFrom (g : Fin 3) (P : V) : List V :=
  (hopRoots g 1).filter fun r => P - r ∈ packets g (leptonL 1)

/-- Shortest forward-clock round trip after the forward hop `r`: the forward reading plus
the return reading, each taken in `0..42` (the clock only advances). -/
def bestReturn (g : Fin 3) (p r : V) : ℕ :=
  ((returnsFrom g (p + r)).map fun r' =>
    (clockReading r).val + (-clockReading r').val).foldr min 99

/-- Forward branches from a left packet whose shortest round trip takes most of a refresh. -/
def longBranches (g : Fin 3) (p : V) : ℕ :=
  (hopsFrom g 1 p).countP fun r => 42 ≤ bestReturn g p r

/-- **None, some, all.** On a forward-only clock, the reference generation's mass link
always closes within one tick; the clock generation has some branches (1 or 3 of 4) that
need most of a refresh to close; the third generation needs most of a refresh on every
branch. -/
theorem long_round_trips :
    ((packets 1 (leptonL 1)).map (longBranches 1)).Perm [0, 0, 0, 0, 0, 0, 0, 0] ∧
    ((packets 0 (leptonL 1)).map (longBranches 0)).Perm [1, 1, 1, 1, 3, 3, 3, 3] ∧
    ((packets 2 (leptonL 1)).map (longBranches 2)).Perm [4, 4, 4, 4, 4, 4, 4, 4] := by
  decide +kernel

/-- **Closing pattern by generation.** The reference generation has no long branch;
every packet of the clock generation has a long branch and a closing one; every branch of
the third generation is long and needs at least 42 ticks to close. -/
theorem closing_pattern :
    (∀ p ∈ packets 1 (leptonL 1), longBranches 1 p = 0) ∧
    (∀ p ∈ packets 0 (leptonL 1),
      0 < longBranches 0 p ∧ longBranches 0 p < (hopsFrom 0 1 p).length) ∧
    (∀ p ∈ packets 2 (leptonL 1),
      longBranches 2 p = (hopsFrom 2 1 p).length ∧ ∀ r ∈ hopsFrom 2 1 p, 42 ≤ bestReturn 2 p r) := by
  decide +kernel

/-- **The ladder orders the generations.** Only placed index 1 has no long branch from any
packet (least price, a point); only placed index 2 has only long branches (an area); index 0
is between. So the lightest charged-lepton generation is the reference key (1,0), then the
clock key (0,1), then (1,1). This uses no comparison and no ParticleTransfer reading. -/
theorem ladder_order : ∀ g : Fin 3,
    ((packets g (leptonL 1)).all fun p => longBranches g p = 0) = decide (g = 1) ∧
    ((packets g (leptonL 1)).all fun p => longBranches g p = (hopsFrom g 1 p).length) =
      decide (g = 2) := by
  decide +kernel

theorem ladder_keys :
    (E8Substrate.Generation.key 1).val = (1,0) ∧ (E8Substrate.Generation.key 0).val = (0,1) ∧
    (E8Substrate.Generation.key 2).val = (1,1) := ⟨rfl, rfl, rfl⟩

/-- **The third generation's carried lifetime is exactly one refresh.** Over every admitted
branch from every packet, the longest shortest-closure is 43 ticks = `Delta`. A held region
that covers every admitted history (`MinimumMargin.Persistent` quantifies the same way)
therefore carries each branch for `Delta` ticks, and one branch per tick gives `Delta * Delta`. -/
theorem third_lifetime_is_refresh : ∀ p ∈ packets 2 (leptonL 1),
    ((hopsFrom 2 1 p).map (bestReturn 2 p)).foldr max 0 = E8Substrate.E8Values.Delta := by
  decide +kernel

/-- **Where the third generation's frame returns land.** In half the left packets all four
frame branches (`hop_frame`) return exactly at the refresh (`Delta = 43` ticks); in the other
half three return one tick early (42) and one at the refresh. -/
theorem third_return_profile :
    ((packets 2 (leptonL 1)).map fun p =>
      (hopsFrom 2 1 p).countP fun r => bestReturn 2 p r = 43).Perm [4, 4, 4, 4, 1, 1, 1, 1] := by
  decide +kernel

/-! ## Quark and lepton links

The same construction for any left/right channel pair. By
`EPLabelGen.links_follow_sector_links` the up-quark link roots are the neutrino's and
the down-quark link roots the electron's; the packets differ by family. -/

/-- Mass-link roots from left channel `cL` to right channel `cR`. -/
def linkRoots (g : Fin 3) (cL cR : Channels) : List V :=
  rootList.filter fun r => internalProjection r = channelE8Gen g cR - channelE8Gen g cL

/-- For a left packet `p`: per forward branch, the shortest forward-clock round trip back
to some left packet; then the number of branches that need at least 42 ticks. -/
def longBranchesC (g : Fin 3) (cL cR : Channels) (p : V) : ℕ :=
  let H := linkRoots g cL cR
  let PL := packets g cL
  let PR := packets g cR
  ((H.filter fun r => p + r ∈ PR).map fun r =>
    ((H.filter fun r' => p + r - r' ∈ PL).map fun r' =>
      (clockReading r).val + (-clockReading r').val).foldr min 99).countP (42 ≤ ·)

/-- Long-branch counts over the left packets. -/
def longPattern (g : Fin 3) (cL cR : Channels) : List ℕ :=
  (packets g cL).map (longBranchesC g cL cR)

/-- Down quarks (sign 1, every colour) have the charged-lepton pattern. -/
theorem down_pattern : ∀ c : Fin 3,
    (longPattern 1 (.inl (c,1)) (.inr (.inl (c,1)))).Perm [0, 0, 0, 0, 0, 0, 0, 0] ∧
    (longPattern 0 (.inl (c,1)) (.inr (.inl (c,1)))).Perm [1, 1, 1, 1, 3, 3, 3, 3] ∧
    (longPattern 2 (.inl (c,1)) (.inr (.inl (c,1)))).Perm [4, 4, 4, 4, 4, 4, 4, 4] := by
  decide +kernel

/-- Up quarks (sign 0, every colour) have the neutrino's pattern. -/
theorem up_pattern : ∀ c : Fin 3,
    (longPattern 1 (.inl (c,0)) (.inr (.inl (c,0)))).Perm [0, 2, 2, 2, 2, 2, 2, 4] ∧
    (longPattern 0 (.inl (c,0)) (.inr (.inl (c,0)))).Perm [3, 3, 3, 3, 4, 4, 4, 4] ∧
    (longPattern 2 (.inl (c,0)) (.inr (.inl (c,0)))).Perm [4, 4, 4, 4, 4, 4, 4, 4] := by
  decide +kernel

theorem lepton_pattern :
    (longPattern 1 (leptonL 1) (leptonR 1)).Perm [0, 0, 0, 0, 0, 0, 0, 0] ∧
    (longPattern 0 (leptonL 1) (leptonR 1)).Perm [1, 1, 1, 1, 3, 3, 3, 3] ∧
    (longPattern 2 (leptonL 1) (leptonR 1)).Perm [4, 4, 4, 4, 4, 4, 4, 4] := by
  decide +kernel

/-- Shortest forward-clock round trip on the link `cL → cR` from left packet `p` after the
forward root `r` (the colour-channel form of `bestReturn`). -/
def bestReturnC (g : Fin 3) (cL cR : Channels) (p r : V) : ℕ :=
  (((linkRoots g cL cR).filter fun r' => p + r - r' ∈ packets g cL).map fun r' =>
    (clockReading r).val + (-clockReading r').val).foldr min 99

/-- The forward link branches from left packet `p`. -/
def branchesC (g : Fin 3) (cL cR : Channels) (p : V) : List V :=
  (linkRoots g cL cR).filter fun r => p + r ∈ packets g cR

/-- **The charm link has two kinds of packet.** For every colour, four left packets have one
closing branch (round trip 0) and three that return at the refresh (43); four have no closing
branch and return all four branches together at tick 42. (Same profile as the neutrino at
placed index 0.) -/
theorem charm_return_profile : ∀ c : Fin 3,
    ((packets 0 (.inl (c, 0))).map fun p =>
      (((branchesC 0 (.inl (c, 0)) (.inr (.inl (c, 0))) p).map
          (bestReturnC 0 (.inl (c, 0)) (.inr (.inl (c, 0))) p)).count 0,
        ((branchesC 0 (.inl (c, 0)) (.inr (.inl (c, 0))) p).map
          (bestReturnC 0 (.inl (c, 0)) (.inr (.inl (c, 0))) p)).count 42,
        ((branchesC 0 (.inl (c, 0)) (.inr (.inl (c, 0))) p).map
          (bestReturnC 0 (.inl (c, 0)) (.inr (.inl (c, 0))) p)).count 43)).Perm
      [(1, 0, 3), (1, 0, 3), (1, 0, 3), (1, 0, 3), (0, 4, 0), (0, 4, 0), (0, 4, 0), (0, 4, 0)] := by
  decide +kernel

/-! ## Interaction directions on the lattice

The vertex configuration space of Toll has `sigma = 5` interaction directions
(`PersistenceCounts.flipOrientation`). On the lattice a hop root moves its packet in spacetime;
read in the orthonormal chart (`ClockSymmetry.chart`, first four coordinates spacetime, the clock
`cu` on axis 0), a root either moves along one spacetime axis or along all four at once.
`direction`: along the time axis, the sign is kept (the clock only advances): `t+` is 0, `t-` is 1;
along a spatial axis, the line is the direction (either sign returns along it): x, y, z are 2, 3, 4.
A diagonal root reads no direction. So `sigma = (D - 1) + 2` counts three spatial lines and two
time orientations (`BoundaryCredits.configuration_split`). -/

/-- The interaction direction a hop root reads, if any. -/
def direction (r : V) : Option (Fin 5) :=
  let v := chart r
  if v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 0 ≠ 0 then some (if 0 < v 0 then 0 else 1)
  else if v 0 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 1 ≠ 0 then some 2
  else if v 0 = 0 ∧ v 1 = 0 ∧ v 3 = 0 ∧ v 2 ≠ 0 then some 3
  else if v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 ≠ 0 then some 4
  else none

/-- **The charm link reads all sigma directions.** Its eight roots lie on the spacetime axes:
`t+`, `t-`, and both signs of each spatial line. -/
theorem charm_link_directions : ∀ c : Fin 3,
    ((linkRoots 0 (.inl (c, 0)) (.inr (.inl (c, 0)))).map direction).Perm
      [some 0, some 1, some 2, some 2, some 3, some 3, some 4, some 4] := by
  decide +kernel

/-- **c's closing branch is the forward time step on the parent clock.** In every charm packet,
a branch that returns within the tick is the `t+` root, read in phase (clock reading 0): the
closing branch re-establishes one direction every tick. -/
theorem charm_closing_is_time : ∀ c : Fin 3, ∀ p ∈ packets 0 (.inl (c, 0)),
    ∀ r ∈ branchesC 0 (.inl (c, 0)) (.inr (.inl (c, 0))) p,
      bestReturnC 0 (.inl (c, 0)) (.inr (.inl (c, 0))) p r = 0 →
        direction r = some 0 ∧ clockReading r = 0 := by
  decide +kernel

/-- **mu: the time branch is the odd one out.** mu's link reads all sigma directions (like c's).
In every mu packet exactly one branch runs on a time orientation (`t+` or `t-`, the boundary
wires, `RowTemplate.boundary_wires_are_time`) and three on the spatial lines; the time branch is
long exactly when the spatial ones close. So a packet either closes on its three position wires and
carries its boundary wire for a refresh, or closes on its boundary wire and carries the three
position wires. Lattice fact for `BoundaryHolonomyOwnsPath` (a cited reading in ParticleConstants): which execution owns the
closing path depends on the packet. -/
theorem mu_time_branch_opposes_space : ∀ p ∈ packets 0 (leptonL 1),
    ((hopsFrom 0 1 p).filter (fun r => direction r = some 0 ∨ direction r = some 1)).length = 1 ∧
    ∀ r ∈ hopsFrom 0 1 p, ∀ r' ∈ hopsFrom 0 1 p,
      (direction r = some 0 ∨ direction r = some 1) →
      (direction r' = some 2 ∨ direction r' = some 3 ∨ direction r' = some 4) →
      (42 ≤ bestReturn 0 p r ↔ bestReturn 0 p r' < 42) := by
  decide +kernel

/-- **The third-generation links read no direction.** Every root of tau's link and of b's (every
colour) moves along all four spacetime axes at once, so no hop re-establishes an interaction
direction. -/
theorem third_links_read_no_direction :
    (linkRoots 2 (leptonL 1) (leptonR 1)).all (fun r => direction r = none) = true ∧
    ∀ c : Fin 3, (linkRoots 2 (.inl (c, 1)) (.inr (.inl (c, 1)))).all
      (fun r => direction r = none) = true := by
  decide +kernel

/-- A pure time step: the packet's spacetime part is the clock direction (either sign),
with no spatial part. A record on such a packet is at rest. -/
def isTimeStep (p : V) : Bool :=
  decide (sectorProjection p = E8Transitions.RestTicks.rest) ||
    decide (sectorProjection p = -E8Transitions.RestTicks.rest)

/-- **Rest exists only in the first generation.** Every left channel has two pure time
steps at placed index 1 and none at indices 0 and 2. -/
theorem time_steps_first_generation : ∀ (g : Fin 3) (c : Channels),
    E8Constants.CarrierChannels.wall c = true →
    (packets g c).countP isTimeStep = if g = 1 then 2 else 0 := by
  decide +kernel

/-- **The rest packets are the time steps.** At placed index 1 the long-branch counts on
the two time steps are 0 and 0 for the charged lepton and the down quark, and 0 and 4 for
the up quark: each has a time step that closes every branch, so Economy keeps it
(`PersistenceMechanics.BranchPricing.rest_strictly_cheapest`). -/
theorem rest_on_time_steps : ∀ c : Fin 3,
    (((packets 1 (leptonL 1)).filter isTimeStep).map (longBranchesC 1 (leptonL 1) (leptonR 1))).Perm [0, 0] ∧
    (((packets 1 (.inl (c,1))).filter isTimeStep).map
      (longBranchesC 1 (.inl (c,1)) (.inr (.inl (c,1))))).Perm [0, 0] ∧
    (((packets 1 (.inl (c,0))).filter isTimeStep).map
      (longBranchesC 1 (.inl (c,0)) (.inr (.inl (c,0))))).Perm [0, 4] := by
  decide +kernel

/-- Closing time orientations at rest: time steps whose long-branch count is zero. -/
def closingTimeSteps (g : Fin 3) (cL cR : Channels) : ℕ :=
  (((packets g cL).filter isTimeStep).map (longBranchesC g cL cR)).count 0

/-- **d (and the electron) close on both time orientations, `chi` of them; u on one.** -/
theorem closing_time_steps : ∀ c : Fin 3,
    closingTimeSteps 1 (leptonL 1) (leptonR 1) = E8Substrate.E8Values.chi ∧
      closingTimeSteps 1 (.inl (c,1)) (.inr (.inl (c,1))) = E8Substrate.E8Values.chi ∧
      closingTimeSteps 1 (.inl (c,0)) (.inr (.inl (c,0))) = 1 := by
  intro c
  obtain ⟨he, hd, hu⟩ := rest_on_time_steps c
  refine ⟨?_, ?_, ?_⟩
  · rw [closingTimeSteps, he.count_eq]
    all_goals simp [E8Substrate.E8Values.chi_eq]
  · rw [closingTimeSteps, hd.count_eq]
    all_goals simp [E8Substrate.E8Values.chi_eq]
  · rw [closingTimeSteps, hu.count_eq]
    all_goals simp

/-- The time orientation of a packet: `true` on `t+` (the clock direction). -/
def timeOrientation (p : V) : Bool :=
  decide (sectorProjection p = E8Transitions.RestTicks.rest)

/-- The time orientations on which a record at rest closes every branch within the refresh. -/
def closingOrientations (g : Fin 3) (cL cR : Channels) : Finset Bool :=
  (((packets g cL).filter fun p => isTimeStep p && decide (longBranchesC g cL cR p = 0)).map
    timeOrientation).toFinset

/-- **d (and the electron) close on both time orientations; u on exactly one.** The orientation
form of `closing_time_steps`: d's two closing time steps are `t+` and `t-`. -/
theorem closing_orientations : ∀ c : Fin 3,
    closingOrientations 1 (leptonL 1) (leptonR 1) = Finset.univ ∧
      closingOrientations 1 (.inl (c,1)) (.inr (.inl (c,1))) = Finset.univ ∧
      (closingOrientations 1 (.inl (c,0)) (.inr (.inl (c,0)))).card = 1 := by
  decide +kernel

/-! ## Neutrinos -/

/-- **The neutrino link has no charged readout.** The neutrino follows the up pattern
(`closing_pattern`), but its right partner is the map-invisible channel (unmoved, zero
hypercharge, `ParticleAction.Catalogue.map_observable_iff`), while the charged
lepton's is readable. The mass interface reads a record across its link, at the right
partner (`distinct_levels` reads the level there), so the up pattern gives the neutrino no
charged ladder. A neutral record needs its own mass interface. -/
theorem neutrino_link_unread : ∀ (b : Bool) (g : E8Substrate.Generation),
    ¬ ParticleAction.Catalogue.mapReadable (.inl (b, g, leptonR 0)) ∧
      ParticleAction.Catalogue.mapReadable (.inl (b, g, leptonR 1)) := by
  decide +kernel

/-- **E8 gives the neutrino no mass row.** A row's terms come from three readers: A's ladder and
C's interface both read the record at its right partner (`distinct_levels`, `neutrino_link_unread`),
which for the neutrino is the map-invisible channel; B is the colour record, and the neutrino is a
colour singlet. So no subsystem reads a neutrino mass. The neutrino keeps its mixing (ParticleTransfer
`PMNS`); its mass is not an E8 row. -/
theorem neutrino_unread_by_all : ∀ (b : Bool) (g : E8Substrate.Generation),
    ¬ ParticleAction.Catalogue.mapReadable (.inl (b, g, leptonR 0)) ∧
      ParticleAction.Catalogue.colourSinglet (.inl (b, g, leptonR 0)) := by
  decide +kernel

end ParticleAction.MassHop
