import PMElementaryParticles.EPLabelGen
import PMKAutomaton.ClockSymmetry
import PersistenceMechanics.BranchPricing
import PMKAutomaton.SilentFrame
import PMSubstrate.PersistencePremises
import PersistenceMechanics.ReversibleEncoding
import PersistenceMechanics.ReturnCoordination
import PMElementaryParticles.Catalogue
import PMSubstrate.TollFilters
import PMConstants.General.ReferenceCapacity

/-!
# The mass hop: the one generation-dependent step

KA proves that every spacetime update has glue key zero and the same counts at every
key (`PMKAutomaton.LineCount.root_zero_key`, `root_counts_at_key`). So A-side dynamics
cannot tell generations apart. The mass link from a left-handed lepton record to its
right-handed partner does change the key: the two sit in different classes.

`hopRoots g s` are the E8 roots whose internal projection is the difference of the two
carriers (right minus left) of generation `g`, sign `s`. They are exactly the roots that
carry a left packet to a right packet (`hop_moves_packets`).

| EP placed index | Hop key | Clock readings (s = 1, charged lepton) | In-phase hops per sign | Mean advance |
| --- | --- | --- | --- | --- |
| 0 | (0,1), clock | 0, 1 x6, 2 | 1 | 1 |
| 1 | (1,0), reference | 0 x4, 1 x4 | 4 | 1/2 |
| 2 | (1,1), neither | -2 x4, -1 x4 | 0 | 3/2 |

The hop key is EP's placed generation key (PMFlavor OVERVIEW). The in-phase hops over
both signs are 2, 8, 0: the silent-root counts of `GenerationClock.silent_tier_square`.
Those counts are mass-hop facts. Each left packet has four hops (`hops_per_packet`). Only
the reference generation has a rest packet, one whose four hops all stay in phase
(`rest_packet_iff`, `in_phase_per_packet`). Sign 0 (T3 = +1/2) and sign 1 (T3 = -1/2) have
antipodal links (`isospin_links_antipodal`), so both have the same phase statistics.
On a forward-only clock the reference generation's link always closes within a tick, the
clock generation's has long and closing branches, the third generation's has only long ones
(`long_round_trips`, `closing_pattern`). With per-tick firing and
`PersistenceMechanics.BranchPricing`, this prices the three as none, at most `Delta` and at
least `42 * Delta` counts per refresh (`refresh_pricing`). These are finite lattice facts; no rate, price or held
region is selected here.

All facts here use the certified placement of `PMKAutomaton.ClockAlignment`. They use only
pairings, roots and clock readings. Each of the ten aligned placements is the image of the
certified one under a word of clock-silent reflections: an isometry that keeps every clock
reading (`ClockSymmetry.moveBy_preserves_clockReading`, `moved_placements_aligned`). So every
fact here holds on every placement, with the carriers moved by the same word; only the names
of the glue keys may permute. `tools/mass_hop_placements.py` recomputes the data directly.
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

theorem hop_count : ∀ g s, (hopRoots g s).length = 8 := by decide +kernel

/-- **The hop key is the generation key.** -/
theorem hop_key : ∀ g s, ∀ r ∈ hopRoots g s, glueKey r = (PMSubstrate.Generation.key g).val := by decide +kernel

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
    PMSubstrate.Lattices.pairing (PMKAutomaton.ClockSymmetry.sectorProjection r)
        (PMKAutomaton.ClockSymmetry.sectorProjection r') = if r = r' then 4 else 0 := by
  decide +kernel

/-! ## Coordinate-phase readout and the missing embedding

The whole-stack address audit finds only abstract Toll placements
(`ProtocolToll.placement`, `PhysicalBridge.embedTollBoundary`), the arbitrary injection
in `TollFilters.residual_card`, and the existing coordinate-phase `ReferenceCapacity.Grid`.
None maps a packet's five configuration coordinates to that grid. In particular,
`BoundaryCredits.configuration_split` counts three position and two boundary-reference
coordinates; it supplies neither their lattice events nor their phases.

[Reading of PM-1, `paper/6_system2_impedance.tex`, Protocol and Toll: coordinate-phase
addresses and exclusion of the defect's embedding.] `hopAddress` reads a hop as its
packet-local frame index and its existing clock reading. `hop_frame` certifies the
orthogonal frame; its enumeration here is inherited from `hopsFrom`, not a preferred
physical orientation or a placement of configuration coordinates. The grid and phase
conversion are reused, not redefined. This readout has no time evolution or orientation-copy
transport. Those, the target-row inclusion, and the packet-derived sigma-address injection
remain missing. No embedded addresses are selected here.
-/

/-- A packet-local frame hop, indexed in the existing root-list order. -/
def frameHop (g : Fin 3) (s : Fin 2) (p : V) (hp : p ∈ packets g (leptonL s))
    (i : Fin PMSubstrate.E8Values.D) : V :=
  (hopsFrom g s p).get ⟨i.val, by
    rw [hops_per_packet g s p hp]
    exact i.isLt⟩

/-- [Reading of PM-1 Toll coordinate-phase addressing] Minimal frame/clock readout;
not an embedding of the record's sigma configuration coordinates. -/
def hopAddress (g : Fin 3) (s : Fin 2) (p : V) (hp : p ∈ packets g (leptonL s))
    (i : Fin PMSubstrate.E8Values.D) : PMConstants.General.ReferenceCapacity.Grid :=
  (i, toFin (clockReading (frameHop g s p hp i)))

/-- The readout uses precisely the frame index and the existing clock phase. -/
theorem hopAddress_readout (g : Fin 3) (s : Fin 2) (p : V)
    (hp : p ∈ packets g (leptonL s)) (i : Fin PMSubstrate.E8Values.D) :
    (hopAddress g s p hp i).1 = i ∧
      (hopAddress g s p hp i).2 = toFin (clockReading (frameHop g s p hp i)) :=
  ⟨rfl, rfl⟩

/-- The existing grid has Toll's full address count, not one Delta-address row. -/
theorem hop_address_space_card :
    Fintype.card PMConstants.General.ReferenceCapacity.Grid = PMSubstrate.E8Values.RM := by
  decide +kernel

/-- The four frame directions alone cannot injectively place five configuration labels.
This does not preclude an embedding into the full coordinate-phase grid. -/
theorem frame_directions_insufficient :
    ¬ ∃ e : Fin PMSubstrate.E8Values.sigma → Fin PMSubstrate.E8Values.D,
      Function.Injective e := by
  rintro ⟨e, he⟩
  have h := Fintype.card_le_of_injective e he
  norm_num at h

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
`PMConstants.SectorLinks.hops` = (h, -h, -h, h) on the actual roots. -/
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

/-- **Least admissible pricing per refresh** (`PersistenceMechanics.BranchPricing`).
With the link firing every tick (`PMAction.MassCurrency.energy_events` sums per-tick
phases) and one long branch per tick: when a closing branch exists (clock generation)
Economy drops each long branch, at most `Delta` counts per refresh; when none exists
(third generation) each is carried for its lifetime `L >= 42`, at least `42 * Delta`. -/
theorem refresh_pricing (L : ℕ) (hL : 42 ≤ L) :
    (∑ _t ∈ Finset.range PMSubstrate.E8Values.Delta,
      PersistenceMechanics.BranchPricing.leastCost true 1 L) = PMSubstrate.E8Values.Delta ∧
    42 * PMSubstrate.E8Values.Delta ≤ ∑ _t ∈ Finset.range PMSubstrate.E8Values.Delta,
      PersistenceMechanics.BranchPricing.leastCost false 1 L := by
  obtain ⟨h1, h2⟩ := PersistenceMechanics.BranchPricing.refresh_bounds PMSubstrate.E8Values.Delta L
  exact ⟨h1, by rw [h2]; exact Nat.mul_le_mul_right _ hL⟩

/-- **The ladder orders the generations.** Only placed index 1 has no long branch from any
packet (least price, a point); only placed index 2 has only long branches (an area); index 0
is between. So the lightest charged-lepton generation is the reference key (1,0), then the
clock key (0,1), then (1,1). This uses no comparison and no PMFlavor reading. -/
theorem ladder_order : ∀ g : Fin 3,
    ((packets g (leptonL 1)).all fun p => longBranches g p = 0) = decide (g = 1) ∧
    ((packets g (leptonL 1)).all fun p => longBranches g p = (hopsFrom g 1 p).length) =
      decide (g = 2) := by
  decide +kernel

theorem ladder_keys :
    (PMSubstrate.Generation.key 1).val = (1,0) ∧ (PMSubstrate.Generation.key 0).val = (0,1) ∧
    (PMSubstrate.Generation.key 2).val = (1,1) := ⟨rfl, rfl, rfl⟩

/-- **The third generation's carried lifetime is exactly one refresh.** Over every admitted
branch from every packet, the longest shortest-closure is 43 ticks = `Delta`. A held region
that covers every admitted history (`MinimumMargin.Persistent` quantifies the same way)
therefore carries each branch for `Delta` ticks, and one branch per tick gives `Delta * Delta`. -/
theorem third_lifetime_is_refresh : ∀ p ∈ packets 2 (leptonL 1),
    ((hopsFrom 2 1 p).map (bestReturn 2 p)).foldr max 0 = PMSubstrate.E8Values.Delta := by
  decide +kernel

/-- **Where the third generation's frame returns land.** In half the left packets all four
frame branches (`hop_frame`) return exactly at the refresh (`Delta = 43` ticks); in the other
half three return one tick early (42) and one at the refresh. -/
theorem third_return_profile :
    ((packets 2 (leptonL 1)).map fun p =>
      (hopsFrom 2 1 p).countP fun r => bestReturn 2 p r = 43).Perm [4, 4, 4, 4, 1, 1, 1, 1] := by
  decide +kernel

/-- **Tau's Protocol saving is D.** Coordinating each third-generation packet's carried frame
returns (`PersistenceMechanics.ReturnCoordination`, refresh tick `Delta = 43`): the packets whose
four returns all land on the refresh save all four and leave no event; the others save three
and leave one (the tick-42 return). Economy keeps the first kind (`fewest_events`), so the
Protocol saving is one per frame direction, `D` (`hop_frame`). [Reading of PM-1 Protocol:
returns at one tick are one attempt, and a return at the refresh is the refresh event.] -/
theorem third_return_coordination :
    ((packets 2 (leptonL 1)).map fun p =>
      (PersistenceMechanics.ReturnCoordination.saving ((hopsFrom 2 1 p).map (bestReturn 2 p)) 43,
        (PersistenceMechanics.ReturnCoordination.newEvents
          ((hopsFrom 2 1 p).map (bestReturn 2 p)) 43).card)).Perm
      [(4, 0), (4, 0), (4, 0), (4, 0), (3, 1), (3, 1), (3, 1), (3, 1)] := by
  decide +kernel

/-- **Closed loops for holonomy.** Every clock-generation (mu) packet has a closing branch: its
round trip ends within one tick. No third-generation (tau) branch closes in any packet
(`long_round_trips`); the packets Economy keeps return every branch exactly at the refresh
(`third_return_coordination`). [Reading of PM-1 Toll with `PersistenceMechanics.BranchPricing`:
a branch that does not return the configuration within its phase is not a valid transition,
so it has no closed loop.] Holonomy rule: the 2 pi covering phase is saved only along a closing
branch. mu saves it; tau has none, and its Protocol saving is the D coordinated returns. The
rule must use closing branches, not "returns before the refresh": a tau packet with tick-42
returns would otherwise gain the 2 pi saving and Economy would prefer it (-1 event saved less,
-2 pi more), against `fewest_events`. -/
theorem loop_within_refresh :
    (∀ p ∈ packets 0 (leptonL 1), ((hopsFrom 0 1 p).any fun r => decide (bestReturn 0 p r ≤ 1)) = true) ∧
    ((packets 2 (leptonL 1)).filter fun p =>
      (hopsFrom 2 1 p).all fun r => decide (bestReturn 2 p r = 43)).length = 4 := by
  decide +kernel

theorem third_area :
    (∑ _t ∈ Finset.range PMSubstrate.E8Values.Delta,
      PersistenceMechanics.BranchPricing.leastCost false 1 PMSubstrate.E8Values.Delta) =
      PMSubstrate.E8Values.Delta ^ 2 := by
  rw [(PersistenceMechanics.BranchPricing.refresh_bounds _ _).2, sq]

/-- [Reading of PM-1 Toll] A carried branch has not returned the configuration, so it is
held in each configuration a valid return may take: the reference and its orientation
reversal, exactly two (`PMSubstrate.PersistencePremises.toll_identity`). With the carried
area `Delta^2` (`third_area`) the leading term is `2 * Delta^2 = chi * Delta^2`. The 2 is
Toll's orientation count, owned by C (it equals chi only because the boundary is a sphere),
not an A-side tier-2 coordinate. -/
theorem third_leading_term :
    ({(0, 0, 0, 0), PMSubstrate.PersistencePremises.flipOrientation (0, 0, 0, 0)} :
      Finset (Fin 32 × Fin 32 × Fin 32 × Fin 5)).card * PMSubstrate.E8Values.Delta ^ 2 =
      PMSubstrate.E8Values.chi * PMSubstrate.E8Values.Delta ^ 2 := by
  rw [PMSubstrate.PersistencePremises.toll_identity.1, PMSubstrate.E8Values.chi_eq]

/-- **Conditional row arithmetic, not a packet-containment theorem.**
`e` already places all sigma labels injectively inside a supplied Delta-address row.
Toll's `residual_card` then subtracts sigma once. The packet-derived embedding into the
full coordinate-phase grid, the targeted row at each carried tick/orientation, and its
containment are not defined in the tree. `hopAddress` supplies only the hop-frame/clock
readout; it does not discharge this missing identification. Thus the theorem does not
establish that every carried orientation copy excludes sigma addresses. -/
theorem tau_tick_residual (e : Fin PMSubstrate.E8Values.sigma → Fin PMSubstrate.E8Values.Delta)
    (he : Function.Injective e) :
    (Finset.univ \ Finset.univ.image e).card = PMSubstrate.E8Values.Delta - PMSubstrate.E8Values.sigma :=
  PMSubstrate.TollFilters.residual_card e he

/-- **Carried count for any number of orientation copies.** `k` copies of a row of `r`
addresses, each excluding the `e` embedded addresses, plus the one held line `e`, over `n`
ticks. The line term is `-(k - 1) e n`: it vanishes for one copy. The colour record owns no
boundary (`CoefficientPremises`, "colour record has no owned boundary"; its leading term has
no `chi`), so it has one copy and sheds nothing, as in PM-5's v1 `b` and `s` rows. Charged
leptons have `chi` copies. -/
theorem carried_count (k r e n : ℤ) : n * (k * (r - e) + e) = k * n * r - (k - 1) * e * n := by
  ring

/-- **The tau leading-count identity, conditional as a physical count.**
The row-containment identification described at `tau_tick_residual` remains open.
Per tick: `chi` orientation copies of the residual row plus A's
held line (`sigma`, exactly as for mu). Over the `Delta`-tick lifetime (`third_lifetime_is_refresh`)
this is `chi Delta^2 - (chi - 1) sigma Delta`. The boundary is a sphere (`chi = 2`), so the net
line term is `-sigma Delta`: the "shed" line of PM-5's v1 tau row, now as Toll's exclusion
applied per orientation minus the one line A holds. -/
theorem tau_leading_count :
    (PMSubstrate.E8Values.Delta : ℤ) *
        (PMSubstrate.E8Values.chi * ((PMSubstrate.E8Values.Delta : ℤ) - PMSubstrate.E8Values.sigma) +
          PMSubstrate.E8Values.sigma) =
      PMSubstrate.E8Values.chi * PMSubstrate.E8Values.Delta ^ 2 -
        PMSubstrate.E8Values.sigma * PMSubstrate.E8Values.Delta := by
  norm_num [PMSubstrate.E8Values.Delta_eq, PMSubstrate.E8Values.sigma_eq, PMSubstrate.E8Values.chi_eq]

/-! ## Quarks and the tier rule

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

/-- A pure time step: the packet's spacetime part is the clock direction (either sign),
with no spatial part. A record on such a packet is at rest. -/
def isTimeStep (p : V) : Bool :=
  decide (sectorProjection p = PMKAutomaton.SilentFrame.clockSpace) ||
    decide (sectorProjection p = -PMKAutomaton.SilentFrame.clockSpace)

/-- **Rest exists only in the first generation.** Every left channel has two pure time
steps at placed index 1 and none at indices 0 and 2. -/
theorem time_steps_first_generation : ∀ (g : Fin 3) (c : Channels),
    PMConstants.CarrierChannels.wall c = true →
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

/-- [Tier rule] A record with a rest packet (no long branch) keeps it: a point (0).
Otherwise it must cover every packet: if every packet has a closing branch, long
branches are dropped: a line (1); if some packet has none, they are carried: an area (2). -/
def tierOf (pat : List ℕ) : ℕ :=
  if pat.contains 0 then 0 else if pat.all (· < 4) then 1 else 2

/-- The least strictly increasing levels above the floors `t` (mass order). A level above the
area is the budget (`SupportDimension.no_support_dimension_three`). Why the levels must be
distinct: `distinct_levels`; why this is the least such assignment: `ladder_least`. -/
def ladder (t : Fin 3 → ℕ) : List ℕ :=
  let a := t 0
  let b := max (t 1) (a+1)
  [a, b, max (t 2) (b+1)]

/-- **Distinct records need distinct levels.** [Reading of Nested Rule 2, Reversible
Encoding, at the mass interface] One family's generations share every charge (coarse
description `q`), and the mass interface reads a record by its held level (metadata). The
generations are distinguishable (different hop keys, `hop_key`), so the combined encoding must
be injective. With the pricing order (a generation whose packets close no branch costs at
least as much at every packet, `ladder_order`, `BranchPricing.least_cost`), the levels rise
strictly. -/
theorem distinct_levels {Q : Type*} (q : Q) (l : Fin 3 → ℕ)
    (h : Function.Injective (PersistenceMechanics.ReversibleEncoding.encode (fun _ : Fin 3 => q) l))
    (hm : l 0 ≤ l 1 ∧ l 1 ≤ l 2) : l 0 < l 1 ∧ l 1 < l 2 := by
  have hi : Function.Injective l := fun x y hxy => h (Prod.ext rfl hxy)
  exact ⟨lt_of_le_of_ne hm.1 fun e => absurd (hi e) (by decide),
    lt_of_le_of_ne hm.2 fun e => absurd (hi e) (by decide)⟩

/-- `ladder t` is admissible: above every floor and strictly increasing. -/
theorem ladder_admissible (t : Fin 3 → ℕ) :
    ∃ a b c, ladder t = [a, b, c] ∧ t 0 ≤ a ∧ t 1 ≤ b ∧ t 2 ≤ c ∧ a < b ∧ b < c :=
  ⟨t 0, max (t 1) (t 0 + 1), max (t 2) (max (t 1) (t 0 + 1) + 1), rfl,
    le_rfl, by omega, by omega, by omega, by omega⟩

/-- **Economy picks the ladder.** Every admissible assignment lies above `ladder t` at each
generation, so the ladder is the least-cost one. -/
theorem ladder_least (t l : Fin 3 → ℕ) (ht : ∀ i, t i ≤ l i) (h01 : l 0 < l 1) (h12 : l 1 < l 2) :
    List.Forall₂ (· ≤ ·) (ladder t) [l 0, l 1, l 2] := by
  have h0 := ht 0
  have h1 := ht 1
  have h2 := ht 2
  simp only [ladder, List.forall₂_cons, List.Forall₂.nil, and_true]
  refine ⟨h0, ?_, ?_⟩ <;> omega

/-- **The declared tier sets follow.** In mass order (placed indices 1, 0, 2) the rule
gives charged leptons and down quarks 0, 1, 2 and up quarks 0, 2, 3. -/
theorem declared_tier_sets :
    ladder ![tierOf [0, 0, 0, 0, 0, 0, 0, 0], tierOf [1, 1, 1, 1, 3, 3, 3, 3],
      tierOf [4, 4, 4, 4, 4, 4, 4, 4]] = [0, 1, 2] ∧
    ladder ![tierOf [0, 2, 2, 2, 2, 2, 2, 4], tierOf [3, 3, 3, 3, 4, 4, 4, 4],
      tierOf [4, 4, 4, 4, 4, 4, 4, 4]] = [0, 2, 3] := by
  decide

/-! ## Neutrinos -/

/-- **The neutrino link has no charged readout.** The neutrino follows the up pattern
(`closing_pattern`), but its right partner is the map-invisible channel (unmoved, zero
hypercharge, `PMElementaryParticles.Catalogue.map_observable_iff`), while the charged
lepton's is readable. The mass interface reads a record across its link, at the right
partner (`distinct_levels` reads the level there), so the up pattern gives the neutrino no
charged ladder. A neutral record needs its own mass interface. -/
theorem neutrino_link_unread : ∀ (b : Bool) (g : PMSubstrate.Generation),
    ¬ PMElementaryParticles.Catalogue.mapReadable (.inl (b, g, leptonR 0)) ∧
      PMElementaryParticles.Catalogue.mapReadable (.inl (b, g, leptonR 1)) := by
  decide +kernel

end PMFermionConstants.MassHop
