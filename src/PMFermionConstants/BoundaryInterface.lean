import PMFermionConstants.UnitSubsumption
import PMAction.CarrierStatistics

/-!
# v2: defect-boundary regulation belongs to the interface

Provenance: this reassignment was noticed with the v1 comparison in view.
Its mechanism justification is PM-3 System 5's boundary-stabilization assignment,
not agreement with data. The named interface execution below is stronger than
that prose: it admits the full restoration support and one priced boundary
holonomy per refresh. CompleteLegActivation, GaussBonnet, degree-one covering,
SpinHalfHolonomy, pricing and primitive ownership remain application inputs.

SupportRule itself is generic. Its old P3 exclusion ALSO needs the named
CoveringSupportIdentification linking the cover to the held-cone increment.
A defect-configuration cover is not thereby a cover of a spacetime path.
No theorem identifies those two spaces. Neither scalar phase equality nor
System 5 alone proves that P1's primitives overlap the boundary holonomy.
BoundaryHolonomyOwnsPath explicitly admits that overlap in the v2 account.
Colour has no owned-boundary contribution; its three position-wire Toll and
possible non-boundary Protocol from v1 are retained separately.
-/
noncomputable section
namespace PMFermionConstants.BoundaryInterface
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values SupportDimension CorrectionsII BoundaryCredits
open SectorCurrency

inductive Space | heldSpacetime | defectConfiguration deriving DecidableEq

theorem two_spaces_distinct : Space.heldSpacetime≠Space.defectConfiguration := by decide +kernel

/-- Existing held-cone exclusion, with its actual cross-space link visible. -/
theorem old_exclusion_needs_cone_link {cover : ℕ → Prop} {increment : Increment}
 {held : ℕ → ℕ} {surface : ℕ → Option PMSubstrate.ImpedanceTerms.ClosedSurface}
 (link : CoveringSupportIdentification cover increment) (dim : ConeDimensionIdentification held)
 (rule : SupportRule geometricDimension held surface increment) : ¬cover 1 :=
 P3_not_tier_one link dim rule

def interfaceSupport (owned : Bool) (n : ℕ) : Finset Coordinate :=
 if owned=true ∧ 1≤n then configurations∪boundaries else ∅

/-- [Named System-5 placement AND execution identification] Prose placement
alone does not derive the restoration clock or its complete physical support. -/
structure BoundaryStabilizedByInterface (owner : Subsystem)
 (support : Bool → ℕ → Finset Coordinate) : Prop where
 in_C : owner=.C
 execution : support=interfaceSupport

theorem interface_leg_count {n : ℕ} (hn : 1≤n) :
 (interfaceSupport true 0).card=0 ∧ (interfaceSupport true n).card=sigma+chi ∧ sigma+chi=7 := by
 have hc : (configurations∪boundaries).card=sigma+chi := by decide +kernel
 simp [interfaceSupport,hn,hc,sigma_eq,chi_eq]

theorem admitted_leg_count {owner : Subsystem} {support : Bool → ℕ → Finset Coordinate}
 (h : BoundaryStabilizedByInterface owner support) {active : ℕ → Finset Coordinate}
 (ha : CompleteLegActivation (support true) active) {n : ℕ} (hn : 1≤n) :
 owner=.C ∧ (active n).card=7 := by
 refine ⟨h.in_C,?_⟩
 rw [ha n,h.execution]
 exact (interface_leg_count hn).2.1.trans (interface_leg_count hn).2.2

theorem old_tier_one_was_cone_support :
 restoredLegs 1=configurations ∧ (regulatedBoundary 1).card=0 ∧
 (interfaceSupport true 1).card≠(restoredLegs 1).card := by decide +kernel

def boundaryProtocol (owned : Bool) (n : ℕ) : ℝ :=
 if owned=true ∧ 1≤n then Real.pi*(chi:ℝ) else 0

def boundaryMap (owned : Bool) (n : ℕ) : ℝ :=
 if owned=true ∧ 1≤n then chi else 0

theorem boundary_once {n : ℕ} (hn : 1≤n) :
 boundaryProtocol true n=Real.pi*(chi:ℝ) ∧ boundaryMap true n=chi := by
 simp [boundaryProtocol,boundaryMap,hn]

theorem holonomy_reading {surface : PMSubstrate.ImpedanceTerms.ClosedSurface}
 {curvature angle phase : ℝ} {degree : ℤ} (hb : Derived.BoundaryPostulate surface)
 (hg : GaussBonnet surface curvature) (hc : DegreeOneBoundaryCovering degree angle curvature)
 (hs : SpinHalfHolonomy angle phase) {n : ℕ} (hn : 1≤n) :
 boundaryProtocol true n=phase := by
 rw [(boundary_once hn).1,spherical_phase hb hg hc hs]

theorem map_reading {attach : Reference → Coordinate} {required : ℕ → Finset Reference}
 {parent : Finset Reference} (h : BoundaryReferenceShared true attach required parent)
 {n : ℕ} (hn : 1≤n) : boundaryMap true n=credit (required n) parent := by
 rw [(boundary_once hn).2,(shared_credit h).2 n hn,chi_eq]
 norm_num

/-! ## The boundary as the wall walk's two streams

The wall walk's ports are `site × direction` (`PMKAutomaton.WallRestPhase.Ports`). The direction
is the orientation of the ring: forward or backward, two of them. In one refresh each direction
stream runs one traversal, half of the double cover (`wall_double_cover`), priced `pi`. So the
streams bill `pi` each and `pi chi` together, the boundary's price per refresh (`streams_price`),
and P1, one stream's half-turn, is a subset of them (`path_is_one_stream`). This counts stream
executions per refresh (price times frequency), not the phase of one mode: one mode gains `pi` per
refresh, and it occupies both streams.

Each refresh reverses every port's direction (`refresh_is_orientation_reversal`), so a refresh
is one orientation reversal per stream, and the streams are the ring's two orientations. The
reading that remains named: a lepton's owned boundary is the ring it runs on (it has no colour
bulk; PM-5 draft: "routing 100% of its flux through the chi = 2 boundary"). -/

/-- The direction streams of the wall walk. -/
abbrev Stream := Bool

theorem streams_count_chi : Fintype.card Stream = chi := by
 rw [Fintype.card_bool, chi_eq]

/-- **Each refresh is one orientation reversal of every stream.** After one refresh every port runs
in the opposite direction (`PMKAutomaton.WallRestPhase.refresh_reverses`); the directions are an
orbit of two under that reversal, as many as the boundary's orientations (`chi`). -/
theorem refresh_is_orientation_reversal :
 (∀ p : PMKAutomaton.WallRestPhase.Ports,
   ((PMKAutomaton.WallRestPhase.step (PMKAutomaton.RestWorkload.arcMarkers 43))^[43] p).2 = !p.2) ∧
 ({false, !false} : Finset Stream).card = chi := by
 refine ⟨PMKAutomaton.WallRestPhase.refresh_reverses, ?_⟩
 rw [chi_eq]; decide

/-- One stream's traversal per refresh: half the double cover. -/
def streamPrice (_ : Stream) : ℝ := Real.pi

theorem stream_price_eq (s : Stream) :
 streamPrice s = 43*PMKAutomaton.WallRestPhase.gap 43 := by
 rw [streamPrice, PMKAutomaton.WallRestPhase.gap_eq 43 (by norm_num)]
 push_cast
 field_simp

/-- **The two streams bill the boundary's price.** -/
theorem streams_price {n : ℕ} (hn : 1≤n) : ∑ s : Stream, streamPrice s = boundaryProtocol true n := by
 rw [(boundary_once hn).1, Fintype.sum_bool]
 simp only [streamPrice, chi_eq]
 push_cast
 ring

/-- **P1 is one stream's half-turn**, so it is inside the boundary execution. -/
theorem path_is_one_stream (s : Stream) :
 BoundaryHolonomyOwnsPath ({s} : Finset Stream) Finset.univ :=
 Finset.subset_univ _

/-- [Named primitive overlap] The path saving is already inside the same
boundary execution; its phase must not be billed as a second saving. -/
def BoundaryHolonomyOwnsPath {Op : Type*} (path boundary : Finset Op) : Prop := path⊆boundary

theorem path_subsumed {Op : Type*} [DecidableEq Op] {path boundary : Finset Op}
 (h : BoundaryHolonomyOwnsPath path boundary) : path∪boundary=boundary := union_eq_right.2 h

/-- Equal phase prices do not identify execution overlap. -/
theorem phase_counts_do_not_select_overlap :
 ({0,1}:Finset (Fin 3)).card=({1,2}:Finset (Fin 3)).card ∧
 ({0}:Finset (Fin 3))⊆{0,1} ∧ Disjoint ({0}:Finset (Fin 3)) {1,2} := by decide +kernel

/-- A full spin turn gives one overall sign on the two-wall vector. -/
theorem two_walls_one_sign {n : Type*} [Fintype n] [DecidableEq n]
 (S : Matrix (Sum n n) (Sum n n) ℂ) (v : Sum n n → ℂ) :
 (PMAction.CarrierStatistics.spinRotation S (2*Real.pi)).mulVec v= -v := by
 rw [PMAction.CarrierStatistics.two_pi_rotation,Matrix.neg_mulVec,Matrix.one_mulVec]

/-- **The wall fundamental mode is the spin double cover.** The one-marker wall walk is an
86-cycle (`PMKAutomaton.WallRestPhase.one_conjugacy`), a double cover of the 43-tick refresh. Its
fundamental mode returns with sign `-1` after one refresh and with `+1` after two. This is P1's
`pi` per refresh and P2's `2 pi` per two refreshes. -/
theorem wall_double_cover :
 Complex.exp ((PMKAutomaton.WallRestPhase.gap 43 : ℂ)*Complex.I)^43 = -1 ∧
 Complex.exp ((PMKAutomaton.WallRestPhase.gap 43 : ℂ)*Complex.I)^86 = 1 := by
 have h43 : Complex.exp ((PMKAutomaton.WallRestPhase.gap 43 : ℂ)*Complex.I)^43 = -1 := by
  rw [← Complex.exp_nat_mul, PMKAutomaton.WallRestPhase.gap_eq 43 (by norm_num)]
  have h : ((43:ℕ):ℂ)*(((Real.pi/((43:ℕ):ℝ):ℝ):ℂ)*Complex.I) = Real.pi*Complex.I := by
   push_cast; field_simp
  rw [h, Complex.exp_pi_mul_I]
 refine ⟨h43, ?_⟩
 rw [show (86:ℕ) = 43*2 by norm_num, pow_mul, h43]
 norm_num

/-- **P1 is a spin rotation of the record.** One refresh of the wall fundamental mode is the
record's spin rotation by `2 pi` (sign `-1`); two refreshes are the rotation by `4 pi`. -/
theorem wall_mode_is_spin_rotation {n : Type*} [Fintype n] [DecidableEq n] (S : Matrix n n ℂ) :
 PMAction.CarrierStatistics.spinRotation S (2*Real.pi) =
   Complex.exp ((PMKAutomaton.WallRestPhase.gap 43 : ℂ)*Complex.I)^43 • (1 : Matrix n n ℂ) ∧
 PMAction.CarrierStatistics.spinRotation S (4*Real.pi) =
   Complex.exp ((PMKAutomaton.WallRestPhase.gap 43 : ℂ)*Complex.I)^86 • (1 : Matrix n n ℂ) := by
 rw [wall_double_cover.1, wall_double_cover.2, PMAction.CarrierStatistics.two_pi_rotation,
  PMAction.CarrierStatistics.four_pi_rotation]
 simp

theorem no_boundary_or_point (n : ℕ) :
 interfaceSupport false n=∅ ∧ boundaryProtocol false n=0 ∧ boundaryMap false n=0 ∧
 interfaceSupport true 0=∅ ∧ boundaryProtocol true 0=0 ∧ boundaryMap true 0=0 := by
 simp [interfaceSupport,boundaryProtocol,boundaryMap]

end PMFermionConstants.BoundaryInterface
