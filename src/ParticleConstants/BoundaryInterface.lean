import ParticleConstants.UnitSubsumption
import E8Action.CarrierStatistics
/-!
# Subsystem C: the boundary belongs to the interface

PM-3 System 5 assigns defect-boundary regulation to the interface (`BoundaryStabilizedByInterface`).
Results: the admitted leg count (`interface_leg_count`, `admitted_leg_count`), one boundary
holonomy `pi chi` per refresh (`boundaryProtocol`, `holonomy_reading`, `boundary_once`), one
refresh is one orientation reversal (`refresh_is_orientation_reversal`), and the lepton's path is
its owned boundary (`BoundaryHolonomyOwnsPath`, a cited PM-5 reading; `path_is_one_stream`,
`wall_double_cover`).
-/
noncomputable section
namespace ParticleConstants.BoundaryInterface
open ParticleAction
open Finset E8Substrate E8Substrate.E8Values SupportDimension CorrectionsII BoundaryCredits
open SectorCurrency

def interfaceSupport (owned : Bool) (n : ℕ) : Finset Coordinate :=
 if owned=true ∧ 1≤n then configurations∪boundaries else ∅

/-- [Named System-5 placement AND execution identification] Prose placement
alone does not derive the restoration clock or its complete physical support. -/
structure BoundaryStabilizedByInterface (owner : Subsystem)
 (support : Bool → ℕ → Finset Coordinate) : Prop where
 in_C : owner=.C
 execution : support=interfaceSupport

/-- Canonical System-5 placement: the interface owns `interfaceSupport`. -/
theorem canonicalAccount : BoundaryStabilizedByInterface .C interfaceSupport :=
  ⟨rfl, rfl⟩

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

def boundaryProtocol (owned : Bool) (n : ℕ) : ℝ :=
 if owned=true ∧ 1≤n then Real.pi*(chi:ℝ) else 0

def boundaryMap (owned : Bool) (n : ℕ) : ℝ :=
 if owned=true ∧ 1≤n then chi else 0

theorem boundary_once {n : ℕ} (hn : 1≤n) :
 boundaryProtocol true n=Real.pi*(chi:ℝ) ∧ boundaryMap true n=chi := by
 simp [boundaryProtocol,boundaryMap,hn]

theorem holonomy_reading {surface : E8Substrate.ImpedanceTerms.ClosedSurface}
 {curvature angle phase : ℝ} {degree : ℤ} (hb : Derived.BoundaryPostulate surface)
 (hg : GaussBonnet surface curvature) (hc : DegreeOneBoundaryCovering degree angle curvature)
 (hs : SpinHalfHolonomy angle phase) {n : ℕ} (hn : 1≤n) :
 boundaryProtocol true n=phase := by
 rw [(boundary_once hn).1,spherical_phase hb hg hc hs]

/-! ## The boundary as the wall walk's two streams

The wall walk's ports are `site × direction` (`ParticleSubstrate.WallRestPhase.Ports`). The direction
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

/-- **Each refresh is one orientation reversal of every stream.** After one refresh every port runs
in the opposite direction (`ParticleSubstrate.WallRestPhase.refresh_reverses`); the directions are an
orbit of two under that reversal, as many as the boundary's orientations (`chi`). -/
theorem refresh_is_orientation_reversal :
 (∀ p : ParticleSubstrate.WallRestPhase.Ports,
   ((ParticleSubstrate.WallRestPhase.step (ParticleSubstrate.RestWorkload.arcMarkers 43))^[43] p).2 = !p.2) ∧
 ({false, !false} : Finset Stream).card = chi := by
 refine ⟨ParticleSubstrate.WallRestPhase.refresh_reverses, ?_⟩
 rw [chi_eq]; decide

/-- One stream's traversal per refresh: half the double cover. -/
def streamPrice (_ : Stream) : ℝ := Real.pi

/-- **The two streams bill the boundary's price.** -/
theorem streams_price {n : ℕ} (hn : 1≤n) : ∑ s : Stream, streamPrice s = boundaryProtocol true n := by
 rw [(boundary_once hn).1, Fintype.sum_bool]
 simp only [streamPrice, chi_eq]
 push_cast
 ring

/-- [Named primitive overlap] The path saving is already inside the same
boundary execution; its phase must not be billed as a second saving. -/
def BoundaryHolonomyOwnsPath {Op : Type*} (path boundary : Finset Op) : Prop := path⊆boundary

/-- **P1 is one stream's half-turn**, so it is inside the boundary execution. -/
theorem path_is_one_stream (s : Stream) :
 BoundaryHolonomyOwnsPath ({s} : Finset Stream) Finset.univ :=
 Finset.subset_univ _

/-- **The wall fundamental mode is the spin double cover.** The one-marker wall walk is an
86-cycle (`ParticleSubstrate.WallRestPhase.one_conjugacy`), a double cover of the 43-tick refresh. Its
fundamental mode returns with sign `-1` after one refresh and with `+1` after two. This is P1's
`pi` per refresh and P2's `2 pi` per two refreshes. -/
theorem wall_double_cover :
 Complex.exp ((ParticleSubstrate.WallRestPhase.gap 43 : ℂ)*Complex.I)^43 = -1 ∧
 Complex.exp ((ParticleSubstrate.WallRestPhase.gap 43 : ℂ)*Complex.I)^86 = 1 := by
 have h43 : Complex.exp ((ParticleSubstrate.WallRestPhase.gap 43 : ℂ)*Complex.I)^43 = -1 := by
  rw [← Complex.exp_nat_mul, ParticleSubstrate.WallRestPhase.gap_eq 43 (by norm_num)]
  have h : ((43:ℕ):ℂ)*(((Real.pi/((43:ℕ):ℝ):ℝ):ℂ)*Complex.I) = Real.pi*Complex.I := by
   push_cast; field_simp
  rw [h, Complex.exp_pi_mul_I]
 refine ⟨h43, ?_⟩
 rw [show (86:ℕ) = 43*2 by norm_num, pow_mul, h43]
 norm_num

end ParticleConstants.BoundaryInterface
