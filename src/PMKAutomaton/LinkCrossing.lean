import PMKAutomaton.SpinRootFamily
import PMKAutomaton.Machine.CarrierVacuumSector
import PMAction.WallChiralCurrent
import PMConstants.SectorLinks
import PMConstants.LinkMass

/-!
# Common wall coordinates do not identify a scalar vertex

This module stops at the first link-identification test. KA's coefficient
space is exactly ConcreteFermion.Sites = Fin 4 + Fin 4, the space used by
the concrete DomainWallSpectrum Hamiltonian. There is no second incompatible
outer-wall index type here. But outer wall, spinor chirality and packet
left/right are different structures. The current projector selects the
second outer wall only on the actual zero kernel. It is not that wall's
projector on the whole eight-component space.

The explicit KA member wallLink has upper-right block I: it copies every
spin coordinate from the second outer wall to the first. It commutes with
gamma chirality and has no matrix element between opposite chiral sectors.
The existing domain-wall directed block is -beta*(1+gamma)/2. Even a scalar
multiple of wallLink cannot equal that block embedded on the same walls.
The exact map is blockwise composition with this beta/chirality filter
(and with -beta*(1-gamma)/2 for the reverse block). The full rest Hamiltonian
has a nonzero kernel, whereas wallInvolution squares to one. In particular,
wallLink takes an exhibited domain-wall zero mode outside that kernel.
These are different graded hop operators on the same ambient wall space.

The existing carrier map is CarrierVacuumSector.embedding. It embeds each
four-spinor wall into the odd modes of a copy of the same native carrier
class. It preserves the outer wall tag and intertwines the full-spin copy
operator displayed below. It is not an identification of outer walls with
the aligned geometric spacetime/internal D4 factors, or with packet chiral
tags. Keeping these maps distinct agrees with RestReversal's distinction
between beta modules and outer walls, and SectorDisturbance's distinction
between native carrier classes and aligned generation keys.

SectorLinks supplies endpoint charge differences and a Yukawa covariance
predicate. LinkMass supplies transport of a scalar weak doublet and its
quadratic response. Neither defines a scalar-dependent fermion vertex on
Sites or an intertwiner equating that vertex to wallLink. The papers' use
of the same word "link" cannot supply such an operator equality. This is
not a theorem excluding every future scalar-vertex construction; it refutes
the literal existing-hop identification and records the maps that do exist.

Consequently no phase = link-element * VEV formula, per-key scalar coupling,
Margin comparison or disturbance rate is derived here. The three rates in
SpinRootFamily and the on-site coin stay free; its wall_rest_eigenphase is
not a definition of a scalar Yukawa coefficient. WeakConfinement's clock-row
reach and VevNoise's conditional repair shares add no missing fermion vertex
or occupied interaction schedule. A physical scalar vertex with its payload
charges, mode/sector map and calibration must precede those later tests.
-/
noncomputable section
namespace PMKAutomaton.LinkCrossing
open Matrix PMAction ConcreteFermion

/-- The actual common ambient wall space; the Hamiltonian uses this same doubling. -/
theorem shared_wall_space :
    Fintype.card Sites = 8 ∧
    ∀ (k : Fin 3 → ℝ) (delta : ℝ), hamiltonian k delta =
      DomainWallSpectrum.H (DomainWallSpectrum.momentum alpha k) beta gamma delta := by
  exact ⟨by decide +kernel, fun _ _ => rfl⟩

/-- KA's coefficient is an unfiltered copy between the two outer summands. -/
theorem wall_link_action (u v : Fin 4 → ℂ) :
    SpinRootFamily.wallLink *ᵥ Sum.elim u v = Sum.elim v (fun _ => 0) := by
  simp [SpinRootFamily.wallLink, fromBlocks_mulVec]
  rfl

/-- The existing carrier embedding keeps the same native class on both walls. -/
theorem carrier_wall_map (c : Fin 3) (u v : Fin 4 → ℂ) :
    CarrierVacuumSector.embedding c *ᵥ Sum.elim u v =
      Sum.elim (CarrierParity.embedding c *ᵥ u) (CarrierParity.embedding c *ᵥ v) := by
  simp [CarrierVacuumSector.embedding, fromBlocks_mulVec]

/-- Exact operator map through that existing isometry, with no new class placement. -/
theorem carrier_wall_link_map (c : Fin 3) :
    fromBlocks (0 : Matrix (CarrierEvents.Carrier c) _ ℂ) 1 0 0 *
        CarrierVacuumSector.embedding c =
      CarrierVacuumSector.embedding c * SpinRootFamily.wallLink := by
  simp [CarrierVacuumSector.embedding, SpinRootFamily.wallLink, fromBlocks_multiply]

/-- Outer-wall transfer preserves the gamma grading; it is not a chirality flip. -/
theorem wall_link_preserves_chirality :
    SpinRootFamily.wallLink * WallChiralCurrent.chirality =
      WallChiralCurrent.chirality * SpinRootFamily.wallLink := by
  simp [SpinRootFamily.wallLink, WallChiralCurrent.chirality, fromBlocks_multiply]

theorem wall_link_preserves_current :
    SpinRootFamily.wallLink * WallChiralCurrent.projector =
      WallChiralCurrent.projector * SpinRootFamily.wallLink := by
  simp only [WallChiralCurrent.projector, Matrix.mul_smul, Matrix.smul_mul,
    mul_sub, sub_mul, mul_one, one_mul, wall_link_preserves_chirality]

/-- The full-spin copy has no component between opposite chiral sectors. -/
theorem opposite_chiral_component_zero :
    (1-WallChiralCurrent.projector) * SpinRootFamily.wallLink * WallChiralCurrent.projector = 0 := by
  calc
    _ = (1-WallChiralCurrent.projector) * (WallChiralCurrent.projector * SpinRootFamily.wallLink) := by
      rw [Matrix.mul_assoc, wall_link_preserves_current]
    _ = ((1-WallChiralCurrent.projector)*WallChiralCurrent.projector) * SpinRootFamily.wallLink :=
      (Matrix.mul_assoc _ _ _).symm
    _ = 0 := by
      rw [sub_mul, one_mul, WallChiralCurrent.projector_idempotent, sub_self, zero_mul]

/-- A numerical toll or dressing cannot turn the identity spin block into
-beta*Pplus: its off-diagonal (2,0) entry is already different. -/
theorem no_scalar_repairs_directed_hop (z : ℂ) :
    z • SpinRootFamily.wallLink ≠
      fromBlocks (0 : Spin) (DomainWallSpectrum.hop beta gamma) 0 0 := by
  intro h
  have he := congrArg (fun A : Matrix Sites Sites ℂ => A (.inl 2) (.inr 0)) h
  norm_num [SpinRootFamily.wallLink, DomainWallSpectrum.hop, DomainWallSpectrum.plus,
    beta, gamma, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four] at he

/-- The actual domain-wall rest hop is obtained only after the existing
spin/chirality blocks are composed with the two directed wall copies. -/
theorem domainwall_hop_map :
    hamiltonian 0 0 =
      SpinRootFamily.wallLink *
        fromBlocks (DomainWallSpectrum.hop beta gamma) 0 0 (DomainWallSpectrum.hop beta gamma) +
      SpinRootFamily.wallLinkᴴ *
        fromBlocks (DomainWallSpectrum.back beta gamma) 0 0 (DomainWallSpectrum.back beta gamma) := by
  simp [hamiltonian, DomainWallSpectrum.H, DomainWallSpectrum.momentum,
    SpinRootFamily.wallLink, fromBlocks_conjTranspose, fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [fromBlocks]

/-- Reuse the precise existing map: chirality is a wall selector ON THE KERNEL. -/
theorem kernel_current_map (psi : Sites → ℂ) (h : hamiltonian 0 0 *ᵥ psi = 0) :
    WallChiralCurrent.projector *ᵥ psi = WallChiralCurrent.secondWall psi :=
  WallChiralCurrent.kernel_projector psi h

/-- It is not a wall selector on all states: the first-wall coordinate 2
is retained by the chiral projector while its second-wall restriction is zero. -/
theorem outer_wall_not_chiral_sector :
    ∃ psi : Sites → ℂ, WallChiralCurrent.projector *ᵥ psi = psi ∧
      WallChiralCurrent.secondWall psi = 0 ∧ psi ≠ 0 := by
  let psi : Sites → ℂ := Sum.elim (![0,0,1,0] : Fin 4 → ℂ) (fun _ => 0)
  refine ⟨psi, ?_, ?_, ?_⟩
  · ext s
    rcases s with i | i <;> fin_cases i <;>
      norm_num [psi, WallChiralCurrent.projector, WallChiralCurrent.chirality, gamma,
        sub_mulVec, smul_mulVec, fromBlocks_mulVec, mulVec, dotProduct, Fin.sum_univ_four]
  · ext s
    rcases s with i | i <;> simp [psi, WallChiralCurrent.secondWall]
  · intro h
    have he := congrFun h (.inl 2)
    norm_num [psi] at he

/-- An actual domain-wall zero mode is moved outside its kernel by KA's link.
This rules out identifying the two admitted light-wall structures wholesale. -/
theorem wall_link_leaves_zero_kernel :
    ∃ psi : Sites → ℂ, psi ≠ 0 ∧ hamiltonian 0 0 *ᵥ psi = 0 ∧
      hamiltonian 0 0 *ᵥ (SpinRootFamily.wallLink *ᵥ psi) ≠ 0 := by
  let psi := zeroState (![0,0,1,0] : Fin 4 → ℂ)
  have hs : SpinRootFamily.wallLink *ᵥ psi =
      Sum.elim (![0,0,1,0] : Fin 4 → ℂ) (fun _ => 0) := by
    simpa [psi, zeroState] using wall_link_action
      (![0,0,0,0] : Fin 4 → ℂ) (![0,0,1,0] : Fin 4 → ℂ)
  refine ⟨psi, ?_, ?_, ?_⟩
  · intro h
    have he := congrFun h (.inr 2)
    norm_num [psi, zeroState] at he
  · rw [kernel_coordinates]
    norm_num [psi, zeroState]
  · intro h
    have hc := (kernel_coordinates _).1 h
    rw [hs] at hc
    norm_num at hc

/-- These are endpoint charges, not three generation-dependent coupling amplitudes. -/
theorem scalar_charge_contract :
    PMConstants.SectorLinks.hops PMConstants.CarrierRepresentation.carrierStandard = (1,-1,-1,1) ∧
    PMConstants.SectorLinks.OneLink PMConstants.CarrierRepresentation.carrierStandard 1 :=
  ⟨PMConstants.SectorLinks.standard_links, PMConstants.LinkMass.link_charge_one⟩

end PMKAutomaton.LinkCrossing
