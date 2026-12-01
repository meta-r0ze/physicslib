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

The canonical graded wallLink transfers complementary gamma components
in opposite outer-wall directions. It preserves gamma chirality. The
existing domain-wall rest Hamiltonian is exactly -beta8 * wallLink.
Its zero modes are annihilated by wallLink. This matrix relation does not
identify wallLink with a scalar-dependent vertex: no scalar multiple of
it equals a single embedded directed domain-wall hop. Its adjoint
completion is the invertible full wall swap, not the rest Hamiltonian.

CarrierVacuumSector.embedding keeps the native carrier class and outer
wall tags. No unfiltered-copy intertwining law is claimed for this graded
coefficient. Outer walls, gamma chirality, beta modules and generation keys
remain distinct labels. Canonical graded reversal exchanges the outer walls
and beta modules, without selecting a nonzero rest phase.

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

/-- The canonical coefficient transfers complementary chirality components
in opposite outer-wall directions. -/
theorem wall_link_action (u v : Fin 4 → ℂ) :
    SpinRootFamily.wallLink *ᵥ Sum.elim u v =
      Sum.elim (DomainWallSpectrum.plus gamma *ᵥ v) (DomainWallSpectrum.minus gamma *ᵥ u) := by
  simp [SpinRootFamily.wallLink, fromBlocks_mulVec]

/-- The existing carrier embedding keeps the same native class on both walls. -/
theorem carrier_wall_map (c : Fin 3) (u v : Fin 4 → ℂ) :
    CarrierVacuumSector.embedding c *ᵥ Sum.elim u v =
      Sum.elim (CarrierParity.embedding c *ᵥ u) (CarrierParity.embedding c *ᵥ v) := by
  simp [CarrierVacuumSector.embedding, fromBlocks_mulVec]

/-- Outer-wall transfer preserves the gamma grading; it is not a chirality flip. -/
theorem wall_link_preserves_chirality :
    SpinRootFamily.wallLink * WallChiralCurrent.chirality =
      WallChiralCurrent.chirality * SpinRootFamily.wallLink := by
  ext (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;>
    norm_num [SpinRootFamily.wallLink, WallChiralCurrent.chirality, DomainWallSpectrum.plus,
      DomainWallSpectrum.minus, gamma, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four]

theorem wall_link_preserves_current :
    SpinRootFamily.wallLink * WallChiralCurrent.projector =
      WallChiralCurrent.projector * SpinRootFamily.wallLink := by
  simp only [WallChiralCurrent.projector, Matrix.mul_smul, Matrix.smul_mul,
    mul_sub, sub_mul, mul_one, one_mul, wall_link_preserves_chirality]

/-- The graded coefficient has no component between opposite chiral sectors. -/
theorem opposite_chiral_component_zero :
    (1-WallChiralCurrent.projector) * SpinRootFamily.wallLink * WallChiralCurrent.projector = 0 := by
  calc
    _ = (1-WallChiralCurrent.projector) * (WallChiralCurrent.projector * SpinRootFamily.wallLink) := by
      rw [Matrix.mul_assoc, wall_link_preserves_current]
    _ = ((1-WallChiralCurrent.projector)*WallChiralCurrent.projector) * SpinRootFamily.wallLink :=
      (Matrix.mul_assoc _ _ _).symm
    _ = 0 := by
      rw [sub_mul, one_mul, WallChiralCurrent.projector_idempotent, sub_self, zero_mul]

/-- A numerical toll or dressing cannot turn the chirality projector into
-beta*Pplus: its off-diagonal (2,0) entry is already different. -/
theorem no_scalar_repairs_directed_hop (z : ℂ) :
    z • SpinRootFamily.wallLink ≠
      fromBlocks (0 : Spin) (DomainWallSpectrum.hop beta gamma) 0 0 := by
  intro h
  have he := congrArg (fun A : Matrix Sites Sites ℂ => A (.inl 2) (.inr 0)) h
  norm_num [SpinRootFamily.wallLink, DomainWallSpectrum.hop, DomainWallSpectrum.plus, DomainWallSpectrum.minus,
    beta, gamma, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four] at he

/-- The graded coefficient is converted to the rest Hamiltonian by -beta8,
not by a scalar rescaling and not by its adjoint completion alone. -/
theorem domainwall_hop_map :
    hamiltonian 0 0 = -VacuumSplit.beta8 * SpinRootFamily.wallLink := by
  simp [hamiltonian, DomainWallSpectrum.H, DomainWallSpectrum.momentum,
    DomainWallSpectrum.hop, DomainWallSpectrum.back, VacuumSplit.beta8,
    SpinRootFamily.wallLink, fromBlocks_multiply, neg_mul, fromBlocks_neg]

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

/-- The canonical graded coefficient annihilates every domain-wall zero mode. -/
theorem wall_link_kills_zero_kernel (psi : Sites → ℂ)
    (h : hamiltonian 0 0 *ᵥ psi = 0) : SpinRootFamily.wallLink *ᵥ psi = 0 := by
  have hc := (kernel_coordinates psi).1 h
  ext (i|i) <;> fin_cases i <;>
    simp [SpinRootFamily.wallLink, DomainWallSpectrum.plus, DomainWallSpectrum.minus,
      gamma, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four,
      hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]

/-- These are endpoint charges, not three generation-dependent coupling amplitudes. -/
theorem scalar_charge_contract :
    PMConstants.SectorLinks.hops PMConstants.CarrierRepresentation.carrierStandard = (1,-1,-1,1) ∧
    PMConstants.SectorLinks.OneLink PMConstants.CarrierRepresentation.carrierStandard 1 :=
  ⟨PMConstants.SectorLinks.standard_links, PMConstants.LinkMass.link_charge_one⟩

end PMKAutomaton.LinkCrossing
