import ParticleConstants.RowTemplate
import Mathlib.Analysis.Real.Pi.Bounds
import E8Substrate.Descartes
/-!
# The light pair holds its composite's boundary covering

u and d are the only colour records at rest (`ParticleAction.MassHop.time_steps_first_generation`,
`rest_on_time_steps`), and a lone colour record owns no boundary (ParticleAction
`ColourConfinement.coloured_support_unbounded`); their composites do (Hadrons
`NucleonInterface.no_flux_admissible`, `ColourSinglet`). One spin-half degree-one cover of an owned
sphere carries `pi chi` (`CorrectionsII.boundary_phase`, `spherical_phase`), the size of the lepton
holonomy term; the full curvature is `2 pi chi` (`CorrectionsII.GaussBonnet`).

**Reading (`CoveringAtRest`, not proved).** The covering phase of a sphere is booked once, by the
record that covers it:
* an owner holds it inside its own provision and saves it along a closing branch (`row_mu`: `-pi chi`;
  the tau, not closing, has no term; the electron is the unit);
* a moving colour record (s, c, b) carries it in its line, with no term;
* a record at rest that covers a boundary it does not own cannot hold it in a line or save it on an
  owned path, so it books it as provision: the light pair, one spin-half cover each, holds `2 pi chi`.

Composite side: the nucleon base `Delta^2 - pi D - 1/D` (Hadrons `NucleonBase.base_eq_causalCone`)
subtracts the same `pi D = 2 pi chi` (`HadronForm.base_residual_pair_covering`). Under
`CorrectionsII.SplitPricing` (`DynamicalPricing` across two levels, `split_merges`) the inclusion
sits in the light pair and the saving in the composite that owns the sphere (`pair_split`; the two
spin-half covers, `two_spin_half_covers`), as the muon, which has no
parts, holds and saves its own `pi chi`. Both nucleons contain one `ud` pair, so the term is in their
shared base; the pion (`q qbar`) has no `ud` pair and no such term.

The reading leaves every existing row unchanged. Its one sharp consequence is the isospin-symmetric
ratio: with `(u + d)/2 = pi chi`, `s_over_mud` gives `ms/mud = 27.220` (FLAG 2024: `27.23(10)`).

**The split (reading `ClosureByDown`).** Closing a sphere takes `chi` full turns
(`E8Substrate.Descartes.sphere_two_turns`). d closes on both time orientations, `chi` of them; u on
one (`ParticleAction.MassHop.closing_time_steps`). The counts agree (`down_orientations_are_turns`); the reading is
one full turn per closing orientation, so d closes the sphere. This is proved from the lattice:
d's closing orientations are both time orientations, so d runs every boundary stream, and each run
stream turns `2 pi` per double cover (`down_runs_every_stream`, `down_streams_close`). u runs one
stream, inside d's, so its part is booked once (`BoundaryHolonomyOwnsPath`). u holds its tier-0
cone `D` (`row_u`); d holds what u does not: `downRow = 2 pi chi - D`. Then
`u_over_d`: `mu/md = 1/(pi - 1) = 0.4669` (FLAG 2024 0.465(24), BMW 0.485(19)) and `s_over_d`:
`ms/md = 19.965` (19.89(48)).

**Checks and retired readings.** Data in s-row units (s = 171.029): FLAG 2024 ms/mud = 27.23(10)
gives u + d = 12.562(46); mu/md is scheme-dependent through QED (BMW 0.485(19), MILC about 0.458,
FLAG 0.465(24)); Q = 22.6 against 22.3(8) (eta -> 3 pi). Excluded: d = D (u + d = 8), d = 2D
(u + d = 12, ms/mud 28.50), and a 1 : 2 split by orientations (mu/md 0.5). PM-3's hypercharge table
types u_R as manifold (D) and d_R as reflection (chi), as `ClosureByDown` does. A record-level
covering rule fails: `covering_requires_two` lets no colour record hold a cover, and owner and
closing cancelling for the electron contradicts the muon's `-pi chi`; the rule is split between
the runner and the owner (`CorrectionsII.SplitPricing`).
-/

noncomputable section
namespace ParticleConstants.LightPair
open E8Substrate E8Substrate.E8Values RowTemplate CorrectionsII

/-- The light pair's covering: two spin-half covers of the composite's sphere. -/
def pairCovering : ℝ := 2 * Real.pi * chi

theorem pairCovering_eq : pairCovering = 4 * Real.pi := by
  unfold pairCovering
  rw [chi_eq]
  push_cast
  ring

/-- The s row's enclosure. -/
theorem strangeRow_bounds : (171.029 : ℝ) < strangeRow ∧ strangeRow < 171.030 := by
  have ht := toll_cert 4
  norm_num [toll_formula] at ht
  unfold strangeRow
  rw [row_s]
  norm_num [margin_exact, toll_formula, Delta_eq, D_eq] at *
  constructor <;> linarith [ht.1, ht.2]

/-- **ms/mud = 27.220** with `mud = pi chi` (FLAG 2024: `27.23(10)`). -/
theorem s_over_mud :
    (27.219 : ℝ) < strangeRow / (pairCovering / 2) ∧ strangeRow / (pairCovering / 2) < 27.221 := by
  have hs := strangeRow_bounds
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hc : pairCovering / 2 = 2 * Real.pi := by rw [pairCovering_eq]; ring
  have hpos : 0 < pairCovering / 2 := by rw [hc]; positivity
  rw [lt_div_iff₀ hpos, div_lt_iff₀ hpos, hc]
  constructor <;> nlinarith

/-- The d row (`RowTemplate.downRow`) is the closure less u's cone. -/
theorem downRow_eq : downRow = pairCovering - D := by
  rw [show downRow = downProvision from row_d]
  simp only [downProvision, pairCovering]

theorem pair_sum : upRow + downRow = pairCovering := by
  rw [downRow_eq]
  unfold upRow
  rw [row_u]
  ring

theorem downRow_bounds : (8.5663 : ℝ) < downRow ∧ downRow < 8.5664 := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  rw [downRow_eq, pairCovering_eq, D_eq]
  push_cast
  constructor <;> linarith

/-- **mu/md = 1/(pi - 1) = 0.4669.** -/
theorem u_over_d : (0.4669 : ℝ) < upRow / downRow ∧ upRow / downRow < 0.4670 := by
  have hd := downRow_bounds
  have hpos : 0 < downRow := by linarith [hd.1]
  have hu : upRow = 4 := by unfold upRow; rw [row_u, D_eq]; norm_num
  rw [lt_div_iff₀ hpos, div_lt_iff₀ hpos, hu]
  constructor <;> linarith [hd.1, hd.2]

/-- **ms/md = 19.965** (19.89(48)). -/
theorem s_over_d : (19.964 : ℝ) < strangeRow / downRow ∧ strangeRow / downRow < 19.966 := by
  have hd := downRow_bounds
  have hs := strangeRow_bounds
  have hpos : 0 < downRow := by linarith [hd.1]
  rw [lt_div_iff₀ hpos, div_lt_iff₀ hpos]
  constructor <;> nlinarith [hd.1, hd.2, hs.1, hs.2]

/-! ## Two spin-half covers, split between the pair and its composite -/

/-- **Two spin-half degree-one covers of the owned sphere carry `2 pi chi`.** -/
theorem two_spin_half_covers {surface : ImpedanceTerms.ClosedSurface} {curvature a₁ a₂ φ₁ φ₂ : ℝ}
    {d₁ d₂ : ℤ} (hb : Derived.BoundaryPostulate surface) (hg : GaussBonnet surface curvature)
    (hc₁ : DegreeOneBoundaryCovering d₁ a₁ curvature) (hs₁ : SpinHalfHolonomy a₁ φ₁)
    (hc₂ : DegreeOneBoundaryCovering d₂ a₂ curvature) (hs₂ : SpinHalfHolonomy a₂ φ₂) :
    φ₁ + φ₂ = pairCovering := by
  rw [spherical_phase hb hg hc₁ hs₁, spherical_phase hb hg hc₂ hs₂]
  unfold pairCovering
  ring

/-- **The pair holds the covering, the composite saves it** (`SplitPricing`): the pair's net carries
`+2 pi chi`, the composite's `-2 pi chi`, and the merged ledger is `DynamicalPricing`. -/
theorem pair_split {dPair dWhole : ℝ} {pair whole : PersistenceMechanics.LedgerSigns.Entry}
    (h : SplitPricing dPair dWhole pairCovering pair whole) :
    pair.net = dPair + pairCovering ∧ whole.net = dWhole - pairCovering ∧
      DynamicalPricing (dPair + dWhole) pairCovering (mergeEntries pair whole) :=
  ⟨(split_nets h).1, (split_nets h).2, split_merges h⟩

/-! ## d's closing orientations are the sphere's turns -/

/-- **d has as many closing time orientations as the sphere has full turns to close.** Closing a
`chi = 2` surface takes two full turns for any triangulation (`E8Substrate.Descartes.sphere_two_turns`);
d closes on both time orientations, `chi` of them (`ParticleAction.MassHop.closing_time_steps`). `ClosureByDown`
reads this equality of counts as one turn per orientation. -/
theorem down_orientations_are_turns {V F E : ℕ} (T : E8Substrate.Descartes.Triangulation V F)
    (hE : 3 * F = 2 * E) (hχ : (V : ℝ) - E + F = 2) (c : Fin 3) :
    (∑ v, E8Substrate.Descartes.defect T v) / (2 * Real.pi) =
      (ParticleAction.MassHop.closingTimeSteps 1 (.inl (c, 1)) (.inr (.inl (c, 1))) : ℝ) := by
  rw [E8Substrate.Descartes.sphere_two_turns T hE hχ, (ParticleAction.MassHop.closing_time_steps c).2.1, chi_eq]
  norm_num

/-! ## d runs every boundary stream; u runs one inside it -/

/-- The boundary streams a record at rest runs: its closing time orientations
(`ParticleAction.MassHop.closingOrientations`), carried to the wall walk's streams by a bijection `e`. The time
orientations are the boundary wires (`RowTemplate.boundary_wires_are_time`), whose orientations the
walk's direction reads (`Coefficients.hop_orientation_native`). Every result below holds for every
such `e`. -/
def runStreams (e : Bool ≃ BoundaryInterface.Stream) (cL cR : E8Constants.PacketGaugeActions.Channels) :
    Finset BoundaryInterface.Stream :=
  (ParticleAction.MassHop.closingOrientations 1 cL cR).map e.toEmbedding

/-- **`ClosureByDown` from the lattice.** d closes on both time orientations, so it runs every
boundary stream; u closes on one, so it runs one stream, and that stream lies inside d's: u's part
is booked once, inside the closure (`BoundaryInterface.BoundaryHolonomyOwnsPath`, the cited reading
that also puts the muon's path inside its boundary). -/
theorem down_runs_every_stream (e : Bool ≃ BoundaryInterface.Stream) (c : Fin 3) :
    runStreams e (.inl (c,1)) (.inr (.inl (c,1))) = Finset.univ ∧
      (∃ s, runStreams e (.inl (c,0)) (.inr (.inl (c,0))) = {s}) ∧
      BoundaryInterface.BoundaryHolonomyOwnsPath (runStreams e (.inl (c,0)) (.inr (.inl (c,0))))
        (runStreams e (.inl (c,1)) (.inr (.inl (c,1)))) := by
  obtain ⟨_, hd, hu⟩ := ParticleAction.MassHop.closing_orientations c
  have hd' : runStreams e (.inl (c,1)) (.inr (.inl (c,1))) = Finset.univ := by
    simp only [runStreams, hd, Finset.map_univ_equiv]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hu
  refine ⟨hd', ⟨e a, ?_⟩, ?_⟩
  · simp [runStreams, ha]
  · rw [hd']
    exact Finset.subset_univ _

/-- **d's streams close the sphere.** A run stream turns once, `2 pi`, per double cover (two
refreshes: `BoundaryInterface.wall_double_cover`, `streamPrice` per refresh). d runs every stream,
so it carries `chi` full turns: the closure of the sphere (`E8Substrate.Descartes.sphere_two_turns`,
`down_orientations_are_turns`), `2 pi chi`, the pair covering. -/
theorem down_streams_close (e : Bool ≃ BoundaryInterface.Stream) (c : Fin 3) :
    ∑ s ∈ runStreams e (.inl (c,1)) (.inr (.inl (c,1))), 2 * BoundaryInterface.streamPrice s =
      pairCovering := by
  rw [(down_runs_every_stream e c).1, Fintype.sum_bool, pairCovering_eq]
  simp only [BoundaryInterface.streamPrice]
  ring

/-- **The light pair runs every stream of the sphere and carries its closure.** u's stream lies in
d's (`down_runs_every_stream`), so together they run every boundary stream, carrying `2 pi chi`.
Under `CoveringAtRest` the runner books what it runs (Capacity: a record pays its own executions)
and the sphere's owner saves it (`DynamicalPricing`, `BoundaryHolonomyOwnsPath`). -/
theorem pair_runs_closure (e : Bool ≃ BoundaryInterface.Stream) (c : Fin 3) :
    runStreams e (.inl (c,0)) (.inr (.inl (c,0))) ∪ runStreams e (.inl (c,1)) (.inr (.inl (c,1))) =
        Finset.univ ∧
      ∑ s ∈ runStreams e (.inl (c,0)) (.inr (.inl (c,0))) ∪
          runStreams e (.inl (c,1)) (.inr (.inl (c,1))), 2 * BoundaryInterface.streamPrice s =
        pairCovering := by
  obtain ⟨hd, _, hsub⟩ := down_runs_every_stream e c
  have hU : runStreams e (.inl (c,0)) (.inr (.inl (c,0))) ∪
      runStreams e (.inl (c,1)) (.inr (.inl (c,1))) = Finset.univ := by
    rw [Finset.union_eq_right.mpr hsub, hd]
  refine ⟨hU, ?_⟩
  rw [hU, ← hd]
  exact down_streams_close e c

/-- **A quark and an antiquark cover the sphere with opposite orientation, so their phases
cancel.** The conjugate record runs on the `-E` branch (ParticleAction `CatalogueRecords.conjugate_record`),
which reverses its cover: solid angle `-curvature`. With a degree-one cover for the quark, the two
spin-half phases sum to zero. This is the candidate reason the pion ledger (`q qbar`) has no
covering term. -/
theorem conjugate_covers_cancel {curvature a₁ a₂ φ₁ φ₂ : ℝ} {d₁ : ℤ}
    (hc₁ : DegreeOneBoundaryCovering d₁ a₁ curvature) (hs₁ : SpinHalfHolonomy a₁ φ₁)
    (hc₂ : a₂ = -curvature) (hs₂ : SpinHalfHolonomy a₂ φ₂) : φ₁ + φ₂ = 0 := by
  rw [hs₁, hs₂, hc₁.2, hc₂]
  ring

/-! ## Exports: the light-quark ratios -/

/-- ms / mud, mud the isospin average `(u + d)/2`. -/
def sOverMud : ℝ := strangeRow / ((upRow + downRow) / 2)
/-- mu / md. -/
def uOverD : ℝ := upRow / downRow
/-- ms / md. -/
def sOverD : ℝ := strangeRow / downRow

theorem sOverMud_value : (27.219 : ℝ) < sOverMud ∧ sOverMud < 27.221 := by
  unfold sOverMud
  rw [pair_sum]
  exact s_over_mud

theorem uOverD_value : (0.4669 : ℝ) < uOverD ∧ uOverD < 0.4670 := u_over_d

theorem sOverD_value : (19.964 : ℝ) < sOverD ∧ sOverD < 19.966 := s_over_d


open ParticleSubstrate.WallRestPhase ParticleSubstrate.RestWorkload BoundaryInterface

/-- Every orientation chart must move with refresh parity. Either
initial naming gives a held decoding after updating that parity. -/
theorem tracked_direction (e : Bool ≃ Stream) (p : Ports) (odd : Bool) :
    e.symm (Bool.xor (!odd) (((step (arcMarkers 43))^[43] p).2)) =
      e.symm (Bool.xor odd p.2) := by
  rw [refresh_reverses]
  cases odd <;> cases p.2 <;> rfl

/-- A fixed direction subset closed under the bound refresh has to pay
for both streams when nonempty. A singleton cannot be held that way. -/
theorem closed_stream_bill (b : StreamBinding) (hb : b.Coherent)
    (S : Finset Stream) (hne : S.Nonempty)
    (held : ∀ p : Ports, p.2 ∈ S → ((step b.marker)^[43] p).2 ∈ S) :
    S = Finset.univ ∧ (∑ s ∈ S, streamPrice s) = 2 * Real.pi := by
  obtain ⟨s,hs⟩ := hne
  have ht := held (0,s) hs
  rw [hb] at ht
  have hall : S = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro t
    change (!s) ∈ S at ht
    cases s <;> cases t <;> assumption
  rw [hall]
  exact ⟨rfl, by rw [Fintype.sum_bool]; simp [streamPrice, two_mul]⟩

/-- On the shared refresh the moving singleton is contained in the
boundary in either parity. Holding the initial direction fixed would
fail after the first refresh. -/
theorem pair_clock (e : Bool ≃ Stream) (c : Fin 3) :
    let U := runStreams e (.inl (c,0)) (.inr (.inl (c,0)))
    let B := runStreams e (.inl (c,1)) (.inr (.inl (c,1)))
    ∃ s : Stream, U = {s} ∧
      (∀ p : Ports, p.2 = s → ((step (arcMarkers 43))^[43] p).2 ∉ U) ∧
      ∀ odd : Bool, BoundaryHolonomyOwnsPath ({Bool.xor odd s} : Finset Stream) B ∧
        streamPrice (Bool.xor odd s) = Real.pi ∧
        (∑ j ∈ B, streamPrice j) = 2 * Real.pi := by
  obtain ⟨hd, ⟨s,hs⟩, _⟩ := down_runs_every_stream e c
  dsimp only
  rw [hd,hs]
  refine ⟨s,rfl,?_,fun odd => ⟨path_is_one_stream _, rfl, ?_⟩⟩
  · intro p hp
    rw [refresh_reverses,hp]
    cases s <;> decide
  · rw [Fintype.sum_bool]
    simp [streamPrice, two_mul]

end ParticleConstants.LightPair
