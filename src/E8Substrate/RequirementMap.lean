import E8Substrate.Address
import PersistenceMechanics.Requirements
import Mathlib.Logic.Relation
import E8Substrate.Vacuum
import E8Substrate.MainTheorem
import E8Substrate.DerivedParameters
import E8Substrate.ImpedanceTerms

/-!
# The requirement ↔ postulate ↔ theorem bridge

`PersistenceMechanics.Requirements` names PM's three requirements, the six pillars, and the
substrate-postulate **readings** (with the theorem names as strings, since the framework layer is
upstream). This module closes the loop with real references:

* `Consequence` states, for each reading, the substrate-side proposition it delivers, and
  `consequence_holds` proves every one from the actual `E8Substrate` theorem.
* `geometric_reading` proves the **reading itself**: a `Geometric` substrate with a bijective
  update satisfies PM's three requirements (`PMRequirements`).
* `finite_generated_of_local_moves` proves finite generation from bounded elementary moves,
  connectivity, finite cost sublevels and additive composition. The universal
  move package would contradict `not_S1_residual`. `Address` supplies the weighted `ℤ^(∞)` witness
  (finite sublevels, not finitely generated, fails bit-addressing and the common bound).

So the direction is explicit end to end: **PM requirements → readings → postulates → the substrate
is derived**, with both ends machine-checked.
-/

noncomputable section
namespace E8Substrate.RequirementMap
open PersistenceMechanics.Requirements
open E8Substrate.Vacuum
open Matrix

/-- The substrate-side consequence of each postulate reading, as a proposition. Each is proved
below from the real theorem (see the docstrings there). -/
def Consequence : Postulate → Prop
  | .addresses => True
  | .finiteLevels => ∀ s : Substrate, Geometric s → (s.A.map (Int.cast : ℤ → ℝ)).PosDef
  | .readable => ∀ s : Substrate, Geometric s → IsUnit s.A.det
  | .bitAddressed =>
      ∀ s : Substrate, Geometric s → ∃ M : Matrix (Fin s.n) (Fin s.n) ℤ, s.A * M = (2 : ℤ) • 1
  | .exchange => ∀ s : Substrate, Geometric s → ∀ z : Fin s.n → ℤ, Even (z ⬝ᵥ (s.A *ᵥ z))
  | .oneClass => ∀ s : Substrate, Geometric s → OneClassAtRank s.n → ClaimBoundary.IsE8 s.A
  | .sectors => ∀ s : Substrate, SectorPostulates s →
      ∃ S : Matrix (Fin s.n) (Fin 8) ℤ, Sᵀ * s.A * S = Channels.d4d4
  | .clockPlane => ∀ (s : Substrate) (Δ : ℕ), Geometric s → OneClassAtRank s.n →
      SectorPostulates s →
      ClockPostulates s Δ → Δ = 43
  | .clockSchedule => ∀ (s : Substrate) (Δ : ℕ), Geometric s → OneClassAtRank s.n →
      SectorPostulates s →
      ClockPostulates s Δ → Δ = 43
  | .signature => ∀ q : Fin 5, Derived.SignaturePostulate q → q.val = 1
  | .boundary => ∀ S : ImpedanceTerms.ClosedSurface, Derived.BoundaryPostulate S → S.euler = 2

/-- **Every reading delivers its consequence**, proved from the substrate theorem:
`geometric_lattice`, `geometric_selects_e8`, `sectors_are_d4`, `vacuum_selects`, `Derived.one_time`,
`Derived.boundary_sphere`. -/
theorem consequence_holds : ∀ p : Postulate, Consequence p := by
  intro p
  cases p
  · trivial
  · intro s h; exact (geometric_lattice h).1
  · intro s h; exact (geometric_lattice h).2.2.1
  · intro s h; exact h.bitAddressed
  · intro s h z; exact (geometric_lattice h).2.1 z
  · intro s h hc; exact geometric_selects_e8 h hc
  · intro s h; exact sectors_are_d4 h
  · intro s Δ h hc hsec hcl; exact (vacuum_selects h hc hsec hcl).2.2.1
  · intro s Δ h hc hsec hcl; exact (vacuum_selects h hc hsec hcl).2.2.1
  · intro q h; exact Derived.one_time h
  · intro S h; exact (Derived.boundary_sphere h).2

/-- **The reading: `Geometric` satisfies PM's requirements.** A substrate whose cost levels are
finite (`Geometric.finite`) and whose update is a bijection (Conservation and
Causality, `PMRequirements.bijective`) is a `PMRequirements` instance on `ℤⁿ`. So `Geometric` *is* the lattice reading of the
three requirements, not an independent assumption. -/
def geometric_reading {s : Substrate} (h : Geometric s)
    (step : (Fin s.n → ℤ) → (Fin s.n → ℤ)) (hstep : Function.Bijective step) :
    PMRequirements (Fin s.n → ℤ) where
  step := step
  cost := fun (x : Fin s.n → ℤ) => ((x ⬝ᵥ (s.A *ᵥ x) : ℤ) : ℝ)
  finiteness := by
    intro c
    refine (h.finite (Int.floor c)).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact Int.le_floor.mpr hx
  conservation := hstep.1
  causality := hstep.2


/-- **Finite generation from bounded elementary moves.** Let `M` be an additive address
group with a cost `cost` whose sublevels are finite. Let `move : S → M` be the elementary move
increments and `step` their transition relation. Assume:

1. `hbound` — the elementary moves have a common finite cost bound `B`;
2. `hconn` — every address is reachable from `0` by a finite chain of `step` moves;
3. `hfin` — finite cost sublevels (`PMRequirements.finiteness`);
4. `hcompose` — the moves compose additively: `step x y` iff `y = x + move s` for some `s`.

Then the increments `range move` form a finite generating set of `M` as a `ℤ`-module.
`hfin` plus `hbound` is premise 3: `range move` is a subset of the finite sublevel
`{x | cost x ≤ B}`. Connectivity then puts every address in `span ℤ (range move)`, and a
finite spanning set is finite generation (`Module.Finite.span_of_finite` /
`Submodule.fg_span`).

**Premise tracing before the lattice** (see `E8Substrate/TODO.md` and `S1_residual`):

* finiteness of move increments: sourced from `PersistenceMechanics.Requirements` —
  `PMRequirements.finiteness` (exactly `hfin` via `finite_generated_of_PM_local_moves`);
* common cost bound on elementary moves: **cited PM-1 reading** (System 0, "Finiteness Mandates a
  Discrete, Homogeneous Lattice": a finite local description lists finitely many moves). PM alone has no pre-lattice locality axiom
  bounding move cost: `Requirements.Postulate.clockSchedule` is gap-only observation, Toll
  (`PersistenceMechanics.Pillars.toll_excludes_zeno`) gives a positive *lower* bound on
  transition duration, not an upper bound on move cost, and `E8Action.Admission` /
  `NativePacketUpdate.native_local` (bounded stencil) are post-lattice statements;
* connectivity under the moves: **reading**: the carrier is the reachable addresses, since an address
  that no move reaches affects nothing. It is not automatic: `PMRequirements.causality` is only surjectivity of
  the arbitrary update (with Conservation a bijection), not a single orbit; the permutation
  model in `PersistenceMechanics.Requirements.requirements_not_lattice` is disconnected under
  additive moves (and has no additive structure). `E8Action.DiscreteCausal.ReachN` is defined
  only after the lattice update stencil exists;
* additive composition: **cited PM-1 reading** (homogeneity: the same moves at every address). It is not
  automatic either: `PMRequirements` has an arbitrary update `step : S → S`;
  `requirements_not_lattice` explicitly notes that Finiteness, Conservation and Causality
  carry no additive/address structure. This is the `hcompose` hypothesis below.
-/
theorem finite_generated_of_local_moves
    {M : Type*} [AddCommGroup M] {S : Type*} (move : S → M) (step : M → M → Prop)
    (cost : M → ℝ)
    (hfin : ∀ c : ℝ, {x : M | cost x ≤ c}.Finite)
    (hbound : ∃ B : ℝ, ∀ s : S, cost (move s) ≤ B)
    (hconn : ∀ x : M, Relation.ReflTransGen step 0 x)
    (hcompose : ∀ x y : M, step x y ↔ ∃ s : S, y = x + move s) :
    Module.Finite ℤ M := by
  obtain ⟨B, hB⟩ := hbound
  -- Premise 3: the common bound places all increments in one finite cost sublevel.
  have hfinite_move : (Set.range move).Finite := by
    refine (hfin B).subset ?_
    rintro _ ⟨s, rfl⟩
    exact hB s
  -- Connectivity plus additive composition puts every address in the span of the increments.
  have hmem : ∀ x : M, x ∈ Submodule.span ℤ (Set.range move) := by
    intro x
    have hx := hconn x
    induction hx with
    | refl => exact Submodule.zero_mem _
    | tail hprev hstep ih =>
        rw [hcompose _ _] at hstep
        obtain ⟨s, rfl⟩ := hstep
        exact Submodule.add_mem _ ih (Submodule.subset_span ⟨s, rfl⟩)
  have hspan : Submodule.span ℤ (Set.range move) = ⊤ :=
    top_unique (fun x _ => hmem x)
  have hfg : (⊤ : Submodule ℤ M).FG := by
    rw [← hspan]
    exact Submodule.fg_span hfinite_move
  exact Module.Finite.of_fg_top hfg

/-- The same lemma with the finite-cost hypothesis taken directly from PM's Finiteness
requirement (`PMRequirements.finiteness`). The other three hypotheses are the cited
readings traced in `finite_generated_of_local_moves`. -/
theorem finite_generated_of_PM_local_moves
    {M : Type*} [AddCommGroup M] (r : PMRequirements M)
    {S : Type*} (move : S → M) (step : M → M → Prop)
    (hbound : ∃ B : ℝ, ∀ s : S, r.cost (move s) ≤ B)
    (hconn : ∀ x : M, Relation.ReflTransGen step 0 x)
    (hcompose : ∀ x y : M, step x y ↔ ∃ s : S, y = x + move s) :
    Module.Finite ℤ M :=
  finite_generated_of_local_moves move step r.cost r.finiteness hbound hconn hcompose

/-- The bare finite generation question. There is no bit-addressing
hypothesis in this proposition. Paper I L supplies more structure. -/
def S1_residual : Prop :=
  ∀ (M : Type*) [AddCommGroup M] (r : PMRequirements M)
    (B : LinearMap.BilinForm ℤ M) (_hcost : ∀ x, r.cost x = (B x x : ℝ)),
    Module.Finite ℤ M

/-- Bundle the existing weighted form linearly in both arguments. -/
private noncomputable def weightedB : LinearMap.BilinForm ℤ (ℕ →₀ ℤ) :=
  Finsupp.lsum ℤ (fun i : ℕ => LinearMap.toSpanSingleton ℤ _
    (((i : ℤ) + 1) • (Finsupp.lapply i : (ℕ →₀ ℤ) →ₗ[ℤ] ℤ)))

/-- Identity is a reversible update. The weighted finite-support
example therefore refutes the universal residual, and hence the old
move package quantified over every PMRequirements. The live local
result is finite_generated_of_PM_local_moves. The example fails
bit-addressing, so does not settle that stronger version. -/
theorem not_S1_residual : ¬ S1_residual.{0} := by
  intro h
  let r : PMRequirements (ℕ →₀ ℤ) :=
    ⟨id,fun x => Address.weightedQ x,Address.weightedQ_finite_cost_levels,
      Function.injective_id,Function.surjective_id⟩
  apply Address.finsupp_not_finite_generated
  apply h _ r weightedB
  intro x
  have hx : weightedB x x = Address.weightedForm x x := by
    simp [weightedB,Finsupp.lsum_apply,Finsupp.sum,Address.weightedForm,
      LinearMap.toSpanSingleton_apply,Finset.sum_apply,mul_left_comm,mul_assoc]
  rw [hx,Address.weightedForm_self]
  simp [r]

end E8Substrate.RequirementMap
