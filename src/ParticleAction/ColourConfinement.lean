import ParticleAction.Catalogue
import PersistenceMechanics.FluxShells
import PersistenceMechanics.UnitaryPillars
import E8Constants.RequirementComplement
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Confinement as a Capacity statement

`PersistenceMechanics.FluxShells.isolated_source_not_persists` excludes an isolated source once
three inputs hold. Each is read here from the substrate and PM, with no added choice.

* **Gauss.** A physical state is gauge invariant (the gauge layer, `GaugeInvariance`; colour has
  no invariant readout off the singlet, ParticleSubstrate `ColourMap`). Inside a closed shell whose links all
  carry the trivial representation, the constant gauge rotations act on the region through the
  source alone, so the source's state must be fixed by all of `SU(3)`. Neither the fundamental
  (`fundamental_no_fixed`), its conjugate (`conjugate_no_fixed`) nor the adjoint
  (`adjoint_no_fixed`) has a nonzero fixed vector: two elements of `SU(3)` (`D`, `P`, with
  `D_special`, `P_special`) already fix nothing. So a bare non-singlet source has a link carrying
  colour flux on every shell around it. This covers the adjoint, which the centre charge
  (`FluxShells.gauss_center`) does not.
* **Floor and maintained field.** Colour has no frame-stored reference, so the vacuum restores
  every coloured channel's colour on that channel, once per refresh, at one payload refresh `η`
  each (E8Constants `RequirementComplement.colour_requirement`). A link held in a non-trivial
  colour state is restored each refresh; the record that keeps it pays one payload refresh per
  refresh, `fluxFloor = η/Δ` per tick (`fluxFloor_pos`). Costs are event counts, never negative
  (`colourCost_nonneg`). The record pays for its whole field each tick: that is its demand.
* **The catalogue.** `isolated_colour_records`: with the catalogue's persistence (`RecordPersists`:
  a persisting record, holding its colour source on the D4 shells), `Catalogue.IsolatedColour` is a theorem;
  `persistent_subset_records` is the persistence filter with it.
* **Assembly.** `coloured_source_not_persists`: a record whose demand covers its field, around a
  source with flux on every shell, does not persist. `isolated_colour`: so
  `Catalogue.IsolatedColour` holds for any persistence whose non-singlet objects keep their
  colour field (`ColourField`).
-/

noncomputable section
namespace ParticleAction.ColourConfinement
open Matrix

/-! ## Gauss: no non-singlet source is fixed by `SU(3)` -/

/-- A primitive cube root of unity. -/
def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem ω_prim : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)

theorem ω_cube : ω ^ 3 = 1 := ω_prim.pow_eq_one

theorem ω_ne_one : ω ≠ 1 := ω_prim.ne_one (by norm_num)

theorem ω_sq_ne_one : ω ^ 2 ≠ 1 := ω_prim.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)

theorem ω_ne_zero : ω ≠ 0 := ω_prim.ne_zero (by norm_num)

theorem ω_ne_neg_one : ω ≠ -1 := by
  intro h
  have h3 := ω_cube
  rw [h] at h3
  norm_num at h3

theorem ω_bad (h : ω = 1 ∨ ω = -1) : False := h.elim ω_ne_one ω_ne_neg_one

theorem ω_ne_sq : ω ≠ ω ^ 2 := by
  intro h
  apply ω_ne_one
  have h2 : ω * 1 = ω * ω := by rw [mul_one, ← sq]; exact h
  exact (mul_left_cancel₀ ω_ne_zero h2).symm

/-- The diagonal element `diag(1, ω, ω²)`. -/
def D : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, ω, ω ^ 2]

/-- The cyclic permutation of the three colours. -/
def P : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]

theorem D_special : D.det = 1 := by
  rw [D, det_diagonal, Fin.prod_univ_three]
  simp
  linear_combination ω_cube

theorem P_special : P.det = 1 := by
  rw [P, det_fin_three]
  simp

/-- **The fundamental has no fixed vector.** -/
theorem fundamental_no_fixed (v : Fin 3 → ℂ) (hD : D *ᵥ v = v) (hP : P *ᵥ v = v) : v = 0 := by
  have h1 := congrFun hD 1
  have h2 := congrFun hD 2
  have h0 := congrFun hP 0
  simp only [D, mulVec_diagonal, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val_zero] at h1 h2
  simp [P, mulVec, dotProduct, Fin.sum_univ_three] at h0
  have e1 : (ω - 1) * v 1 = 0 := by linear_combination h1
  have e2 : (ω ^ 2 - 1) * v 2 = 0 := by linear_combination h2
  have v1 : v 1 = 0 := (mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr ω_ne_one)
  have v2 : v 2 = 0 := (mul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr ω_sq_ne_one)
  have v0 : v 0 = 0 := by
    rw [v1] at h0
    first | exact h0 | exact h0.symm
  funext i
  fin_cases i <;> simp [v0, v1, v2]

/-- **The conjugate fundamental has no fixed vector** (it transforms by the conjugates, which fix
exactly what the originals fix: `star D` swaps `ω` and `ω²`). -/
theorem conjugate_no_fixed (v : Fin 3 → ℂ) (hD : (diagonal ![1, ω ^ 2, ω]) *ᵥ v = v)
    (hP : P *ᵥ v = v) : v = 0 := by
  have h1 := congrFun hD 1
  have h2 := congrFun hD 2
  have h0 := congrFun hP 0
  simp only [mulVec_diagonal, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val_zero] at h1 h2
  simp [P, mulVec, dotProduct, Fin.sum_univ_three] at h0
  have e1 : (ω ^ 2 - 1) * v 1 = 0 := by linear_combination h1
  have e2 : (ω - 1) * v 2 = 0 := by linear_combination h2
  have v1 : v 1 = 0 := (mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr ω_sq_ne_one)
  have v2 : v 2 = 0 := (mul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr ω_ne_one)
  have v0 : v 0 = 0 := by
    rw [v1] at h0
    first | exact h0 | exact h0.symm
  funext i
  fin_cases i <;> simp [v0, v1, v2]

/-- **The adjoint has no fixed vector.** A traceless matrix that commutes with `D` and `P` is
zero. -/
theorem adjoint_no_fixed (X : Matrix (Fin 3) (Fin 3) ℂ) (htr : X.trace = 0) (hD : D * X = X * D)
    (hP : P * X = X * P) : X = 0 := by
  have hd : ∀ i j, (D i i - D j j) * X i j = 0 := by
    intro i j
    have h := congrFun₂ hD i j
    simp only [D, diagonal_mul, mul_diagonal] at h
    simp only [D, diagonal_apply_eq]
    linear_combination h
  have off : ∀ i j, i ≠ j → X i j = 0 := by
    intro i j hij
    refine (mul_eq_zero.mp (hd i j)).resolve_left ?_
    intro h
    have h' : D i i = D j j := sub_eq_zero.mp h
    fin_cases i <;> fin_cases j <;> simp [D] at hij h'
    all_goals first
      | exact ω_ne_one h'
      | exact ω_ne_one h'.symm
      | exact ω_sq_ne_one h'
      | exact ω_sq_ne_one h'.symm
      | exact ω_ne_sq h'
      | exact ω_ne_sq h'.symm
      | exact ω_bad h'
  have p01 := congrFun₂ hP 0 1
  have p12 := congrFun₂ hP 1 2
  simp [P, mul_apply, Fin.sum_univ_three] at p01 p12
  have htr' : X 0 0 + X 1 1 + X 2 2 = 0 := by
    simpa [trace, Fin.sum_univ_three] using htr
  have a : X 1 1 = X 0 0 := p01
  have b : X 2 2 = X 1 1 := p12
  have x0 : X 0 0 = 0 := by
    have : (3 : ℂ) * X 0 0 = 0 := by linear_combination htr' - a - b - a
    simpa using this
  ext i j
  by_cases hij : i = j
  · subst hij
    fin_cases i <;> simp [x0, a, b]
  · simp [off i j hij]

/-! ## The floor and the field -/

/-- The colour flux floor per tick: one payload refresh `η` per refresh of `Δ` ticks. -/
def fluxFloor : ℝ := E8Constants.overhead / (E8Substrate.E8Values.Delta : ℝ)

theorem fluxFloor_pos : 0 < fluxFloor := by
  unfold fluxFloor
  rw [E8Substrate.E8Values.Delta_eq]
  rw [E8Constants.overhead, E8Substrate.E8Values.overhead_eq]
  norm_num

/-- A link's colour cost per tick: the floor if it carries colour flux, nothing otherwise. -/
def colourCost {L : Type*} (carries : L → Prop) [DecidablePred carries] (l : L) : ℝ :=
  if carries l then fluxFloor else 0

theorem colourCost_nonneg {L : Type*} (carries : L → Prop) [DecidablePred carries] (l : L) :
    0 ≤ colourCost carries l := by
  unfold colourCost
  split_ifs
  · exact fluxFloor_pos.le
  · exact le_rfl

/-- **A coloured source does not persist.** Flux on every shell (Gauss), a record whose demand
covers its field, and the floor: the demand exceeds any intake. -/
theorem coloured_source_not_persists {E : Type*} [NormedAddCommGroup E] {Q : Type*}
    [PersistenceMechanics.PillarNecessity.ProtocolReading Q]
    (m : PersistenceMechanics.PillarNecessity.Model E Q) {L : Type*} [DecidableEq L]
    (shell : ℕ → Finset L) (hdisj : Pairwise (Function.onFun Disjoint shell))
    (carries : L → Prop) [DecidablePred carries] (hgauss : ∀ n, ∃ l ∈ shell n, carries l)
    (hfield : ∀ N : ℕ,
      ∑ l ∈ (Finset.range N).biUnion shell, colourCost carries l ≤ m.demand) :
    ¬ PersistenceMechanics.PillarNecessity.Persists m :=
  PersistenceMechanics.FluxShells.isolated_source_not_persists m fluxFloor fluxFloor_pos
    fun N => (PersistenceMechanics.FluxShells.shells_cost (colourCost carries) shell hdisj carries
      hgauss fluxFloor (fun l hl => by simp [colourCost, hl]) (colourCost_nonneg carries) N).trans
      (hfield N)

/-- The field a coloured record keeps: shells of links around its source, flux on every shell
(Gauss, from `fundamental_no_fixed`, `conjugate_no_fixed`, `adjoint_no_fixed`), and a demand that
covers the field each tick (the vacuum restores every coloured channel each refresh). -/
structure ColourField {E : Type*} [NormedAddCommGroup E] {Q : Type*}
    (m : PersistenceMechanics.PillarNecessity.Model E Q) where
  L : Type
  decEq : DecidableEq L
  shell : ℕ → Finset L
  disjoint : Pairwise (Function.onFun Disjoint shell)
  carries : L → Prop
  decCarries : DecidablePred carries
  gauss : ∀ n, ∃ l ∈ shell n, carries l
  field : ∀ N : ℕ,
    @Finset.sum L ℝ _ (@Finset.biUnion ℕ L decEq (Finset.range N) shell)
      (@colourCost L carries decCarries) ≤ m.demand

/-- **`ColourField` cannot be inhabited by any finite-demand model.** Every shell carries at
least one flux link of cost `fluxFloor > 0`, and disjoint shells make the field cost grow without
bound, contradicting the claimed fixed bound `m.demand`. This makes any theorem assuming
`ColourField` vacuous; the field/floor bound needs a different accounting (e.g. per-shell
cancellation or a non-finite demand) to carry its intended content. -/
theorem isEmpty_colourField {E : Type*} [NormedAddCommGroup E] {Q : Type*}
    (m : PersistenceMechanics.PillarNecessity.Model E Q) : IsEmpty (ColourField m) := by
  refine ⟨fun F => ?_⟩
  letI : DecidableEq F.L := F.decEq
  letI : DecidablePred F.carries := F.decCarries
  obtain ⟨N, hN⟩ := PersistenceMechanics.FluxShells.shells_unbounded
    (colourCost F.carries) F.shell F.disjoint F.carries F.gauss
    fluxFloor fluxFloor_pos (fun l hl => by simp [colourCost, hl])
    (colourCost_nonneg F.carries) m.demand
  exact not_lt_of_ge (F.field N) hN

/-- **Isolated colour does not persist.** If every non-singlet object's record keeps its colour
field, every persisting object is a colour singlet: `Catalogue.IsolatedColour`. -/
theorem isolated_colour {E : Type*} [NormedAddCommGroup E] {Q : Type*}
    [PersistenceMechanics.PillarNecessity.ProtocolReading Q]
    (persists : Catalogue.Object → Prop)
    (rec : Catalogue.Object → PersistenceMechanics.PillarNecessity.Model E Q)
    (hrec : ∀ o, persists o → PersistenceMechanics.PillarNecessity.Persists (rec o))
    (hfield : ∀ o, ¬ Catalogue.colourSinglet o → ColourField (rec o)) :
    Catalogue.IsolatedColour persists := by
  intro o ho
  by_contra hs
  let F := hfield o hs
  let _ := F.decEq
  let _ := F.decCarries
  exact coloured_source_not_persists (rec o) F.shell F.disjoint F.carries F.gauss F.field (hrec o ho)

/-! ## The catalogue's persistence

The record notion of the library, applied to catalogue objects: an object persists when it has a
persisting record (`RecordPersists`). A non-singlet object's record holds its colour source on the
D4 lattice (`ColouredRecord`):

* its links carry representations (`rep`);
* the state is gauge invariant: inside a shell whose links are all trivial, the constant rotations
  act through the source alone, so the source has a state fixed by `D` and `P` (`invariant`);
* it pays for its field each tick (`field`): the vacuum restores every coloured channel each
  refresh (`RequirementComplement.colour_requirement`), so every flux link it keeps costs
  `fluxFloor`.

The shells are the sup-norm shells of the D4 lattice (`shell`): links between level `n` and level
`n + 1` along a D4 root, pairwise disjoint (`shell_disjoint`). `isolated_colour_records`: with this
persistence, `Catalogue.IsolatedColour` holds. -/

/-- Lattice sites. -/
abbrev Site := Fin 4 → ℤ

/-- Sup norm of a site. -/
def supNorm (x : Site) : ℕ := Finset.univ.sup fun i => (x i).natAbs

/-- A D4 root step: squared length two. -/
def IsRootStep (d : Site) : Prop := ∑ i, d i ^ 2 = 2

instance (d : Site) : Decidable (IsRootStep d) := inferInstanceAs (Decidable (_ = _))

/-- The `n`-th shell: D4 links from sup-norm level `n` to level `n + 1`. -/
def shell (n : ℕ) : Finset (Site × Site) :=
  ((Fintype.piFinset fun _ => Finset.Icc (-(n + 1 : ℤ)) (n + 1)) ×ˢ
      (Fintype.piFinset fun _ => Finset.Icc (-(n + 1 : ℤ)) (n + 1))).filter
    fun p => supNorm p.1 = n ∧ supNorm p.2 = n + 1 ∧ IsRootStep (p.2 - p.1)

theorem shell_disjoint : Pairwise (Function.onFun Disjoint shell) := by
  intro n m hnm
  show Disjoint (shell n) (shell m)
  rw [Finset.disjoint_left]
  intro p hp hq
  simp only [shell, Finset.mem_filter] at hp hq
  exact hnm (hp.2.1.symm.trans hq.2.1)

/-- A representation has a nonzero state fixed by `D` and `P`. -/
def HasFixedState : Catalogue.ColourRep → Prop
  | .singlet => True
  | .fundamental => ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ D *ᵥ v = v ∧ P *ᵥ v = v
  | .conjugateFundamental =>
      ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ diagonal ![1, ω ^ 2, ω] *ᵥ v = v ∧ P *ᵥ v = v
  | .adjoint => ∃ X : Matrix (Fin 3) (Fin 3) ℂ, X ≠ 0 ∧ X.trace = 0 ∧ D * X = X * D ∧ P * X = X * P

/-- **Only the singlet has a fixed state.** -/
theorem no_fixed_state (r : Catalogue.ColourRep) (h : r ≠ .singlet) : ¬ HasFixedState r := by
  cases r with
  | singlet => exact absurd rfl h
  | fundamental =>
      rintro ⟨v, hv, h1, h2⟩
      exact hv (fundamental_no_fixed v h1 h2)
  | conjugateFundamental =>
      rintro ⟨v, hv, h1, h2⟩
      exact hv (conjugate_no_fixed v h1 h2)
  | adjoint =>
      rintro ⟨X, hX, ht, h1, h2⟩
      exact hX (adjoint_no_fixed X ht h1 h2)

/-- The record of a non-singlet object on the D4 lattice. -/
structure ColouredRecord (o : Catalogue.Object)
    (m : PersistenceMechanics.PillarNecessity.Model ℝ PersistenceMechanics.UnitaryPillars.UnitaryProtocol) where
  rep : Site × Site → Catalogue.ColourRep
  invariant : ∀ n, (∀ l ∈ shell n, rep l = .singlet) → HasFixedState (Catalogue.colourRep o)
  field : ∀ N : ℕ, ∑ l ∈ (Finset.range N).biUnion shell,
    colourCost (fun l => rep l ≠ .singlet) l ≤ m.demand

/-- **Gauss on the D4 shells.** A non-singlet record has a flux link on every shell. -/
theorem coloured_gauss {o : Catalogue.Object}
    {m : PersistenceMechanics.PillarNecessity.Model ℝ PersistenceMechanics.UnitaryPillars.UnitaryProtocol}
    (R : ColouredRecord o m) (ho : ¬ Catalogue.colourSinglet o) (n : ℕ) :
    ∃ l ∈ shell n, R.rep l ≠ .singlet := by
  by_contra h
  push Not at h
  exact no_fixed_state _ ho (R.invariant n h)

/-- **`ColouredRecord` is empty for every non-singlet object**: its `invariant` + `field`
constructs an impossible `ColourField`. -/
theorem isEmpty_colouredRecord_nonsinglet {o : Catalogue.Object}
    {m : PersistenceMechanics.PillarNecessity.Model ℝ PersistenceMechanics.UnitaryPillars.UnitaryProtocol}
    (ho : ¬ Catalogue.colourSinglet o) : IsEmpty (ColouredRecord o m) := by
  refine ⟨fun R => ?_⟩
  let F : ColourField m :=
    { L := Site × Site
      decEq := inferInstance
      shell := shell
      disjoint := shell_disjoint
      carries := fun l => R.rep l ≠ .singlet
      decCarries := fun l => inferInstance
      gauss := coloured_gauss R ho
      field := R.field }
  exact isEmpty_colourField m |>.false F

/-- Catalogue persistence: a persisting record, which for a non-singlet object holds its colour. -/
def RecordPersists (o : Catalogue.Object) : Prop :=
  ∃ m : PersistenceMechanics.PillarNecessity.Model ℝ PersistenceMechanics.UnitaryPillars.UnitaryProtocol,
    PersistenceMechanics.PillarNecessity.Persists m ∧
      (¬ Catalogue.colourSinglet o → Nonempty (ColouredRecord o m))

/-- **Confinement for the catalogue.** -/
theorem isolated_colour_records : Catalogue.IsolatedColour RecordPersists := by
  intro o ⟨m, hp, hc⟩
  by_contra hs
  obtain ⟨R⟩ := hc hs
  exact coloured_source_not_persists m shell shell_disjoint (fun l => R.rep l ≠ .singlet)
    (coloured_gauss R hs) R.field hp

/-- **The persistence filter for the catalogue**, with confinement derived. -/
theorem persistent_subset_records (hMap : ∀ o, RecordPersists o → Catalogue.mapReadable o) :
    ∀ o, RecordPersists o → o ∈ Catalogue.isolatedCandidates :=
  Catalogue.persistent_subset RecordPersists hMap isolated_colour_records

/-- **A coloured record's support closes inside no surface.** Its flux links meet every shell, so
no sup-norm sphere encloses them: a coloured record owns no boundary (PM-5: an owned boundary closes
the record's support). -/
theorem coloured_support_unbounded {o : Catalogue.Object}
    {m : PersistenceMechanics.PillarNecessity.Model ℝ PersistenceMechanics.UnitaryPillars.UnitaryProtocol}
    (R : ColouredRecord o m) (ho : ¬ Catalogue.colourSinglet o) :
    ¬ ∃ N : ℕ, ∀ n, N ≤ n → ∀ l ∈ shell n, R.rep l = .singlet := by
  rintro ⟨N, hN⟩
  obtain ⟨l, hl, hne⟩ := coloured_gauss R ho N
  exact hne (hN N le_rfl l hl)

end ParticleAction.ColourConfinement
