import ParticleSubstrate.ClockSymmetry
import ParticleSubstrate.SpinRootFamily
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
# Generation keys and the full clock plane

The keys are (0,1), (1,0), (1,1). ParticleAction's `TrialityWalk.key_index_table`
gives this order to `E8Substrate.Generation.key`. No downstream placement
is imported here. `ClockSymmetry.full_generation_image` already proves the
cu stabilizer's 1+2 split. Keeping the full clock reading removes its swap:
the silent-root counts at the three keys are 2, 8, 0. Thus the key orbits
split as 3 -> 1+2 -> 1+1+1. The first 3 is the unrestricted permutation
orbit of keys, not a claim about a new physical symmetry group.

Stabilizers below are subgroups of the actual Gplus, not just of its key
image. At the clock key the stabilizer is all Gplus; at either other key it
is the kernel of generationHom. In the full-reading subgroup every key is
fixed. This does not make its lattice action trivial. Fixing cu and cv
pointwise is a sufficient clock condition with the same key image.

Root clock histograms are natural discrete invariants. Their counts at
readings (+1,-1,0) are (7,7,2), (4,4,8), (4,4,0); even the silent count
separates all keys. Full-reading orbit sizes are all one and separate none.
The reordered keys (1,1), (0,1), (1,0) have silent counts 0,2,8 = 2*n^2
for n=0,1,2 (`silent_tier_square`). This suggests e, mu, tau ordering ONLY
as an observation: no particle/key identification is imposed. Their silent
root spans have rational ranks 0,1,4 (`silent_span_ranks`), so equating tier
with silent-span dimension fails at n=2 (`tier_not_silent_dimension`).
These data select no rate, occupied state or cost functional. In particular,
the existing normalized wall family permits zero rates and the identity
rest symbol at every key. This is a counterexample to a compulsory positive
crossing or phase workload at the other keys. A required visit once per
refresh, and a price for that
visit, need an execution premise; neither follows from the clock geometry.

This differs from retaining the lepton reference ray. ParticleAction
`TrialityWalk.reference_ray_fixes_generations` already treats that case.
Flavor `ExchangeConventions.reference_transport` and `exchanges_distinct`
keep its exchange distinct from the raw clock exchange. Flavor
`GenerationBreaking.stabilizer_of_fixed` concerns that reference, while
`GenerationLink` assumes its cost symmetry. `GenerationPersistence` proves
balance under bounded backlog, not positive traffic. None is re-derived here.
-/
noncomputable section
namespace ParticleSubstrate.GenerationClock
open E8Action.ClockRing E8Action.ClockAlignment ClockSymmetry

/- Existing nonzero discriminant keys, in ParticleAction's certified index order. -/

/-- cv is a zero-key vector, so fixing two independent glue classes is
not the reason that the full plane distinguishes the keys. -/
theorem plane_key_table : glueKey E8Substrate.ClockPlane.cu = (0,1) ∧
    glueKey E8Substrate.ClockPlane.cv = 0 ∧
    clockReading E8Substrate.ClockPlane.cu = 0 ∧
    clockReading E8Substrate.ClockPlane.cv = 0 := by
  exact ⟨cu_key, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Retain the full discriminant reading, not only the short root cu. -/
def readingGroup : Subgroup Gplus where
  carrier := {w | ∀ z, clockReading (w.val.val z) = clockReading z}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro w v hw hv z
    change clockReading (w.val.val (v.val.val z)) = _
    rw [hw, hv]
  inv_mem' := by
    intro w hw z
    simpa using (hw (w.val.val.symm z)).symm

/-- Pointwise stabilizer of cu and cv inside the existing Gplus. -/
def planeGroup : Subgroup Gplus where
  carrier := {w | w.val.val E8Substrate.ClockPlane.cv = E8Substrate.ClockPlane.cv}
  one_mem' := rfl
  mul_mem' := by
    intro w v hw hv
    change w.val.val (v.val.val _) = _
    rw [hv, hw]
  inv_mem' := by
    intro w hw
    exact (w.val.val.symm_apply_eq).2 hw.symm

private theorem weyl_pair (w : Weyl) (x y : V) :
    E8Substrate.Lattices.pairing (w.val x) (w.val y) =
      E8Substrate.Lattices.pairing x y := by
  have h := weyl_norm w (x+y)
  have symm (a b : V) : E8Substrate.Lattices.pairing a b =
      E8Substrate.Lattices.pairing b a := by
    simpa only [E8Substrate.Lattices.pairing, E8Substrate.Lattices.gram_symmetric]
      using Matrix.dotProduct_transpose_mulVec E8Substrate.Lattices.gram a b
  have right (a b c : V) : E8Substrate.Lattices.pairing a (b+c) =
      E8Substrate.Lattices.pairing a b + E8Substrate.Lattices.pairing a c := by
    rw [symm, pair_add_left, symm b a, symm c a]
  simp only [map_add, pair_add_left, right, weyl_norm] at h
  rw [symm y x, symm (w.val y) (w.val x)] at h
  omega

theorem plane_le_reading : planeGroup ≤ readingGroup := by
  intro w hw z
  have hu : w.val.val E8Substrate.ClockPlane.cu = E8Substrate.ClockPlane.cu := by
    rcases w.property.2 with h | ⟨h,_⟩
    · exact h
    · cases h
  have hv : w.val.val E8Substrate.ClockPlane.cv = E8Substrate.ClockPlane.cv := hw
  change clockReading (w.val.val z) = clockReading z
  have hpu := weyl_pair w.val z E8Substrate.ClockPlane.cu
  have hpv := weyl_pair w.val z E8Substrate.ClockPlane.cv
  rw [hu] at hpu
  rw [hv] at hpv
  simp only [clockReading, hpu, hpv]

/-- Root histogram of the existing mod-43 reading; no assigned weights. -/
def histogram (k : E8Substrate.Generation) (t : ZMod 43) : ℕ :=
  (rootList.toFinset.filter fun r => glueKey r = k.val ∧ clockReading r = t).card

private theorem histogram_eq_list (k : E8Substrate.Generation) (t : ZMod 43) :
    histogram k t = ((rootsOfKey k.val).filter fun r => clockReading r = t).length := by
  have hs : ((rootsOfKey k.val).filter fun r => clockReading r = t).toFinset =
      rootList.toFinset.filter (fun r => glueKey r = k.val ∧ clockReading r = t) := by
    ext r
    simp [rootsOfKey, and_comm]
  unfold histogram
  rw [← hs, List.toFinset_card_of_nodup]
  exact (rootList_nodup.filter _).filter _

theorem histogram_table : ∀ i : Fin 3,
    (histogram (E8Substrate.Generation.key i) 1, histogram (E8Substrate.Generation.key i) (-1), histogram (E8Substrate.Generation.key i) 0) =
      (![(7,7,2),(4,4,8),(4,4,0)] : Fin 3 → ℕ × ℕ × ℕ) i := by
  intro i
  fin_cases i <;> simp only [histogram_eq_list]
  · exact Prod.ext vectorRoots_counts.1 (Prod.ext vectorRoots_counts.2.1 vectorRoots_counts.2.2)
  · exact Prod.ext conjugateSpinorRoots_counts.1
      (Prod.ext conjugateSpinorRoots_counts.2.1 conjugateSpinorRoots_counts.2.2)
  · exact Prod.ext spinorRoots_counts.1 (Prod.ext spinorRoots_counts.2.1 spinorRoots_counts.2.2)

theorem silent_table (i : Fin 3) : histogram (E8Substrate.Generation.key i) 0 = (![2,8,0] : Fin 3 → ℕ) i := by
  fin_cases i <;> rw [histogram_eq_list]
  · exact vectorRoots_counts.2.2
  · exact conjugateSpinorRoots_counts.2.2
  · exact spinorRoots_counts.2.2

theorem silent_separates : Function.Injective (fun k : E8Substrate.Generation => histogram k 0) := by
  have cases_key : ∀ k : E8Substrate.Generation, k = E8Substrate.Generation.key 0 ∨ k = E8Substrate.Generation.key 1 ∨ k = E8Substrate.Generation.key 2 := by decide +kernel
  intro k l h
  rcases cases_key k with rfl | rfl | rfl <;>
    rcases cases_key l with rfl | rfl | rfl <;>
      first | rfl | simp [silent_table] at h

/-- Every representative of a full-reading symmetry preserves each histogram. -/
theorem histogram_preserved (w : Gplus) (hw : w ∈ readingGroup)
    (k : E8Substrate.Generation) (t : ZMod 43) :
    histogram (generationAction w k) t = histogram k t := by
  let s := rootList.toFinset.filter fun r => glueKey r = k.val ∧ clockReading r = t
  have image : s.image w.val.val =
      rootList.toFinset.filter (fun r =>
        glueKey r = (generationAction w k).val ∧ clockReading r = t) := by
    ext r
    dsimp only [s]
    simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨z, ⟨hz, hk, ht⟩, rfl⟩
      refine ⟨weyl_root w.val z hz, ?_, (hw z).trans ht⟩
      change glueKey (w.val.val z) = keyAction w.val k.val
      rw [← keyAction_descent w.val w.property.1, hk]
    · rintro ⟨hr, hk, ht⟩
      refine ⟨w.val.val.symm r, ⟨?_, ?_, ?_⟩, w.val.val.apply_symm_apply r⟩
      · exact weyl_root w.val⁻¹ r hr
      · apply (keyEquiv w).injective
        change keyAction w.val (glueKey (w.val.val.symm r)) = keyAction w.val k.val
        rw [keyAction_descent w.val w.property.1, w.val.val.apply_symm_apply]
        exact hk
      · have hread := hw (w.val.val.symm r)
        rw [w.val.val.apply_symm_apply] at hread
        exact hread.symm.trans ht
  unfold histogram
  rw [← image, Finset.card_image_of_injective _ w.val.val.injective]

/-- Unlike the displayed-swap check, this excludes ALL key swaps in the subgroup. -/
theorem reading_fixes_keys (w : Gplus) (hw : w ∈ readingGroup) : generationAction w = 1 := by
  apply Equiv.ext
  intro k
  exact silent_separates (histogram_preserved w hw k 0)

theorem plane_fixes_keys (w : Gplus) (hw : w ∈ planeGroup) : generationAction w = 1 :=
  reading_fixes_keys w (plane_le_reading hw)

/-- Exact stabilizer in Gplus, including the kernel of its key action. -/
def keyStabilizer (k : E8Substrate.Generation) : Subgroup Gplus :=
  (MulAction.stabilizer (Equiv.Perm E8Substrate.Generation) k).comap (generationHom false)

theorem stabilizer_clock : keyStabilizer (E8Substrate.Generation.key 0) = ⊤ := by
  ext w
  exact ⟨fun _ => trivial, fun _ => fixes_clock_key w⟩

theorem stabilizer_other : ∀ i : Fin 3, i ≠ 0 →
    keyStabilizer (E8Substrate.Generation.key i) = (generationHom false).ker := by
  intro i hi
  ext w
  change generationAction w (E8Substrate.Generation.key i) = E8Substrate.Generation.key i ↔ generationAction w = 1
  constructor
  · intro h
    rcases generation_image_upper_bound w with h' | h'
    · exact h'
    · rw [h'] at h
      have hn : ∀ j : Fin 3, j ≠ 0 → spinorSwap (E8Substrate.Generation.key j) ≠ E8Substrate.Generation.key j := by decide +kernel
      exact False.elim (hn i hi h)
  · intro h
    rw [h]
    rfl

/-- In either full-clock subgroup every key stabilizer is the whole subgroup. -/
theorem reading_stabilizer (k : E8Substrate.Generation) :
    (keyStabilizer k).comap readingGroup.subtype = ⊤ := by
  ext w
  change generationAction w.val k = k ↔ True
  rw [reading_fixes_keys w.val w.property]
  simp

theorem plane_stabilizer (k : E8Substrate.Generation) :
    (keyStabilizer k).comap planeGroup.subtype = ⊤ := by
  ext w
  change generationAction w.val k = k ↔ True
  rw [plane_fixes_keys w.val w.property]
  simp

/-- Exact raw orbit criterion; reuse the existing exhaustive generation image. -/
theorem raw_orbit (k l : E8Substrate.Generation) :
    (∃ w : Gplus, generationAction w k = l) ↔ l = k ∨ l = spinorSwap k := by
  constructor
  · rintro ⟨w,h⟩
    rcases generation_image_upper_bound w with hw | hw <;> rw [hw] at h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact ⟨1, (Equiv.congr_fun (generationAction_one false) k).trans h.symm⟩
    · exact ⟨swapElement false, (Equiv.congr_fun (swap_generation_check false) k).trans h.symm⟩

/-- The finite orbit supplied by the exact raw orbit criterion. -/
def rawKeyOrbit (k : E8Substrate.Generation) : Finset E8Substrate.Generation := {k, spinorSwap k}

theorem rawKeyOrbit_exact (k l : E8Substrate.Generation) :
    l ∈ rawKeyOrbit k ↔ ∃ w : Gplus, generationAction w k = l := by
  simp only [rawKeyOrbit, Finset.mem_insert, Finset.mem_singleton, raw_orbit]

theorem raw_orbit_sizes : ∀ i : Fin 3,
    (rawKeyOrbit (E8Substrate.Generation.key i)).card = (![1,2,2] : Fin 3 → ℕ) i := by decide +kernel

theorem full_reading_orbit (k l : E8Substrate.Generation) :
    (∃ w : readingGroup, generationAction w.val k = l) ↔ k = l := by
  constructor
  · rintro ⟨w,h⟩
    simpa [reading_fixes_keys w.val w.property] using h
  · rintro rfl
    exact ⟨1, Equiv.congr_fun (generationAction_one false) k⟩

/-- Unrestricted key relabellings, cu stabilizer, full-reading stabilizer. -/
theorem breaking_chain :
    (∀ k l : E8Substrate.Generation, ∃ p : Equiv.Perm E8Substrate.Generation, p k = l) ∧
    (∀ i j : Fin 3, (∃ w : Gplus, generationAction w (E8Substrate.Generation.key i) = E8Substrate.Generation.key j) ↔
      i = j ∨ (i ≠ 0 ∧ j ≠ 0)) ∧
    (∀ i j : Fin 3, (∃ w : readingGroup, generationAction w.val (E8Substrate.Generation.key i) = E8Substrate.Generation.key j) ↔ i = j) := by
  refine ⟨fun k l => ⟨Equiv.swap k l, Equiv.swap_apply_left k l⟩, ?_, ?_⟩
  · intro i j
    rw [raw_orbit]
    revert i j
    decide +kernel
  · intro i j
    rw [full_reading_orbit]
    revert i j
    decide +kernel

/-- All full-reading orbits are singletons. This invariant separates no keys. -/
theorem full_reading_orbit_size (k : E8Substrate.Generation) :
    (Finset.univ.filter fun l : E8Substrate.Generation => k = l).card = 1 := by
  have h : (Finset.univ.filter fun l : E8Substrate.Generation => k = l) = {k} := by
    ext l
    simp [eq_comm]
  rw [h]
  rfl

/-- Actual admitted zero-rate symbol, for every key and time. The geometry
selects no positive crossing workload; this supplies no re-sync cost law.
The identity returns after a refresh as well as after a single tick. -/
theorem zero_rate_at_every_key (k : E8Substrate.Generation) (t : ℝ) :
    glueKey (keyRepresentative k.val) = k.val ∧
    SpinRootFamily.symbol SpinRootFamily.wallFamily (fun _ => 1) (by simp)
      (fun _ => 0) (fun _ => 1) t = 1 :=
  ⟨representative_key k.val, SpinRootFamily.wall_zero_rates _ _ t⟩

/-- Zero total crossing angle and exact refresh return in the same family.
No nonzero-key exclusion or positive workload is supplied by the geometry. -/
theorem zero_rate_refresh (k : E8Substrate.Generation) (t : ℝ) :
    glueKey (keyRepresentative k.val) = k.val ∧
    (AlignedRootWalk.order.map (fun _ => (0 : ℝ))).sum = 0 ∧
    (SpinRootFamily.symbol SpinRootFamily.wallFamily (fun _ => 1) (by simp)
      (fun _ => 0) (fun _ => 1) t) ^ 43 = 1 := by
  refine ⟨representative_key k.val, ?_, ?_⟩
  · simp
  · rw [SpinRootFamily.wall_zero_rates, one_pow]

/-- The zero case holds at cu, but is not exclusive to cu. -/
theorem zero_case_not_exclusive :
    (∀ t : ℝ, SpinRootFamily.symbol SpinRootFamily.wallFamily (fun _ => 1) (by simp)
      (fun _ => 0) (fun _ => 1) t = 1) ∧
    E8Substrate.Generation.key 1 ≠ E8Substrate.Generation.key 0 ∧ E8Substrate.Generation.key 2 ≠ E8Substrate.Generation.key 0 := by
  exact ⟨fun t => (zero_rate_at_every_key (E8Substrate.Generation.key 0) t).2, by decide, by decide⟩

end ParticleSubstrate.GenerationClock

noncomputable section
namespace ParticleSubstrate.GenerationClock
open E8Action.ClockRing E8Action.ClockAlignment ClockSymmetry

/-- Suggested tier order only: it is not a particle/key identification. -/
def tierKey (n : Fin 3) : E8Substrate.Generation := E8Substrate.Generation.key (n-1)

theorem tier_key_table :
 (tierKey 0).val=(1,1) ∧ (tierKey 1).val=(0,1) ∧ (tierKey 2).val=(1,0) := by
 decide +kernel

theorem silent_tier_square (n : Fin 3) : histogram (tierKey n) 0=2*n.val^2 := by
 fin_cases n <;> simp [tierKey,silent_table]

/-- The actual silent roots; rank is taken over Q in the lattice coordinate space. -/
def silentVectors (k : E8Substrate.Generation) : List (Fin 8 → ℚ) :=
 ((rootList.filter fun r => glueKey r=k.val ∧ clockReading r=0).map fun r i => (r i : ℚ))

def silentSpan (k : E8Substrate.Generation) : Submodule ℚ (Fin 8 → ℚ) :=
 Submodule.span ℚ {v | v ∈ silentVectors k}

def silentBasisFour (i : Fin 4) : Fin 8 → ℚ :=
 fun j => (ofCode ((![334225949,339885434,402633951,407460760] : Fin 4 → ℕ) i) j : ℚ)

def silentBasisOne (_ : Fin 1) : Fin 8 → ℚ := fun j => (ofCode 407865361 j : ℚ)

private theorem silent_vectors_table :
 silentVectors (tierKey 0)=[] ∧
 silentVectors (tierKey 1)=[-silentBasisOne 0,silentBasisOne 0] ∧
 (silentVectors (tierKey 2)).toFinset=
   ((List.ofFn silentBasisFour) ++ (List.ofFn fun i => -silentBasisFour i)).toFinset := by
 decide +kernel

private theorem span_signed {V : Type*} [AddCommGroup V] [Module ℚ V]
    (l : List V) :
    Submodule.span ℚ {v | v ∈ l ++ l.map Neg.neg} = Submodule.span ℚ {v | v ∈ l} := by
 apply le_antisymm
 · apply Submodule.span_le.2
   intro v hv
   simp only [List.mem_append,List.mem_map,Set.mem_ofPred_eq] at hv
   rcases hv with hv | ⟨u,hu,rfl⟩
   · exact Submodule.subset_span hv
   · exact Submodule.neg_mem _ (Submodule.subset_span hu)
 · exact Submodule.span_mono (by intro v hv; exact List.mem_append_left _ hv)

private def fourProjection : (Fin 8 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) where
 toFun v := fun i => v ((![0,1,6,7] : Fin 4 → Fin 8) i)
 map_add' := by intros; rfl
 map_smul' := by intros; rfl

private theorem four_independent : LinearIndependent ℚ silentBasisFour := by
 apply LinearIndependent.of_comp fourProjection
 apply Matrix.linearIndependent_rows_of_det_ne_zero
 decide +kernel

private theorem one_independent : LinearIndependent ℚ silentBasisOne := by
 apply linearIndependent_unique_iff.2
 intro h
 have := congrFun h 0
 norm_num [silentBasisOne,ofCode] at this

theorem silent_span_ranks :
 Module.finrank ℚ (silentSpan (tierKey 0))=0 ∧
 Module.finrank ℚ (silentSpan (tierKey 1))=1 ∧
 Module.finrank ℚ (silentSpan (tierKey 2))=4 := by
 have h0 := silent_vectors_table.1
 have h1 := silent_vectors_table.2.1
 have h2 := silent_vectors_table.2.2
 have e0 : silentSpan (tierKey 0)=⊥ := by simp [silentSpan,h0]
 have e1 : silentSpan (tierKey 1)=Submodule.span ℚ (Set.range silentBasisOne) := by
   apply le_antisymm
   · apply Submodule.span_le.2
     intro v hv
     change v ∈ silentVectors (tierKey 1) at hv
     rw [h1] at hv
     simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
     rcases hv with rfl | rfl
     · exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_range_self 0))
     · exact Submodule.subset_span (Set.mem_range_self 0)
   · apply Submodule.span_mono
     rintro v ⟨i,rfl⟩
     fin_cases i
     simp [h1]
 have e2 : silentSpan (tierKey 2)=Submodule.span ℚ (Set.range silentBasisFour) := by
   have sets : {v | v ∈ silentVectors (tierKey 2)} =
       {v | v ∈ (List.ofFn silentBasisFour) ++ (List.ofFn fun i => -silentBasisFour i)} := by
     ext v
     simpa only [List.mem_toFinset,Set.mem_ofPred_eq] using iff_of_eq (congrArg (fun s => v∈s) h2)
   rw [silentSpan,sets]
   have lists : (List.ofFn fun i => -silentBasisFour i)=(List.ofFn silentBasisFour).map Neg.neg := by
     simp
   rw [lists,span_signed]
   congr 1
   ext v
   simp only [List.mem_ofFn,Set.mem_ofPred_eq,Set.mem_range]
 rw [e0,e1,e2,finrank_span_eq_card one_independent,finrank_span_eq_card four_independent]
 simp

/-- The proposed tier n=2 has rank four, not two. No tier=span-dimension law. -/
theorem tier_not_silent_dimension : Module.finrank ℚ (silentSpan (tierKey 2))≠2 := by
 rw [silent_span_ranks.2.2]
 decide +kernel

end ParticleSubstrate.GenerationClock
