import PMKAutomaton.ScheduleClock
import PMKAutomaton.ClockSymmetryGenerators

/-!
# Sector carrier directions are not individual E8 lattice vectors

Channels counts minimal vectors in D4 dual classes. Each has norm one.
We embed each in the aligned rational E8 space and store four times its
coordinates in `fourVector`. No such norm-one direction is an integral E8
vector. A root needs a matching component in the other sector. Thus the
32-count is a count of sector directions, not 32 native E8 root events.

The six inner generators preserve all three classes. The glued generator
exchanges classes 1 and 3 in spacetime, and 1 and 2 internally, in the
Channels.d4Basis chart. Hence the unique unordered two-class choice stable
under Gplus selects {1,3} in spacetime and {1,2} internally. The clock
postulate does not label either class as input rather than output.
Central time reversal negates every direction and preserves every class.
The live/record sides are exchanged by a receiver reversal; they cannot be
identified equivariantly with two distinct classes under this reversal.
-/
noncomputable section
namespace PMKAutomaton.CarrierSlotGeometry
open Matrix PMSubstrate.Channels PMSubstrate.Lattices
open PMKAutomaton.ClockRing PMKAutomaton.ClockSymmetry

/-- Four times the aligned ambient coordinates of y/2 in one D4 factor.
This solves d4Basis * coefficients = y/2 before embedding the factor. -/
def fourVector (sector : Bool) (y : Fin 4 → ℤ) : V :=
  let offset := if sector then 4 else 0
  fun i =>
    2*y 0 * PMSubstrate.Channels.sectorBasis i ⟨offset,by cases sector <;> decide⟩ +
    2*(y 0+y 1) * PMSubstrate.Channels.sectorBasis i ⟨offset+1,by cases sector <;> decide⟩ +
    (y 0+y 1+y 2-y 3) * PMSubstrate.Channels.sectorBasis i ⟨offset+2,by cases sector <;> decide⟩ +
    (y 0+y 1+y 2+y 3) * PMSubstrate.Channels.sectorBasis i ⟨offset+3,by cases sector <;> decide⟩

def ambientDirection (sector : Bool) (y : Fin 4 → ℤ) : Fin 8 → ℚ :=
  fun i => (fourVector sector y i : ℚ)/4

def weights (sector : Bool) (c : Fin 3) : Finset V :=
  (Finset.univ.filter fun k : Fin 4 → Fin 5 =>
    glueClass (boxVec k) = c.val+1 ∧ norm4 (boxVec k) = 4).image
      (fun k => fourVector sector (boxVec k))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weight_counts : ∀ b c, (weights b c).card = 8 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weight_norms : ∀ b c, ∀ v ∈ weights b c, pairing v v = 16 := by decide +kernel

/-- Integral E8 has even norms; division by four cannot produce an E8 vector. -/
theorem no_integral_direction (b : Bool) (c : Fin 3) (v : V) (hv : v ∈ weights b c) :
    ¬ ∃ z : V, v = (4 : ℤ) • z := by
  rintro ⟨z,rfl⟩
  have hn := weight_norms b c _ hv
  have hscale : pairing ((4 : ℤ) • z) ((4 : ℤ) • z) = 16 * pairing z z := by
    rw [ClockTickWeights.pair_smul_left]
    unfold pairing
    rw [Matrix.mulVec_smul,dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  obtain ⟨k,hk⟩ := even_norm z
  rw [hscale,hk] at hn
  omega

/-- Norm in the rational extension of the existing E8 Gram model. -/
def rationalNorm (x : Fin 8 → ℚ) : ℚ :=
  ∑ i, ∑ j, x i * (PMSubstrate.Lattices.gram i j : ℚ) * x j

theorem rational_four_norm (v : V) :
    rationalNorm (fun i => (v i : ℚ)/4) = (pairing v v : ℚ)/16 := by
  simp [rationalNorm,pairing,dotProduct,mulVec,Fin.sum_univ_succ]
  ring

theorem ambient_norm_one (b : Bool) (c : Fin 3) (v : V) (hv : v ∈ weights b c) :
    rationalNorm (fun i => (v i : ℚ)/4) = 1 := by
  rw [rational_four_norm,weight_norms b c v hv]
  norm_num

theorem ambient_not_integral (b : Bool) (c : Fin 3) (v : V) (hv : v ∈ weights b c) :
    ¬ ∃ z : V, ∀ i, (v i : ℚ)/4 = (z i : ℚ) := by
  rintro ⟨z,hz⟩
  apply no_integral_direction b c v hv
  refine ⟨z,?_⟩
  funext i
  change v i = 4 * z i
  have hi := (div_eq_iff (show (4 : ℚ) ≠ 0 by norm_num)).mp (hz i)
  exact_mod_cast (by linarith : (v i : ℚ) = 4 * (z i : ℚ))

/-- Every completion is a FULL existing norm-two E8 root with this projection.
The factor four is the same rational-coordinate convention as fourVector. -/
def rootCompletions (sector : Bool) (v : V) : List V :=
  rootList.filter fun r =>
    (2 : ℤ) • (if sector then (2 : ℤ) • r - sectorProjection r else sectorProjection r) = v

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eight_root_completions : ∀ b c, ∀ v ∈ weights b c,
    (rootCompletions b v).length = 8 := by decide +kernel

/-- No input/output class is fixed here; this records every possible choice. -/
def selected (excludedS excludedI : Fin 3) : Finset V :=
  ((Finset.univ.erase excludedS).biUnion (weights false)) ∪
  ((Finset.univ.erase excludedI).biUnion (weights true))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem selected_count : ∀ a b, (selected a b).card = 32 := by decide +kernel

/-- Class indices here are zero-based: 0=vector, 1=spinor, 2=cospinor. -/
def classSwap (sector : Bool) : Equiv.Perm (Fin 3) :=
  if sector then Equiv.swap 0 1 else Equiv.swap 0 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem inner_generator_classes : ∀ (g : Fin 6) b c,
    (weights b c).image (generatorWeyl ⟨g.val,by omega⟩).val = weights b c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem glued_generator_classes : ∀ b c,
    (weights b c).image swapWeyl.val = weights b (classSwap b c) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem negation_classes : ∀ b c,
    (weights b c).image (fun v => -v) = weights b c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disjoint_classes : ∀ b c d, c ≠ d → Disjoint (weights b c) (weights b d) := by decide +kernel

/-- In the existing central time reversal input cannot become a DISTINCT
output class. This refutes a universal input/output-swap identification. -/
theorem reversal_does_not_exchange_classes (b : Bool) (c d : Fin 3) (hcd : c ≠ d) :
    (weights b c).image reversingWeyl.val ≠ weights b d := by
  have hr : (reversingWeyl.val : V → V) = fun v => -v := funext reversing_neg
  rw [hr,negation_classes]
  intro he
  have hd := disjoint_classes b c d hcd
  rw [he] at hd
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (weights b d).card by rw [weight_counts]; decide)
  exact Finset.disjoint_left.mp hd hv hv

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem generator_stable_selection : ∀ a b,
    (∀ g : Fin 7, (selected a b).image (generatorWeyl g).val = selected a b) ↔
      a = 1 ∧ b = 2 := by decide +kernel

def stableDirections : Finset V := selected 1 2

theorem stable_count : stableDirections.card = 32 := selected_count 1 2

theorem word_stable (word : List (Fin 7)) :
    stableDirections.image (wordElement word).val.val = stableDirections := by
  induction word with
  | nil => simp [wordElement]
  | cons g rest ih =>
    change stableDirections.image ((generatorWeyl g).val ∘ (wordElement rest).val.val) = _
    rw [← Finset.image_image,ih]
    exact (generator_stable_selection 1 2).mpr ⟨rfl,rfl⟩ g

theorem positive_stable (w : Gplus) :
    stableDirections.image w.val.val = stableDirections := by
  obtain ⟨word,rfl⟩ := positive_generators_exhaustive w
  exact word_stable word

/-- Exact selection under the full positive group, not just the generators. -/
theorem positive_selection_iff (a b : Fin 3) :
    (∀ w : Gplus, (selected a b).image w.val.val = selected a b) ↔ a = 1 ∧ b = 2 := by
  constructor
  · intro h
    exact (generator_stable_selection a b).mp (fun g => h (positiveGenerator g))
  · rintro ⟨rfl,rfl⟩; exact positive_stable

theorem line_stable (w : Gpm) :
    stableDirections.image w.val.val = stableDirections := by
  obtain ⟨b,word,hw⟩ := line_generators_exhaustive w
  rw [hw]
  cases b with
  | false => exact word_stable word
  | true =>
    change stableDirections.image (reversingWeyl.val ∘ (wordElement word).val.val) = _
    rw [← Finset.image_image,word_stable]
    have hr : (reversingWeyl.val : V → V) = fun v => -v := funext reversing_neg
    rw [hr]
    decide +kernel

/-- A numbering exists by cardinality; this does not select a physical order. -/
theorem slot_numbering_exists : Nonempty (Fin 32 ≃ {v // v ∈ stableDirections}) := by
  have hc : Fintype.card {v // v ∈ stableDirections} = 32 := by simpa using stable_count
  exact ⟨(Fintype.equivFinOfCardEq hc).symm⟩

/-- One nontrivial generator fixes BOTH clock-plane vectors, so fixes phase. -/
theorem silent_generator :
    (generatorWeyl 0).val PMSubstrate.ClockPlane.cu = PMSubstrate.ClockPlane.cu ∧
    (generatorWeyl 0).val PMSubstrate.ClockPlane.cv = PMSubstrate.ClockPlane.cv := by decide +kernel

theorem silent_generator_phase (z : V) :
    ClockSites.site ((generatorWeyl 0).val z) = ClockSites.site z := by
  apply congrArg toFin
  change clockReading (PMAction.SubstrateWeylRoots.reflectIn (generatorRootVectors 0) z) = _
  apply ClockTickWeights.clockReading_reflect
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem silent_generator_moves_slot :
    ∃ v ∈ stableDirections, (generatorWeyl 0).val v ≠ v := by decide +kernel

end PMKAutomaton.CarrierSlotGeometry
