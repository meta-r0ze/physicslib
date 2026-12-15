import ParticleSubstrate.AlignedRootWalk
import E8Action.AlignedRestPhase
import E8Substrate.OccupancyCost
import E8Substrate.E8Values
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Additive phase capacity and the number of lines

One ledger event is defined as one radian of rest phase per refresh of
Delta ticks. In that convention, the maximum principal phase of one line
is capacityTerm baseline = pi*Delta events. This is an aliasing bound and
an attained maximum of the phase reading, not a selected physical state.
A classical trajectory reversal is not identified with one such phase unit.

The line-count theorem assumes independent lines whose real rest phases add
to the sector phase m. For lines that do not interact this is a theorem:
under the Kronecker sum of their Hamiltonians the product mode's eigenvalue
is the sum (`independent_lines_add`); interaction is the binding, priced as
the interface overhead. Each line's per-tick principal phase is at most pi, so
n lines have total at most n*pi*Delta and n >= ceil(m/(pi*Delta)).
No occupied line count, tensor factorization or physical phase branch is
selected by this arithmetic.

The geometric counts below use the existing root lists. A geometric root
line is the antipodal pair {r,-r}; it is not proved to be an independent
phase-carrying line. The 6/6/12 root orbits are oriented update directions,
not three generation populations. Every aligned root update has zero glue
key and the same counts are available at every generation key. ParticleAction channel
and restricted generation-orbit counts are downstream facts cited in the
ParticleSubstrate overview; they cannot be imported into this earlier library.
-/
noncomputable section
namespace ParticleSubstrate.LineCount
open Matrix E8Action E8Substrate E8Substrate.E8Values E8Action.ClockRing E8Action.ClockAlignment

private theorem capacity_pos : 0 < capacityTerm baseline := by
  norm_num [capacityTerm,baseline]
  exact Real.pi_pos

/-- The maximum line reading, expressed in the defined one-event phase unit.
The witness -1 is unit modulus and has principal phase pi at every tick. -/
theorem line_maximum_in_events :
    IsGreatest {p : ℝ | ∃ z : ℂ, z*star z=1 ∧
      p = 43*AlignedRestPhase.eigenphase z / OccupancyCost.cost {events := 1}}
      (capacityTerm baseline) := by
  constructor
  · refine ⟨-1,by norm_num,?_⟩
    rw [OccupancyCost.cost_oneEvent]
    simp [AlignedRestPhase.eigenphase,capacityTerm]
    ring
  · rintro p ⟨z,_,rfl⟩
    rw [OccupancyCost.cost_oneEvent,div_one]
    exact AlignedRestPhase.line_phase_bound z

/-- Independent-line additivity is the equality hadd. Its physical admission is not derived.
The bound holds for any real m; no extra positivity or saturation assumption is needed. -/
theorem additive_line_count (n : ℕ) (m : ℝ) (phase : Fin n → ℝ)
    (hline : ∀ i, phase i ≤ capacityTerm baseline)
    (hadd : m = ∑ i, phase i) :
    ⌈m / capacityTerm baseline⌉₊ ≤ n := by
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ capacity_pos).mpr
  rw [hadd]
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hline i)
  simpa using h

/-- The existing per-tick aliasing bound also permits tick-dependent line phases. -/
theorem refresh_phase_le (z : Fin Delta → ℂ) :
    (∑ t, AlignedRestPhase.eigenphase (z t)) ≤ capacityTerm baseline := by
  have hpoint (t : Fin Delta) : AlignedRestPhase.eigenphase (z t) ≤ Real.pi := by
    have h := AlignedRestPhase.line_phase_bound (z t)
    change 43*AlignedRestPhase.eigenphase (z t) ≤ Real.pi*43 at h
    linarith
  have h := Finset.sum_le_sum (fun t (_ : t ∈ (Finset.univ : Finset (Fin Delta))) => hpoint t)
  simpa [capacityTerm,baseline,Delta_eq,mul_comm] using h

/-- n independent lines, Delta ticks per refresh, and additive real sector phase m. -/
theorem sector_needs_lines (n : ℕ) (m : ℝ) (z : Fin n → Fin Delta → ℂ)
    (hadd : m = ∑ i, ∑ t, AlignedRestPhase.eigenphase (z i t)) :
    ⌈m / (Real.pi*(Delta : ℝ))⌉₊ ≤ n := by
  have h := additive_line_count n m (fun i => ∑ t, AlignedRestPhase.eigenphase (z i t))
    (fun i => refresh_phase_le (z i)) hadd
  simpa [capacityTerm,baseline,Delta_eq] using h

/-- Stationary line eigenvalues are the constant-per-tick special case. -/
theorem stationary_sector_needs_lines (n : ℕ) (m : ℝ) (z : Fin n → ℂ)
    (hadd : m = ∑ i, 43*AlignedRestPhase.eigenphase (z i)) :
    ⌈m / (Real.pi*(Delta : ℝ))⌉₊ ≤ n := by
  have h := additive_line_count n m (fun i => 43*AlignedRestPhase.eigenphase (z i))
    (fun i => AlignedRestPhase.line_phase_bound (z i)) hadd
  simpa [capacityTerm,baseline,Delta_eq] using h

/-- Every oriented aligned spacetime update preserves every glue key. -/
theorem root_zero_key (r : AlignedRootWalk.Root) : glueKey r.val = 0 := by
  have h : spacetimeProp r.val := of_decide_eq_true
    (List.mem_filter.mp (List.mem_toFinset.mp r.property)).2
  exact h.1

theorem update_preserves_key (k : E8Substrate.Glue) (r : AlignedRootWalk.Root) :
    k+glueKey r.val=k := by rw [root_zero_key,add_zero]

/-- The same 6/6/12 oriented update counts at every key, not 6/6/12 generations. -/
theorem root_counts_at_key (k : E8Substrate.Glue) (i : Fin 3) :
    (Finset.univ.filter fun r : AlignedRootWalk.Root =>
      k+glueKey r.val=k ∧ AlignedRootWalk.rootKind r=i).card = (![6,6,12] : Fin 3 → ℕ) i := by
  simpa only [update_preserves_key,true_and] using AlignedRootWalk.root_kind_counts i

/-- Geometric unoriented directions only. No independent phase-line admission is asserted. -/
def geometricLines (rs : List V) : Finset (Finset V) := rs.toFinset.image fun r => {r,-r}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Antipodal pairing of the existing two D4 root lists. -/
theorem d4_root_lines :
    (geometricLines spacetimeRoots).card=12 ∧
    (geometricLines internalRoots).card=12 ∧
    (geometricLines clockAxisRoots).card=6 ∧
    (geometricLines sliceRoots).card=6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Raw root addresses per glue key, including the two D4 sectors at key zero. -/
theorem roots_per_key :
    (rootsOfKey (0,0)).length=48 ∧ (rootsOfKey (0,1)).length=64 ∧
    (rootsOfKey (1,0)).length=64 ∧ (rootsOfKey (1,1)).length=64 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Raw antipodal root-line counts, not an occupied line count for a particle. -/
theorem geometric_lines_per_key :
    (geometricLines (rootsOfKey (0,0))).card=24 ∧
    (geometricLines (rootsOfKey (0,1))).card=32 ∧
    (geometricLines (rootsOfKey (1,0))).card=32 ∧
    (geometricLines (rootsOfKey (1,1))).card=32 := by
  decide +kernel

/-- Conditional unit fork. If a heavy/electron ratio exceeds one-line
capacity, independent additive lines require either an electron below one
event or at least two lines. This does not force unit calibration in the
multi-line branch, nor exhaust other changes to the physical model. -/
theorem event_unit_fork (n : ℕ) (electron ratio : ℝ) (phase : Fin n → ℝ)
 (_he : 0<electron) (hr : capacityTerm baseline<ratio)
 (hline : ∀ i,phase i≤capacityTerm baseline)
 (hadd : ratio*electron=∑ i,phase i) : electron<1 ∨ 2≤n := by
 by_cases hu : electron<1
 · exact Or.inl hu
 · right
   have heu : 1≤electron := le_of_not_gt hu
   have hsum : ratio*electron≤(n:ℝ)*capacityTerm baseline := by
    rw [hadd]
    simpa using Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => hline i)
   have hp := capacity_pos
   have hrp : 0<ratio := lt_trans hp hr
   have hmul : ratio≤ratio*electron := by nlinarith
   by_contra hn
   have hn1 : n≤1 := by omega
   have hnr : (n:ℝ)≤1 := by exact_mod_cast hn1
   nlinarith

/-- F2: with the electron fixed to one event, heavy states need the existing
ceiling line count, and a mass above capacity requires at least two lines. -/
theorem electron_unit_line_count (n : ℕ) (m : ℝ) (phase : Fin n → ℝ)
 (hm : capacityTerm baseline<m) (hline : ∀ i,phase i≤capacityTerm baseline)
 (hadd : m=∑ i,phase i) : ⌈m/capacityTerm baseline⌉₊≤n ∧ 2≤n := by
 refine ⟨additive_line_count n m phase hline hadd,?_⟩
 have h := event_unit_fork n 1 m phase (by norm_num) hm hline (by simpa using hadd)
 simpa using h

/-! ### Additivity from independent lines

`hadd` above is an input there. It holds for lines that do not interact: two such lines run under
the Kronecker sum of their Hamiltonians (each acts on its own factor), and on the product of their
modes the eigenvalue is the sum (`independent_lines_add`). The phase per tick is the eigenvalue
times the tick (`E8Action.Execution.ModeRecord.modeUpdate_mode`), so the phases add. Interaction
between the lines is the binding, priced separately as the interface overhead
(`PersistenceMechanics.Execution.CompositeExecution`). -/

open scoped Kronecker in
private theorem kron_action {X Y : Type*} [Fintype X] [Fintype Y]
    (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) (ψ : X → ℂ) (χ : Y → ℂ) :
    (A ⊗ₖ B) *ᵥ (fun p : X × Y => ψ p.1 * χ p.2) = fun p => (A *ᵥ ψ) p.1 * (B *ᵥ χ) p.2 := by
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

open scoped Kronecker in
/-- **Independent lines add their energies.** -/
theorem independent_lines_add {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (H₁ : Matrix X X ℂ) (H₂ : Matrix Y Y ℂ) (v : X → ℂ) (w : Y → ℂ) (E₁ E₂ : ℂ)
    (h₁ : H₁ *ᵥ v = E₁ • v) (h₂ : H₂ *ᵥ w = E₂ • w) :
    (H₁ ⊗ₖ (1 : Matrix Y Y ℂ) + (1 : Matrix X X ℂ) ⊗ₖ H₂) *ᵥ (fun p : X × Y => v p.1 * w p.2) =
      (E₁ + E₂) • (fun p : X × Y => v p.1 * w p.2) := by
  rw [Matrix.add_mulVec, kron_action, kron_action, h₁, h₂, Matrix.one_mulVec, Matrix.one_mulVec]
  ext p
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end ParticleSubstrate.LineCount
