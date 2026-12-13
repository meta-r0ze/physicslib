import ParticleSubstrate.ClockAlignment
import E8Substrate.Channels

/-!
# A clock-aligned pair of D4 sectors

`E8Substrate.Channels.sectorBasis` is the clock-aligned pair of orthogonal D4
sectors in E8. Its first four columns are the aligned spacetime D4 of
`ClockAlignment`; the last four are an internal D4, chosen from
`ClockAlignment.internalRoots`.

`alignedSectorBasis` writes the same placement from the base-13 codes
`a,b,c,beta,p,q,r,s`; `alignedSectorBasis_eq` certifies that the two writings
agree. The matrix identity `aligned_d4d4` records the block Gram matrix. The
spacetime block's slice roots are clock-silent (`sector0_slice_silent`) and the
internal block has no clock-silent root (`sector1_not_silent`).

The aligned placement is now the only one; the old unaligned coordinates are
gone from `Channels.sectorBasis`.
-/

namespace ParticleSubstrate.AlignedSectors

open ParticleSubstrate.ClockRing
open ParticleSubstrate.ClockAlignment
open E8Substrate

/-- First internal simple root. -/
def p : V := ofCode 407832223

/-- Internal central node. -/
def q : V := ofCode 407867557

/-- Third internal simple root. -/
def r : V := ofCode 407893921

/-- Fourth internal simple root. -/
def s : V := ofCode 407865529

theorem p_mem : p ∈ internalRoots := by decide +kernel
theorem q_mem : q ∈ internalRoots := by decide +kernel
theorem r_mem : r ∈ internalRoots := by decide +kernel
theorem s_mem : s ∈ internalRoots := by decide +kernel

theorem pair_p_q : E8Substrate.Lattices.pairing p q = -1 := by decide +kernel
theorem pair_q_r : E8Substrate.Lattices.pairing q r = -1 := by decide +kernel
theorem pair_q_s : E8Substrate.Lattices.pairing q s = -1 := by decide +kernel
theorem pair_p_r : E8Substrate.Lattices.pairing p r = 0 := by decide +kernel
theorem pair_p_s : E8Substrate.Lattices.pairing p s = 0 := by decide +kernel
theorem pair_r_s : E8Substrate.Lattices.pairing r s = 0 := by decide +kernel

/-- The eight aligned simple roots, first the spacetime D4 and then the
internal D4. -/
def alignedColumns : Fin 8 → V := ![a, b, c, beta, p, q, r, s]

/-- The clock-aligned placement. Its first four columns are `a,b,c,beta`; the
last four are the internal D4. -/
def alignedSectorBasis : Matrix (Fin 8) (Fin 8) ℤ :=
  fun i j => alignedColumns j i

/-- **The clock-aligned placement is the single substrate placement.**  The
explicit `Channels.sectorBasis` literal and the code-built `alignedSectorBasis`
agree. -/
theorem alignedSectorBasis_eq : alignedSectorBasis = Channels.sectorBasis := by
  decide +kernel

/-- **The aligned placement has the same D4 block Gram matrix.** -/
theorem aligned_d4d4 :
    alignedSectorBasis.transpose * Lattices.gram * alignedSectorBasis = Channels.d4d4 := by
  decide +kernel

/-- The first block is the spacetime D4 root set of `ClockAlignment`. -/
theorem a_mem_spacetime : a ∈ spacetimeRoots := by decide +kernel
theorem b_mem_spacetime : b ∈ spacetimeRoots := by decide +kernel
theorem c_mem_spacetime : c ∈ spacetimeRoots := by decide +kernel
theorem beta_mem_spacetime : beta ∈ spacetimeRoots := by decide +kernel

/-- **Sector 0's slice roots are clock-silent.** -/
theorem sector0_slice_silent (z : V) (hz : z ∈ spacetimeRoots)
    (hcu : E8Substrate.Lattices.pairing z ClockPlane.cu = 0) (hcv : E8Substrate.Lattices.pairing z ClockPlane.cv = 0) :
    clockReading z = 0 := by
  apply sliceRoots_silent
  rw [sliceRoots]
  exact List.mem_filter.mpr ⟨hz, by simp [hcu, hcv]⟩

/-- **Sector 1 has no clock-silent root.** -/
theorem sector1_not_silent : ∀ z ∈ internalRoots, clockReading z ≠ 0 :=
  internalRoots_not_silent


/-- Combined witness: the aligned D4 block Gram, the clock plane, silent
spacetime slice roots and clock-axis roots of reading `±1`. This stays in
`ParticleSubstrate` because `E8Substrate.Vacuum` cannot import downstream modules. -/
theorem aligned_sectors_clock_witness :
    alignedSectorBasis.transpose * Lattices.gram * alignedSectorBasis = Channels.d4d4 ∧
      (∀ z ∈ sliceRoots, E8Substrate.Lattices.pairing z ClockPlane.cu = 0 ∧ E8Substrate.Lattices.pairing z ClockPlane.cv = 0 ∧
        clockReading z = 0) ∧
      (∀ z ∈ clockAxisRoots, clockReading z = 1 ∨ clockReading z = -1) := by
  refine ⟨aligned_d4d4, ?_, ?_⟩
  · intro z hz
    have hz' := List.mem_filter.mp hz
    have hpair : E8Substrate.Lattices.pairing z ClockPlane.cu = 0 ∧ E8Substrate.Lattices.pairing z ClockPlane.cv = 0 :=
      of_decide_eq_true hz'.2
    exact ⟨hpair.1, hpair.2, sliceRoots_silent z hz⟩
  · decide +kernel

end ParticleSubstrate.AlignedSectors
