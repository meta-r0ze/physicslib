import ParticleSubstrate.ClockSymmetry
import ParticleSubstrate.AlignedRootWalk
import E8Action.D4Gauge

/-!
# The walk's clock axis is D₄ coordinate zero

The photon's time axis in `D4Dispersion` (coordinate `0`) is the walk's clock axis. One tick moves
the forward roots one step along it, so the tick is one lattice step in the time direction,
`τ = a` in the 3+1 split, up to the chart scale found here. The integer chart is twice an
orthonormal chart, so `chart r 0 / 2` is the coordinate and the scale is exactly `1`.
-/

noncomputable section
namespace ParticleSubstrate.ClockAxis
open ParticleSubstrate E8Substrate

/-- The D₄ coordinate vector obtained from the walk's integer chart, in `vec` encoding
(`D4Gauge.vec k i = k i - 1` recovers the `-1,0,1` coordinate). -/
def d4Root (r : E8Action.ClockRing.V) : Fin 4 → Fin 3 :=
  fun i => Fin.ofNat 3 ((ClockSymmetry.chart r (Fin.castLE (by omega) i) / 2 + 1).toNat)

/-- **The clock reading is coordinate zero of the integer chart**, modulo `43`. -/
theorem clock_is_coordinate_zero :
    ∀ r : AlignedRootWalk.Root,
      E8Action.ClockRing.clockReading r.val = ((ClockSymmetry.chart r.val 0 / 2 : ℤ) : ZMod 43) := by
  decide +kernel

/-- **The walk's 24 roots are exactly the D₄ roots.** The map `d4Root` is injective on the walk's
order and its image is `D4Gauge.roots`; forward, backward and silent roots go to `vec 0 = 1`, `-1`
and `0`. -/
theorem roots_match :
    (AlignedRootWalk.order.map (fun r => d4Root r.val)).Nodup ∧
    (AlignedRootWalk.order.map (fun r => d4Root r.val)).length = 24 ∧
    (AlignedRootWalk.order.map (fun r => d4Root r.val)).toFinset = E8Action.D4Gauge.roots ∧
    (∀ r ∈ AlignedRootWalk.order, E8Action.ClockRing.clockReading r.val = 1 →
      E8Action.D4Gauge.vec (d4Root r.val) 0 = 1) ∧
    (∀ r ∈ AlignedRootWalk.order, E8Action.ClockRing.clockReading r.val = -1 →
      E8Action.D4Gauge.vec (d4Root r.val) 0 = -1) ∧
    (∀ r ∈ AlignedRootWalk.order, E8Action.ClockRing.clockReading r.val = 0 →
      E8Action.D4Gauge.vec (d4Root r.val) 0 = 0) := by
  decide +kernel

end ParticleSubstrate.ClockAxis
