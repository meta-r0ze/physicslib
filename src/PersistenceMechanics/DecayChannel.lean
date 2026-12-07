import PersistenceMechanics.Rates
import Mathlib.Tactic

/-!
# Six-pillar transition channel

A transition is a persisting object of its own: one channel per final cohort, one slot per pillar.

The fields mirror the six persistence pillars:

```
capacity, map, protocol, governor, toll, margin
```

`action` is the channel's accumulated operational cost/barrier, not a seventh
pillar.  The rate is

```
rate = β · toll · capacity · map · protocol · governor · margin · exp(−action).
```

What goes in each slot (one convention for every library):

| slot | meaning | examples |
| --- | --- | --- |
| `toll` | the price of one transition, `c0` (one by Closure) | `1`, a supplied `c0` |
| `capacity` | the final states available: phase space, open-mode fraction, workload | `m^5 f(r)/(192 pi^3)`, two-body phase space |
| `map` | the overlap of the conserved identity between parent and products | `|V|^2`, a decay constant squared, closure hindrance; `1` for a same-generation lepton current |
| `protocol` | the coupling that joins the two sectors at the vertex | `G_F^2` with the W propagator, alpha preformation |
| `governor` | a gate or restriction, at most one | `0`/`1` selection rule, `41/43` |
| `margin` | dressing and noise around the bare transition | the radiative factor, a yield weight |
| `action` | the barrier in the exponent (not a pillar) | Geiger barrier |

PM-4's crossing cost `D = c · K · f` (PM-4-InfoTransfer `2_ie_dynamics.tex`) is the same object:
`c` is the toll, the mismatch `K` is what `map` measures from the other side (a perfect identity
overlap is zero mismatch), and `f` is the rate. PM-4's three transition types (boundary leak,
capacity promotion, coordinate jump) are `InformationTransfer.TransferMode`.
-/

noncomputable section
namespace PersistenceMechanics.Decay

structure DecayChannel where
  capacity : ℝ
  map : ℝ
  protocol : ℝ
  governor : ℝ
  toll : ℝ
  margin : ℝ
  action : ℝ

def rate (β : ℝ) (c : DecayChannel) : ℝ :=
  β * c.toll * c.capacity * c.map * c.protocol * c.governor * c.margin *
    Real.exp (-c.action)

def lifetime (β : ℝ) (c : DecayChannel) (h : 0 < rate β c) : ℝ :=
  Rates.meanLife (rate β c) h

theorem rate_pos (β : ℝ) (c : DecayChannel)
    (hβ : 0 < β) (hcap : 0 < c.capacity) (hmap : 0 < c.map)
    (hpro : 0 < c.protocol) (hgov : 0 < c.governor)
    (htoll : 0 < c.toll) (hmar : 0 < c.margin) :
    0 < rate β c := by
  unfold rate
  positivity

theorem lifetime_pos (β : ℝ) (c : DecayChannel)
    (hβ : 0 < β) (hcap : 0 < c.capacity) (hmap : 0 < c.map)
    (hpro : 0 < c.protocol) (hgov : 0 < c.governor)
    (htoll : 0 < c.toll) (hmar : 0 < c.margin) :
    0 < lifetime β c (rate_pos β c hβ hcap hmap hpro hgov htoll hmar) :=
  Rates.meanLife_pos (rate_pos β c hβ hcap hmap hpro hgov htoll hmar)

def totalRate (β : ℝ) (channels : List DecayChannel) : ℝ :=
  Rates.parallelRate (channels.map (rate β))

def familyLifetime (β : ℝ) (channels : List DecayChannel)
    (h : 0 < totalRate β channels) : ℝ :=
  Rates.meanLife (totalRate β channels) h

/-- Physical lifetime from a tick duration and a per-tick rate. -/
def physicalLifetime (tick β : ℝ) (c : DecayChannel) (h : 0 < rate β c) : ℝ :=
  tick * lifetime β c h

theorem physicalLifetime_eq (tick β : ℝ) (c : DecayChannel) (h : 0 < rate β c) :
    physicalLifetime tick β c h = tick / rate β c := by
  simp [physicalLifetime, lifetime, Rates.meanLife, div_eq_mul_inv]

end PersistenceMechanics.Decay
