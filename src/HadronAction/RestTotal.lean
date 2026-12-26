import HadronAction.JointRoutine

/-!
# The total of a whole at rest

A whole keeps its total (`JointRoutine.Joint.kept`). For one total with a time part, the proton and the neutron do not have the same ticks (`tools/joint_routines.py`). So: which total does a nucleon at rest have?

A quark at rest is on its **rest packet**. This is the packet whose hops are all silent (`ParticleAction.MassHop.rest_packet_iff`), and it stays there with no ticks. Each light quark and lepton has exactly one (`rest_down`, `rest_up`, `rest_electron`, `rest_neutrino`):

| Part | Its rest packet along time |
| --- | --- |
| d, e | `+2` |
| u, ν | `−2` |

**So the total at rest is forced, and it is opposite for the two nucleons** (`nucleon_rest`): `−2` for the proton and `+2` for the neutron. These are mirror images (`JointRoutine.mirror`). So the proton and the neutron have the same ticks also for the total that each has at rest, and at rest this is none.
**No count of ticks pays the `σ/2` of the neutron.**

**What the total at rest is.** It is `−4` times the weak isospin of the parts, so it is no new label. The decay of the neutron keeps it (`decay_keeps`): `+2 = −2 + 2 + 2` for `n → p e ν̄`, where the antineutrino has the opposite packet.

The heavier quarks have no rest packet, so this says nothing for a whole with s.
-/

namespace HadronAction.RestTotal
open ParticleAction.MassHop ParticleAction.StrangeLine HadronAction.JointRoutine E8Constants.PacketGaugeActions E8Action.ClockRing E8Action.ClockAlignment

/-- The rest packets of a channel, by their place in spacetime. -/
def rests (g : Fin 3) (cL cR : Channels) : List (ℤ × ℤ × ℤ × ℤ) :=
  ((packets g cL).filter fun p => (branchesC g cL cR p).all fun r => clockReading r = 0).map at4

theorem rest_down : ∀ c : Fin 3, rests 1 (downL c) (downR c) = [(2, 0, 0, 0)] := by decide +kernel
theorem rest_up : ∀ c : Fin 3, rests 1 (upL c) (upR c) = [(-2, 0, 0, 0)] := by decide +kernel
theorem rest_electron : rests 1 (leptonL 1) (leptonR 1) = [(2, 0, 0, 0)] := by decide +kernel
theorem rest_neutrino : rests 1 (leptonL 0) (leptonR 0) = [(-2, 0, 0, 0)] := by decide +kernel

/-- **The total of a nucleon at rest has no choice**: `−2` along time for uud, and `+2` for udd. -/
theorem nucleon_rest {x y z : ℤ × ℤ × ℤ × ℤ} (hx : x ∈ rests 1 (upL 0) (upR 0)) (hz : z ∈ rests 1 (downL 2) (downR 2)) :
    (y ∈ rests 1 (upL 1) (upR 1) → x + y + z = (-2, 0, 0, 0)) ∧ (y ∈ rests 1 (downL 1) (downR 1) → x + y + z = (2, 0, 0, 0)) := by
  rw [rest_up, List.mem_singleton] at hx
  rw [rest_down, List.mem_singleton] at hz
  subst hx hz
  constructor <;> intro hy
  · rw [rest_up, List.mem_singleton] at hy
    subst hy; rfl
  · rw [rest_down, List.mem_singleton] at hy
    subst hy; rfl

/-- **The decay of a d keeps the total at rest**: d goes to u, an electron and an antineutrino. -/
theorem decay_keeps (c : Fin 3) {d u e ν : ℤ × ℤ × ℤ × ℤ} (hd : d ∈ rests 1 (downL c) (downR c)) (hu : u ∈ rests 1 (upL c) (upR c))
    (he : e ∈ rests 1 (leptonL 1) (leptonR 1)) (hν : ν ∈ rests 1 (leptonL 0) (leptonR 0)) : d = u + e - ν := by
  rw [rest_down, List.mem_singleton] at hd
  rw [rest_up, List.mem_singleton] at hu
  rw [rest_electron, List.mem_singleton] at he
  rw [rest_neutrino, List.mem_singleton] at hν
  subst hd hu he hν
  rfl

end HadronAction.RestTotal
