import E8Constants.GaugeReadoutWeights

/-!
# Repairs of different length for different carriers

A repair is a whole number of events for each type of carrier. `target_iff`: which lengths give the weak
fraction `clockRatio`. This is arithmetic and selects no length. `common_repair_cannot_match`: one length for
all types never gives it. The lengths come from the gauge factors (`RootRepairRule`).
-/
noncomputable section
namespace E8Constants.TypedRepairWork
open Finset CarrierActions CarrierReadoutOrbits GaugeReadoutWeights RequirementTable
open E8Action E8Action.InterferenceReadout

structure Repairs where
  q : ℕ
  u : ℕ
  d : ℕ
  l : ℕ
  e : ℕ
  n : ℕ

def count (r : Repairs) : Ty → ℕ
  | .Q => r.q | .u => r.u | .d => r.d | .L => r.l | .e => r.e | .n => r.n

/-- Positive repair lengths for every gauge-active type; no lower bound is
inferred for the neutral right-sector channel, which has no direct gauge flag. -/
def Positive (r : Repairs) : Prop :=
  1 ≤ r.q ∧ 1 ≤ r.u ∧ 1 ≤ r.d ∧ 1 ≤ r.l ∧ 1 ≤ r.e

/-- Uniform basis preparation times the number of events per flagged repair.
This is an effective work intensity, not a normalized preparation probability. -/
def weights (r : Repairs) (t : Ty) : ℝ := (count r t : ℝ)/16

theorem weak_hyper_positive (r : Repairs) (hr : Positive r) :
    0 < weakIndex (weights r) ∧ 0 < hyperIndex (weights r) := by
  rcases hr with ⟨hq,hu,hd,hl,he⟩
  have hq' : (0 : ℝ)<r.q := by exact_mod_cast (by omega : 0<r.q)
  have hu' : (0 : ℝ)<r.u := by exact_mod_cast (by omega : 0<r.u)
  have hd' : (0 : ℝ)<r.d := by exact_mod_cast (by omega : 0<r.d)
  have hl' : (0 : ℝ)<r.l := by exact_mod_cast (by omega : 0<r.l)
  have he' : (0 : ℝ)<r.e := by exact_mod_cast (by omega : 0<r.e)
  constructor <;> simp only [weakIndex,hyperIndex,weights,count] <;> positivity

/-- The proposed mixing imposes a Diophantine condition on integer repairs;
it does not select these repairs from the substrate. -/
theorem target_iff (r : Repairs) (hr : Positive r) :
    mixing (weights r)=clockRatio ↔ 4*r.q=4*r.u+r.d+3*r.e := by
  obtain ⟨hw,hy⟩ := weak_hyper_positive r hr
  rw [target_mixing_iff _ hw hy]
  simp only [weights,count]
  constructor
  · intro h
    have he : 4*(r.q : ℝ)=4*r.u+r.d+3*r.e := by linarith
    exact_mod_cast he
  · intro h
    have he : 4*(r.q : ℝ)=4*r.u+r.d+3*r.e := by exact_mod_cast h
    linarith

/-- The lengths that `RootRepairRule` finds. -/
def weakWitness : Repairs := ⟨2,1,1,1,1,0⟩

/-- A common positive repair length cannot give the target mixing. -/
theorem common_repair_cannot_match (r : Repairs) (hr : Positive r)
    (hu : r.u=r.q) (hd : r.d=r.q) (he : r.e=r.q) :
    mixing (weights r) ≠ clockRatio := by
  intro ht
  have hc := (target_iff r hr).mp ht
  rcases hr with ⟨hq,_,_,_,_⟩
  omega

end E8Constants.TypedRepairWork
