import PMKAutomaton.JointInvariants

/-!
# A conserved turn-cycle account for the always-reversing marker rules

The Boolean observable counts reversals at singly occupied sites. It assigns
zero to double occupancy, as in the fixed-payload pass collision routing.
For kind four the port field returns after two ticks, irrespective of markers.
The two-step average of that observable is therefore a conserved additive
radius-one account. On one packet its value is Delta, not one.

This is an explicit turn-related invariant. It is not a selected physical
energy and does not identify either hidden double-occupancy routing with E8.
The exchange routing instead turns both occupied packets, whose local turn
count in this always-reversing rule is packet number.
-/
noncomputable section
namespace PMKAutomaton.TurnActivityInvariant
open PMKAutomaton.AutonomousRing

def singletonFlag (p : Bool × Bool) : ℕ := if p.1 ≠ p.2 then 1 else 0

def activity (n : ℕ) (s : State n) : ℕ := ∑ x, singletonFlag (s x).1

theorem reverse_ports : ∀ (b : Bool) (s : Site), (explicitRule 4 b s).1 = (s.1.2,s.1.1) := by
  decide +kernel

theorem tick_ports (n : ℕ) (b : Bool) (s : State n) (x : Fin n) :
    (tick n (explicitRule 4 b) s x).1 =
      ((s ((finRotate n).symm x)).1.2,(s (finRotate n x)).1.1) := by
  change ((explicitRule 4 b (s ((finRotate n).symm x))).1.1,
    (explicitRule 4 b (s (finRotate n x))).1.2) = _
  rw [reverse_ports,reverse_ports]

theorem port_period_two (n : ℕ) (b : Bool) (s : State n) (x : Fin n) :
    (tick n (explicitRule 4 b) (tick n (explicitRule 4 b) s) x).1 = (s x).1 := by
  rw [tick_ports,tick_ports,tick_ports]
  simp only [Equiv.symm_apply_apply,Equiv.apply_symm_apply,Prod.eta]

theorem activity_period_two (n : ℕ) (b : Bool) (s : State n) :
    activity n (tick n (explicitRule 4 b) (tick n (explicitRule 4 b) s)) = activity n s := by
  unfold activity
  apply Finset.sum_congr rfl
  intro x _
  rw [port_period_two]

/-- The per-period cycle average, a diagnostic conserved account. -/
def turnCycleAverage (n : ℕ) (b : Bool) (s : State n) : ℚ :=
  (PMSubstrate.E8Values.Delta : ℚ)/2 *
    ((activity n s : ℚ)+(activity n (tick n (explicitRule 4 b) s) : ℚ))

theorem turn_cycle_conserved (n : ℕ) (b : Bool) (s : State n) :
    turnCycleAverage n b (tick n (explicitRule 4 b) s) = turnCycleAverage n b s := by
  unfold turnCycleAverage
  rw [activity_period_two]
  ring

/-- This formula exhibits the radius-one density directly. -/
theorem local_density (n : ℕ) (b : Bool) (s : State n) :
    turnCycleAverage n b s = (PMSubstrate.E8Values.Delta : ℚ)/2 *
      ((∑ x, singletonFlag (s x).1 : ℕ) +
        (∑ x, singletonFlag ((s ((finRotate n).symm x)).1.2,(s (finRotate n x)).1.1) : ℕ)) := by
  simp only [turnCycleAverage,activity,tick_ports,Nat.cast_add]

theorem activity_embed {n : ℕ} (p : OnePacket n) : activity n (embed p) = 1 := by
  rcases p with ⟨⟨x,d⟩,m⟩
  cases d <;> simp [activity,singletonFlag,embed]

theorem one_packet_value {n : ℕ} (b : Bool) (p : OnePacket n) :
    turnCycleAverage n b (embed p) = 43 := by
  unfold turnCycleAverage
  rw [packetStep_realizes_tick _ (explicit_admissible 4 b),activity_embed,activity_embed]
  norm_num [PMSubstrate.E8Values.Delta,PMSubstrate.E8Values.Delta_eq]

/-- A diagnostic scalar multiple of packet number. No physical energy is selected. -/
def numberAccount (q : ℚ) (n : ℕ) (s : State n) : ℚ := q*(packetNumber n s : ℚ)

theorem number_account_conserved (q : ℚ) (n : ℕ) (f : Rule) (hf : Admissible f) (s : State n) :
    numberAccount q n (tick n f s) = numberAccount q n s := by
  simp only [numberAccount,tick_conserves n f hf]

theorem half_two_normalization {n : ℕ} (b : Bool) (s : OnePacket n) (t : ℕ)
    (ht : 0 < t) (hc : (packetStep (explicitRule 2 b))^[t] s = s) :
    numberAccount (43/2) n (embed s) = average (nativeReversals (explicitRule 2 b) s t) t := by
  rw [numberAccount,JointInvariants.packet_number_embed]
  simpa using (average_half _ _ ht (closed_half_rate_two b s t hc)).symm

theorem half_three_normalization {n : ℕ} (b : Bool) (s : OnePacket n) (t : ℕ)
    (ht : 0 < t) (hc : (packetStep (explicitRule 3 b))^[t] s = s) :
    numberAccount (43/2) n (embed s) = average (nativeReversals (explicitRule 3 b) s t) t := by
  rw [numberAccount,JointInvariants.packet_number_embed]
  simpa using (average_half _ _ ht (closed_half_rate_three b s t hc)).symm

theorem saturated_normalization {n : ℕ} (b : Bool) (s : OnePacket n) (t : ℕ) (ht : 0 < t) :
    numberAccount 43 n (embed s) = average (nativeReversals (explicitRule 4 b) s t) t := by
  have hq : (t : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ht)
  rw [numberAccount,JointInvariants.packet_number_embed,saturated_reversals]
  norm_num [average,PMSubstrate.E8Values.Delta,PMSubstrate.E8Values.Delta_eq,hq]

end PMKAutomaton.TurnActivityInvariant
