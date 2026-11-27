import PMKAutomaton.SiteClockPacket
import PersistenceMechanics.Requirements

/-!
# Joint packet and stored-clock invariants

A density is additive when it is summed over receiver sites. Packet number
is conserved by the native update. Every function of relative clock readings
in a five-site window is also conserved pointwise: all stored readings advance
together. These give indexed radius-two density families, not a complete
classification of mixed packet/clock/marker densities.

Adjacent-reading agreement is one member of that family. A uniform field has
43 agreeing edges. Any single-site phase change loses that maximal value.
Thus the previous phase-change tests did not preserve the joint invariants.
Within the one-packet sector, preserving maximal agreement is sufficient for
the proved average-one recurrence, for arbitrary markers and either direction.

Packet number already equals the reversal average on the uniform isolated
at-rest family. This is a counterexample to treating that normalization alone
as a physical energy selection. It is not an energy definition. PM's current
Conservation field means injectivity; it does not require its cost to be fixed.
-/
noncomputable section
namespace PMKAutomaton.JointInvariants
open PMKAutomaton.AutonomousRing

/-- Number is a radius-zero additive invariant of the full stored-clock rule. -/
theorem packet_number_conserved {n : ℕ} (s : SiteClockPacket.Native n) :
    packetNumber n (SiteClockPacket.tick n s).2 = packetNumber n s.2 := by
  change packetNumber n (stream n (SiteClockPacket.localScatter s.1 s.2)) = _
  rw [stream_conserves]
  apply Finset.sum_congr rfl
  intro x _
  exact (ClockGatedCycle.rule_admissible (s.1 x)).1 (s.2 x)

/-- Four relative readings in a five-site window (radius two after recentering). -/
def clockWindow (e : SiteClockReading.Field (Fin 43)) (x : Fin 43) : Fin 4 → Fin 43 :=
  fun j => e (x + ⟨j.val+1,by omega⟩) - e x

theorem clock_window_conserved (e : SiteClockReading.Field (Fin 43)) (x : Fin 43) :
    clockWindow (SiteClockReading.advance _ e) x = clockWindow e x := by
  funext j
  simp [clockWindow,SiteClockReading.advance,finRotate_apply]

/-- An arbitrary rational density on relative readings; this is an indexed
family, not a claim that all mixed densities are of this form. -/
theorem clock_density_conserved (density : (Fin 4 → Fin 43) → ℚ)
    (e : SiteClockReading.Field (Fin 43)) :
    (∑ x, density (clockWindow (SiteClockReading.advance _ e) x)) =
      ∑ x, density (clockWindow e x) := by simp_rw [clock_window_conserved]

def agreementCount (e : SiteClockReading.Field (Fin 43)) : ℕ :=
  (Finset.univ.filter fun x => e (finRotate 43 x) = e x).card

theorem agreement_conserved (e : SiteClockReading.Field (Fin 43)) :
    agreementCount (SiteClockReading.advance _ e) = agreementCount e := by
  unfold agreementCount
  congr 1
  apply Finset.filter_congr
  intro x _
  exact (finRotate 43).injective.eq_iff

theorem agreement_uniform (t : Fin 43) : agreementCount (SiteClockReading.uniform t) = 43 := by
  simp [agreementCount,SiteClockReading.uniform]

theorem uniform_of_maximal_agreement (e : SiteClockReading.Field (Fin 43))
    (h : agreementCount e = 43) : ∃ t, e = SiteClockReading.uniform t := by
  have he : ∀ x, e (finRotate 43 x) = e x := by
    have hc : (Finset.univ.filter fun x => e (finRotate 43 x) = e x).card =
        (Finset.univ : Finset (Fin 43)).card := by simpa [agreementCount] using h
    exact fun x => (Finset.card_filter_eq_iff.mp hc) x (Finset.mem_univ x)
  have hi : ∀ k : ℕ, e ((finRotate 43)^[k] 0) = e 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',he,ih]
  refine ⟨e 0,?_⟩
  funext x
  have hx := hi x.val
  rw [PMAction.CarrierReferenceCycle.clock_visits] at hx
  exact hx

/-- A genuine one-site phase change cannot preserve the agreement invariant. -/
theorem single_phase_change_not_preserving (t q j : Fin 43) (hq : q ≠ t) :
    agreementCount (Function.update (SiteClockReading.uniform t) j q) ≠
      agreementCount (SiteClockReading.uniform t) := by
  intro h
  rw [agreement_uniform] at h
  obtain ⟨r,hr⟩ := uniform_of_maximal_agreement _ h
  have hj := congrFun hr j
  have hn := congrFun hr (finRotate 43 j)
  have hne := ClockReferenceBoundary.advance_ne_phase j
  simp [Function.update_apply,SiteClockReading.uniform,hne] at hj hn
  exact hq (hj.trans hn.symm)

/-- Fixing this one radius-one invariant is enough for recurrence throughout
the admitted one-packet sector. Any stronger invariant-preserving test is a subset. -/
theorem recurring_when_agreement_preserved (s : SiteClockPacket.State 43)
    (h : agreementCount s.1 = 43) :
    SiteClockPacket.step^[86] s = s ∧ SiteClockPacket.turns s 86 = 2 ∧
      SiteClockPacket.drift s 86 = 0 ∧ average (SiteClockPacket.turns s 86) 86 = 1 := by
  obtain ⟨t,ht⟩ := uniform_of_maximal_agreement s.1 h
  rcases s with ⟨e,p⟩
  change e = SiteClockReading.uniform t at ht
  subst e
  exact SiteClockPacket.uniform_recurring_at_rest (t,p)

theorem packet_number_embed {n : ℕ} (p : OnePacket n) : packetNumber n (embed p) = 1 := by
  rcases p with ⟨⟨x,d⟩,m⟩
  cases d <;> simp [packetNumber,population,embed]

/-- The stated isolated uniform-pattern normalization is already met by number. -/
theorem number_matches_uniform_turn_rate (s : PhaseTimedRing.Packet 43) :
    (packetNumber 43 (embed s.2) : ℚ) =
      average (SiteClockPacket.turns (SiteClockPacket.fromUniform s) 86) 86 := by
  rw [packet_number_embed,(SiteClockPacket.uniform_recurring_at_rest s).2.2.2]
  norm_num

/-- Number is still one on the recurring moving phase-change example. -/
theorem number_does_not_identify_turn_rate :
    packetNumber 43 (embed (SiteClockPacket.initial 0 false).2) = 1 ∧
      average (SiteClockPacket.turns
        (SiteClockPacket.fromProfile SiteClockPacket.oneError (SiteClockPacket.initial 0 false)) 86) 86 = 0 := by
  refine ⟨packet_number_embed _,?_⟩
  rw [(SiteClockPacket.native_error_recurring_movers false).2.1]
  norm_num [average]


/-- A parameterized conserved account, not a selected physical energy. It
shows that isolated uniform-pattern normalization does not determine energy. -/
def additiveAccount (coefficient : ℚ) (s : SiteClockPacket.Native 43) : ℚ :=
  (packetNumber 43 s.2 : ℚ) + coefficient*((43 : ℚ)-(agreementCount s.1 : ℚ))

theorem additive_account_conserved (coefficient : ℚ) (s : SiteClockPacket.Native 43) :
    additiveAccount coefficient (SiteClockPacket.tick 43 s) = additiveAccount coefficient s := by
  unfold additiveAccount
  rw [packet_number_conserved]
  change _ + coefficient*((43 : ℚ)-(agreementCount (SiteClockReading.advance _ s.1) : ℚ)) = _
  rw [agreement_conserved]

theorem additive_account_uniform (coefficient : ℚ) (s : PhaseTimedRing.Packet 43) :
    additiveAccount coefficient (SiteClockPacket.embed (SiteClockPacket.fromUniform s)) = 1 := by
  simp [additiveAccount,SiteClockPacket.embed,SiteClockPacket.fromUniform,
    packet_number_embed,agreement_uniform]

theorem additive_account_nonnegative (coefficient : ℚ) (hc : 0 ≤ coefficient)
    (s : SiteClockPacket.Native 43) : 0 ≤ additiveAccount coefficient s := by
  have hn : agreementCount s.1 ≤ 43 := by
    simpa [agreementCount] using Finset.card_filter_le (Finset.univ : Finset (Fin 43))
      (fun x => s.1 (finRotate 43 x) = s.1 x)
  have hq : (agreementCount s.1 : ℚ) ≤ 43 := by exact_mod_cast hn
  unfold additiveAccount
  exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg hc (sub_nonneg.mpr hq))

theorem one_changed_clock_agreement :
    agreementCount (SiteClockReading.profile SiteClockPacket.oneError 0) = 41 := by decide +kernel

theorem additive_account_changed_clock (coefficient : ℚ) :
    additiveAccount coefficient (SiteClockPacket.embed
      (SiteClockPacket.fromProfile SiteClockPacket.oneError (SiteClockPacket.initial 0 false))) =
      1+2*coefficient := by
  simp [additiveAccount,SiteClockPacket.embed,SiteClockPacket.fromProfile,SiteClockPacket.initial,
    packet_number_embed,one_changed_clock_agreement]
  ring

/-- The framework's injective Conservation is not cost conservation. -/
theorem pm_requirements_allow_changing_cost :
    ∃ r : PersistenceMechanics.Requirements.PMRequirements (Fin 2),
      ∃ s, r.cost (r.step s) ≠ r.cost s := by
  let r : PersistenceMechanics.Requirements.PMRequirements (Fin 2) := {
    step := Equiv.swap 0 1
    cost := fun x => (x.val : ℝ)
    finiteness := fun _ => Set.toFinite _
    conservation := (Equiv.swap 0 1).injective
    causality := (Equiv.swap 0 1).surjective }
  refine ⟨r,0,?_⟩
  norm_num [r]

end PMKAutomaton.JointInvariants
