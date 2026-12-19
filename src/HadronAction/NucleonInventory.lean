import HadronAction.NucleonInterface

/-! # Local rest operations over one refresh

The joint update contains exactly three mode applications per tick.
The cover protocol supplies a separate stream permutation. For its
one-port traversal take the clock origin at the incoming marker. The
joint tick does not evolve a port, so synchronizing this traversal is a
reading. A scalar interface overhead is no time-tagged operation word.

The optional tail contains only separately evidenced services that leave
the mode tuple unchanged. Physical completeness and disjointness of this
tail are not consequences of the phase partition. -/

noncomputable section
namespace HadronAction.NucleonInventory
open HadronSubstrate HadronAction.NucleonInterface
open E8Action E8Action.Execution.MovingRecord E8Action.Execution.ModeRecord
open PersistenceMechanics PersistenceMechanics.Execution.CompositeExecution
open ParticleSubstrate.WallRestPhase ParticleSubstrate.RestWorkload

/-- Part i, binding (false), interface (true). There is no whole account. -/
abbrev Owner := Fin 3 ⊕ Bool
abbrev Core := (Fin 43 × Fin 3) ⊕ Fin 43

theorem occurrences : Fintype.card Core = 129 + 43 := by decide +kernel

/-- Clock zero at the marker. The traversal includes the reversal as
one of the steps, never as an additional paid operation. -/
theorem cover_word (n : Nucleon) (hc : HadronForm.Closes n.toComposite) :
    let m := (HadronForm.coverBinding n.toComposite).marker
    (∀ t : Fin 43, step m (arcState 43 m t.val).1 = (arcState 43 m (t.val + 1)).1 ∧
      (m (arcState 43 m t.val).1.1 = true ↔ t = 0)) ∧
    ∀ p : Ports, ((step m)^[43] p).2 = !p.2 := by
  simp only [HadronForm.coverBinding, hc, ↓reduceIte]
  exact ⟨by decide +kernel, refresh_reverses⟩

/-- The unit-visit booking of ModeRecord. Its state flag need not
equal the phase demand, and no second registration is added. -/
def visit (p : LightParams) (τ : ℝ) : ℝ :=
  CommonResponse.stateFlag (modeUpdate (recordGenerator p.ε p.m) τ) (lightMode p.ε p.m)

theorem visits (p : LightParams) (τ : ℝ) :
    recordBooking (recordGenerator p.ε p.m) (lightMode p.ε p.m)
      (lightEnergy p.ε p.m) τ 43 1 = ∑ _ : Fin 43, visit p τ := by
  simp [recordBooking_eq, visit]

variable (n : Nucleon) (q : Quark → LightParams) (τ : ℝ)

/-- A symbolic nonnegative stream cost per step allows shared or free
service. The part bookings are fixed in the unit-visit convention. -/
def core (streamPrice : Fin 43 → ℝ) (hn : ∀ t, 0 ≤ streamPrice t) :
    OperationalBilling.Cycle Core Owner 43 where
  slot := Sum.elim Prod.fst id
  owner := Sum.elim (fun z => .inl z.2) (fun _ => .inr false)
  price := Sum.elim (fun z => visit (q (n.content z.2)) τ) streamPrice
  price_nonneg := by
    rintro (⟨t,i⟩ | t)
    · let p := q (n.content i)
      change 0 ≤ visit p τ
      unfold visit
      rw [mode_flag_value _ _ _ _ (light_mode p.ε p.m)]
      exact div_nonneg (mul_nonneg (Complex.normSq_nonneg _) (lightMode_nsq_pos _ _ p.hm).le)
        (by norm_num)
    · exact hn t

variable (hτ : 0 < τ) (rank : Equiv.Perm (Fin 3))

/-- Serialize for attribution only. After k slot updates exactly the
first k ranked slots carry the next orbit state. -/
def stage (t k : ℕ) : Slots := fun i =>
  if (rank i).val < k then atTick n q τ hτ (t+1) i else atTick n q τ hτ t i

theorem stage_local (t : ℕ) (i j : Fin 3) :
    stage n q τ hτ rank t ((rank i).val + 1) j =
      if j = i then jointTick (slotParts n q τ hτ) (stage n q τ hτ rank t (rank i).val) j
      else stage n q τ hτ rank t (rank i).val j := by
  by_cases hj : j = i
  · subst j
    simp only [↓reduceIte]
    have h := joint_tick_local (slotParts n q τ hτ) (stage n q τ hτ rank t (rank i).val)
      (atTick n q τ hτ t) i (by simp [stage]; rfl)
    rw [h]
    simp only [stage, Nat.lt_succ_self, ↓reduceIte, atTick, Function.iterate_succ_apply']
    rfl
  · simp only [hj, ↓reduceIte]
    have hne : (rank j).val ≠ (rank i).val := fun e => hj (rank.injective (Fin.ext e))
    simp only [stage, show (rank j).val < (rank i).val + 1 ↔
      (rank j).val < (rank i).val by omega]

theorem stage_clock (t k : ℕ) :
    commonClock (stage n q τ hτ rank t k) = if k < 3 then t else t+1 := by
  have hs (i : Fin 3) : (stage n q τ hτ rank t k i).1 =
      if (rank i).val < k then t+1 else t := by
    unfold stage
    split <;> apply slot_time
  by_cases hk : k < 3
  · simp only [hk, ↓reduceIte]
    apply le_antisymm
    · have hu (i : Fin 3) : commonClock (stage n q τ hτ rank t k) ≤
          (stage n q τ hτ rank t k i).1 := by
        unfold commonClock
        fin_cases i
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (min_le_left _ _)
        · exact le_trans (min_le_right _ _) (min_le_right _ _)
      specialize hu (rank.symm 2)
      simpa [hs, show ¬ 2 < k by omega] using hu
    · unfold commonClock
      rw [hs, hs, hs]
      split_ifs <;> omega
  · have he (i : Fin 3) : (rank i).val < k := by omega
    simp [commonClock, hs, he, hk]

variable {X : Type} (tail : OperationalBilling.Cycle X Owner 43)
    (price : Fin 43 → ℝ) (hn : ∀ t, 0 ≤ price t)

/-- The stream and extra services are observed before the part sweep.
A tail that changes modes would need a new joint execution. -/
def snapshot (after : Bool) : Core ⊕ X → Slots
  | .inl (.inl (t,i)) => stage n q τ hτ rank t.val ((rank i).val + if after then 1 else 0)
  | .inl (.inr t) => atTick n q τ hτ t.val
  | .inr x => atTick n q τ hτ (tail.slot x).val

theorem classification (op : Core ⊕ X) :
    (classifiedCycle ((core n q τ price hn).append tail) commonClock
      (snapshot n q τ hτ rank tail false) (snapshot n q τ hτ rank tail true)).owner op =
      match op with
      | .inl (.inl (_,i)) => decide (rank i = 2)
      | _ => false := by
  rcases op with ((⟨t,i⟩ | t) | x)
  · simp only [classifiedCycle, snapshot, stage_clock]
    generalize rank i = j
    fin_cases j <;> simp
  · simp [classifiedCycle, snapshot]
  · simp [classifiedCycle, snapshot]

/-- The three local owners' slices and the two service accounts exhaust
the inventory. No extra charge for the readout. -/
theorem inventory [Fintype X] :
    let B := (core n q τ price hn).append tail
    let pre := snapshot n q τ hτ rank tail false
    let post := snapshot n q τ hτ rank tail true
    let W := classifiedCycle B commonClock pre post
    Disjoint (W.accountOps true) (W.accountOps false) ∧
    (∑ b : Bool, W.accountWork b) = ∑ op, B.price op ∧
    W.accountWork true = ∑ a : Owner, ∑ op ∈ B.accountOps a,
      @ite ℝ (commonClock (post op) = commonClock (pre op)) (Classical.propDecidable _) 0 (B.price op) := by
  let B := (core n q τ price hn).append tail
  let pre := snapshot n q τ hτ rank tail false
  let post := snapshot n q τ hτ rank tail true
  have h := classified_partition B commonClock pre post
  exact ⟨h.1, h.2, coarse_work_by_local_owner B commonClock pre post⟩

end HadronAction.NucleonInventory
