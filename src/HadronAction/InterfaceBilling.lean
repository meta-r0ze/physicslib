import HadronAction.NucleonInventory
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Interface lines in the nucleon refresh

The realization premise is one separately owned, serially visited line
per interface operation per tick. Its price is an additive unwrapped phase
bounded by π (ModeRecord.single_line_iff on the common clock). The
per-line split is stationary but otherwise arbitrary. No choice of
carrier, repair domain or binding currency follows from a line budget.
-/
noncomputable section
namespace HadronAction.NucleonInventory
open PersistenceMechanics OperationalBilling Execution.CompositeExecution
open HadronSubstrate HadronAction.NucleonInterface E8Action.Execution.MovingRecord

variable {k : ℕ} (f : Fin k → ℝ) (hf : ∀ i, 0 ≤ f i)

/-- Interface account with an arbitrary owner, one visit per line per tick. -/
def interfaceLinesFor {Account : Type*} (owner : Account) (f : Fin k → ℝ)
    (hf : ∀ i, 0 ≤ f i) : Cycle (Fin 43 × Fin k) Account 43 where
  slot := Prod.fst
  owner := fun _ => owner
  price := fun op => f op.2
  price_nonneg := fun op => hf op.2

/-- Interface account, one visit per line per tick, for the nucleon owner type. -/
def interfaceLines : Cycle (Fin 43 × Fin k) Owner 43 :=
  interfaceLinesFor (Sum.inr true : Owner) f hf

theorem line_workFor {Account : Type*} (owner : Account) (t : Fin 43) :
    (interfaceLinesFor owner f hf).workAt t = ∑ i, f i := by
  unfold Cycle.workAt
  rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
  · simp [interfaceLinesFor]
  · intro s _ h
    simp [interfaceLinesFor, h]
  · simp

theorem line_work (t : Fin 43) :
    (interfaceLines f hf).workAt t = ∑ i, f i :=
  line_workFor f hf (Sum.inr true : Owner) t

/-- Given bounded linked interface debt, conservation fixes the sum of
the per-line prices. Stationarity upgrades the average to every tick. -/
theorem interface_serviceFor {Account : Type*} (owner : Account) {H C : ℝ}
    (debt : ℕ → Fin 44 → ℝ)
    (hs : ∀ n (t : Fin 43), debt n t.succ =
      debt n t.castSucc + H - (interfaceLinesFor owner f hf).workAt t)
    (hl : ∀ n, debt (n+1) 0 = debt n (Fin.last 43))
    (hb : ∀ n, 0 ≤ debt n 0 ∧ debt n 0 ≤ C) :
    (∑ i, f i) = H ∧ ∀ t, (interfaceLinesFor owner f hf).workAt t = H := by
  have h := (interfaceLinesFor owner f hf).priced_phase (by decide) debt hs hl hb
  rw [← Cycle.workAt_total] at h
  simp only [line_workFor, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  have he : (∑ i, f i) = H := by
    norm_num at h
    linarith
  exact ⟨he, fun t => (line_workFor f hf owner t).trans he⟩

theorem interface_service {H C : ℝ} (debt : ℕ → Fin 44 → ℝ)
    (hs : ∀ n (t : Fin 43), debt n t.succ =
      debt n t.castSucc + H - (interfaceLines f hf).workAt t)
    (hl : ∀ n, debt (n+1) 0 = debt n (Fin.last 43))
    (hb : ∀ n, 0 ≤ debt n 0 ∧ debt n 0 ≤ C) :
    (∑ i, f i) = H ∧ ∀ t, (interfaceLines f hf).workAt t = H :=
  interface_serviceFor f hf (Sum.inr true : Owner) debt hs hl hb

/-- Sharp capacity test. Equal division witnesses feasibility only.
It is not selected as the operational split. -/
theorem line_fit (H : ℝ) (hH : 0 < H) (l : ℕ) :
    (∃ p : Fin l → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ Real.pi) ∧ ∑ i, p i = H) ↔
      ⌈H / Real.pi⌉₊ ≤ l := by
  rw [Nat.ceil_le, div_le_iff₀ Real.pi_pos]
  constructor
  · rintro ⟨p,hp,rfl⟩
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hp i).2)
  · intro h
    have hl : 0 < (l : ℝ) := pos_of_mul_pos_left (hH.trans_le h) Real.pi_pos.le
    refine ⟨fun _ => H / l, fun _ => ⟨(div_pos hH hl).le,
      (div_le_iff₀ hl).mpr (by rwa [mul_comm])⟩, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- The usual 3 + 11 calculation is the fully occupied part endpoint. -/
theorem full_part_floor : ⌈((43 : ℝ) - 3 * Real.pi) / Real.pi⌉₊ = 11 := by
  have lo : 10 < ⌈((43 : ℝ) - 3 * Real.pi) / Real.pi⌉₊ := by
    apply Nat.lt_ceil.mpr
    rw [lt_div_iff₀ Real.pi_pos]
    push_cast
    linarith [Real.pi_lt_d2]
  have hi : ⌈((43 : ℝ) - 3 * Real.pi) / Real.pi⌉₊ ≤ 11 := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ Real.pi_pos]
    push_cast
    linarith [Real.pi_gt_d2]
  omega

/-- Use occupied phases S, not the three intake ceilings. This applies
to the actual overhead by nucleon_phase_partition. -/
theorem line_range {H S : ℝ} (ht : H + S = 43) (hs : 0 ≤ S) (hu : S ≤ 3 * Real.pi) :
    11 ≤ ⌈H / Real.pi⌉₊ ∧ ⌈H / Real.pi⌉₊ ≤ 14 ∧
    (⌈H / Real.pi⌉₊ = 11 ↔ 43 - 11 * Real.pi ≤ S) := by
  have lo : 11 ≤ ⌈H / Real.pi⌉₊ := by
    rw [← full_part_floor]
    exact Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le)
  refine ⟨lo, ?_, ?_⟩
  · rw [Nat.ceil_le, div_le_iff₀ Real.pi_pos]
    push_cast
    linarith [Real.pi_gt_d2]
  · rw [show ⌈H / Real.pi⌉₊ = 11 ↔ ⌈H / Real.pi⌉₊ ≤ 11 from ⟨le_of_eq, fun h => le_antisymm h lo⟩, Nat.ceil_le, div_le_iff₀ Real.pi_pos]
    push_cast
    constructor <;> intro h <;> linarith

variable (n : Nucleon) (q : Quark → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (rank : Equiv.Perm (Fin 3)) (price : Fin 43 → ℝ) (hn : ∀ t, 0 ≤ price t)

/-- Appending interface lines preserves every slot. In particular they
never trigger an extra common-clock advance. -/
theorem interface_preserves (op : Fin 43 × Fin k) :
    let L := interfaceLines f hf
    let B := (core n q τ hτ price hn).append L
    B.owner (.inr op) = .inr true ∧ B.slot (.inr op) = op.1 ∧
    (classifiedCycle B commonClock (snapshot n q τ hτ rank L false)
      (snapshot n q τ hτ rank L true)).owner (.inr op) = false := by
  exact ⟨rfl, rfl, classification n q τ hτ rank (interfaceLines f hf) price hn (.inr op)⟩

/-- Each slot pays its occupied phase. The stream price is explicitly
incremental. Reusing an interface line means zero additional stream cost. -/
theorem owned_work (t : Fin 43) :
    ((core n q τ hτ price hn).append (interfaceLines f hf)).workAt t =
      (∑ i, (slotParts n q τ hτ i).model.demand) + price t + ∑ i, f i := by
  rw [← line_work f hf t]
  unfold Cycle.workAt
  rw [Fintype.sum_sum_type]
  congr 1
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · rw [Finset.sum_eq_single t]
    · simp [Cycle.append, core]
    · intro s _ h
      simp [Cycle.append, core, h]
    · simp
  · rw [Finset.sum_eq_single t]
    · simp [Cycle.append, core]
    · intro s _ h
      simp [Cycle.append, core, h]
    · simp

/-- Specialize conservation to the actual slot interface. This is the
cone ledger before corrections to the exported nucleon rows. A separate
positive stream bill would exceed the cone by exactly that bill. -/
theorem owned_cone (cap reserve : ℝ)
    (hq : ∀ k, lightEnergy (q k).ε (q k).m * τ ≤ Real.pi)
    (hc : ∀ i, f i ≤ Real.pi)
    {C : ℝ} (debt : ℕ → Fin 44 → ℝ)
    (hs : ∀ r (t : Fin 43), debt r t.succ = debt r t.castSucc +
      (coneInterface (fun i => q (n.content i)) τ cap reserve).overhead -
        (interfaceLines f hf).workAt t)
    (hl : ∀ r, debt (r+1) 0 = debt r (Fin.last 43))
    (hb : ∀ r, 0 ≤ debt r 0 ∧ debt r 0 ≤ C) :
    11 ≤ k ∧ ∀ t, ((core n q τ hτ price hn).append (interfaceLines f hf)).workAt t =
      43 + price t := by
  let S := ∑ i, (slotParts n q τ hτ i).model.demand
  let H := (coneInterface (fun i => q (n.content i)) τ cap reserve).overhead
  have hsum : (∑ i, f i) = H := (interface_service f hf debt hs hl hb).1
  have hu : S ≤ 3 * Real.pi := by
    have h (i : Fin 3) : (slotParts n q τ hτ i).model.demand ≤ Real.pi := hq (n.content i)
    simpa [S] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => (slotParts n q τ hτ i).model.demand_nonneg
  have ht : H + S = 43 := by
    have h := nucleon_phase_partition (fun i => q (n.content i)) τ hτ () cap reserve
      (slotParts n q τ hτ 0) (fun i => hq (n.content i))
    rw [E8Substrate.E8Values.Delta_eq, Nat.cast_ofNat] at h
    exact h
  constructor
  · exact le_trans (line_range ht hS hu).1 ((line_fit H (by linarith [Real.pi_lt_d2]) k).mp
      ⟨f, fun i => ⟨hf i, hc i⟩, hsum⟩)
  · intro t
    rw [owned_work, hsum]
    change S + price t + H = _
    linarith

end HadronAction.NucleonInventory
