import E8Action.Statistics.SameOperation
import PersistenceMechanics.HeldRecord

/-!
# One root event for the whole bank

The tick and the root words of the machine move all that is in a bank at once. Take this as the rule for two carriers.

* `whole_loop`: two carriers that change places through an empty slot then get the factor `+1`.
* `held_bank`, `common`: **this rule holds records of two carriers**, by the test of `PersistenceMechanics.HeldRecord`. So that a record persists does not give the minus sign.
* `one_phase`, `alone_phase`, `turns_fail`: **but it does not keep the operations.** The quarter turns of two roots at a right angle, one after the other, are for one carrier the quarter turn of both together, up to a phase. For two carriers that turn each by itself this stays so. For the whole bank it is so with no phase at all. This asks that the two roots together may make a quarter turn as well, and that is no single root event.
* `one_triangle`: for the sign it is enough that the way past one full slot is minus the way through it. The rest of `SameOperation.Keeps` is not needed.

**No fair test.** `(1 − R)(1 − S)` is nothing for one carrier and something for two, for the whole bank and also for carriers that turn each by itself. A sum of operations on one carrier is no operation on two. The theorem `event_fails` read it as a fault of the whole bank (git: `bff25477`).
-/
noncomputable section
namespace E8Action.WholeBank
open SiteSeparation (axisLabel)
open Matrix CarrierWeyl IndependentRegisters SlotExchange CoherentPreparation CarrierStatistics
open PersistenceMechanics.HeldRecord

section
variable {X : Type} [Fintype X] [DecidableEq X]

/-- The whole bank moved by a relabeling, as the machine does it. -/
def whole (e : Equiv.Perm X) : Matrix (Configuration X Unit) (Configuration X Unit) ℂ :=
  (update e (Equiv.refl Unit)).permMatrix ℂ

theorem one_zero (e f : Equiv.Perm X) (s : ∀ a, e a = a ∨ (f a = a ∧ f (e a) = e a)) :
    (1 - e.permMatrix ℂ) * (1 - f.permMatrix ℂ) = 0 := by
  rw [sub_mul, one_mul, mul_sub, mul_one, ← permMatrix_mul]
  ext a c
  simp only [Matrix.sub_apply, Matrix.one_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Equiv.Perm.mul_apply, Matrix.zero_apply]
  rcases s a with h | ⟨h, k⟩
  · simp [h]
  · simp [h, k]

/-- **One carrier**: two quarter turns are one, up to a phase. -/
theorem one_phase (e f : Equiv.Perm X) (s : ∀ a, e a = a ∨ (f a = a ∧ f (e a) = e a)) :
    quarterGate (e.permMatrix ℂ) * quarterGate (f.permMatrix ℂ) =
      (((1 / √2 : ℝ) : ℂ) * (1 + Complex.I)) • quarterGate (e.permMatrix ℂ * f.permMatrix ℂ) := by
  have z := one_zero e f s
  have t : e.permMatrix ℂ + f.permMatrix ℂ = 1 + e.permMatrix ℂ * f.permMatrix ℂ := by
    rw [sub_mul, one_mul, mul_sub, mul_one] at z
    rw [← sub_eq_zero, ← neg_eq_zero, ← z]; abel
  simp only [quarterGate, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm]
  generalize e.permMatrix ℂ * f.permMatrix ℂ = P at t ⊢
  ext i j
  have u := congrFun (congrFun t i) j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at u ⊢
  linear_combination ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) * Complex.I * u

omit [DecidableEq X] in
/-- **Two carriers, each by itself**: still one turn, up to a phase. -/
theorem alone_phase (U V W : Matrix X X ℂ) (c : ℂ) (h : U * V = c • W) (Ψ : X → X → ℂ) :
    together U (together V Ψ) = c^2 • together W Ψ := by
  have m : together U (together V Ψ) = together (U * V) Ψ := by
    funext a b
    simp only [together, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [m, h]
  funext a b
  simp only [together, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem no_phase (e f : Equiv.Perm X) (q : Configuration X Unit)
    (he : update e (Equiv.refl Unit) q ≠ q)
    (hf : update f (Equiv.refl Unit) q ≠ update e (Equiv.refl Unit) q)
    (hfe : update f (Equiv.refl Unit) (update e (Equiv.refl Unit) q) ≠ update e (Equiv.refl Unit) q) (c : ℂ) :
    quarterGate (whole e) * quarterGate (whole f) ≠ c • quarterGate (whole e * whole f) := by
  intro z
  have t := congrFun (congrFun z q) (update e (Equiv.refl Unit) q)
  simp only [quarterGate, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm, whole, ← permMatrix_mul, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne he.symm,
    Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
    Equiv.Perm.mul_apply, hf, hfe, ite_false, ite_true, smul_eq_mul, mul_zero, add_zero, zero_add, mul_one] at t
  have r : ((1 / √2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  exact mul_ne_zero r (mul_ne_zero r Complex.I_ne_zero) t
end

/-- **On the carriers of E8**: for one carrier the two quarter turns are one, up to a phase. For the whole bank with two carriers they are not, whatever the phase. -/
theorem turns_fail :
    quarterGate ((simple 0 0).permMatrix ℂ) * quarterGate ((simple 0 2).permMatrix ℂ) =
      (((1 / √2 : ℝ) : ℂ) * (1 + Complex.I)) • quarterGate ((simple 0 0).permMatrix ℂ * (simple 0 2).permMatrix ℂ) ∧
    ∀ c : ℂ, quarterGate (whole (simple 0 0)) * quarterGate (whole (simple 0 2)) ≠
      c • quarterGate (whole (simple 0 0) * whole (simple 0 2)) := by
  refine ⟨one_phase _ _ (by decide +kernel), no_phase _ _ (both (axisLabel 0) (axisLabel 2)) ?_ ?_ ?_⟩ <;> decide +kernel

/-! ## It holds records, and gives plus -/

/-- A two-cycle holds the difference between its two configurations. -/
theorem cycle {X : Type} [Fintype X] [DecidableEq X] (e : Equiv.Perm X)
    (a b : X) (s : X → Bool) (ab : e a = b) (ba : e b = a)
    (ha : s a = true) (hb : s b = false) :
    let ψ : X → ℂ := fun i => (if i = a then 1 else 0) - (if i = b then 1 else 0)
    Held (e.permMatrix ℂ) (-1) ψ s ∧ ψ a = 1 := by
  intro ψ
  have ne : a ≠ b := by intro h; rw [h,hb] at ha; contradiction
  have t : ψ a = 1 := by simp [ψ,ne]
  refine ⟨⟨fun z => by simp [z] at t, ?_, ?_⟩,t⟩
  · rw [permMatrix_mulVec]
    funext i
    simp only [Function.comp_apply, ψ, show e i = a ↔ i = b by rw [← ba,e.injective.eq_iff],
      show e i = b ↔ i = a by rw [← ab,e.injective.eq_iff], Pi.smul_apply,smul_eq_mul]
    ring
  · rw [permMatrix_mulVec]
    intro h
    have u := congrFun h a
    simp [cut,ab,ha,hb,t] at u

abbrev State := Configuration (CarrierEvents.Carrier 0) Unit

/-- Two full cells and a vacancy. The second occupied label is a spectator. -/
theorem held_bank :
    let a : State := both (axisLabel 0) (axisLabel 2)
    let b : State := both (axisLabel 1) (axisLabel 2)
    let ψ : State → ℂ := fun i => (if i = a then 1 else 0) - (if i = b then 1 else 0)
    Held (whole (simple 0 0)) (-1) ψ (fun q => q (.inl (axisLabel 0))) ∧ ψ a = 1 := by
  exact cycle _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The same two-occupation state survives every relabeling of the first
bank. Both simple roots used in the exchange actually couple the cut. -/
theorem common :
    let ψ : State → ℂ := fun q =>
      if occupied q = 2 ∧ q (.inr ()) = false then 1 else 0
    let cutAt : State → Bool := fun q => q (.inl (axisLabel 1))
    (∀ e, whole e *ᵥ ψ = ψ) ∧
    Held (whole (simple 0 0)) 1 ψ cutAt ∧ Held (whole (simple 0 1)) 1 ψ cutAt := by
  intro ψ cutAt
  have fixed (e) : whole e *ᵥ ψ = ψ := by
    rw [whole, permMatrix_mulVec]
    funext q
    simp only [Function.comp_apply, ψ, occupied_update]
    rfl
  have test (e) (q : State) (two : occupied q = 2) (blank : q (.inr ()) = false)
      (off : cutAt q = true) (on' : cutAt (update e (Equiv.refl Unit) q) = false) :
      Held (whole e) 1 ψ cutAt := by
    have p : ψ q = 1 := by simp [ψ,two,blank]
    refine ⟨fun z => by simp [z] at p,by rw [fixed, one_smul],?_⟩
    rw [whole,permMatrix_mulVec,one_smul]
    intro h
    have t := congrFun h q
    simp [cut,off,on',p] at t
  refine ⟨fixed, test _ (both (axisLabel 1) (axisLabel 2)) ?_ ?_ ?_ ?_,
    test _ (both (axisLabel 1) (axisLabel 0)) ?_ ?_ ?_ ?_⟩ <;> decide +kernel

/-- The whole-bank exchange. The middle swap is the root word 010.
All three moves use the same unordered configuration basis. -/
theorem whole_loop :
    let x := axisLabel 0
    let y := axisLabel 2
    let z := axisLabel 1
    let u := simple 0 0
    let v := simple 0 1
    let w := u * v * u
    u x = z ∧ u y = y ∧ w y = x ∧ w z = z ∧ v z = y ∧ v x = x ∧
    whole u (both z y) (both x y) * whole w (both x z) (both z y) *
    whole v (both x y) (both x z) = 1 := by
  intro x y z u v w
  have a : update u (Equiv.refl Unit) (both z y) = both x y := by decide +kernel
  have b : update w (Equiv.refl Unit) (both x z) = both z y := by decide +kernel
  have c : update v (Equiv.refl Unit) (both x y) = both x z := by decide +kernel
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | simp [whole, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,a,b,c]

/-- Only the bracket on one path past an occupied slot and the reverse
amplitude on the direct edge are needed. No all-bank representation law. -/
theorem one_triangle (direct reverse first second : ℂ) (back : direct * reverse = 1) :
    first * second * reverse = -1 ↔ 0 - second * first = direct := by
  constructor
  · intro h
    apply mul_right_cancel₀ (show reverse ≠ 0 by intro e; simp [e] at back)
    linear_combination -h - back
  · intro h
    linear_combination -reverse * h - back

end E8Action.WholeBank
