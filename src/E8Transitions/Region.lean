import E8Transitions.Alike
import E8Action.CapacityMetric
import E8Action.Machine.HomogeneousRouting
import PersistenceMechanics.Growth

/-!
# A lasting decay makes space grow

Could new records go to free sites instead of new ones? A vacuum site has all its capacity free, so there is
room at first. But if the world is alike on a large scale, whatever a region sends out it also takes in. A
region has to hold its own records.

* `full_stops`: a full site has no clock. So a lattice never fills up and then adds sites. Fullness is a
  horizon (`CapacityMetric.light_stops_iff`).
* `fixed_no_decay`: with a fixed number of sites per region nothing decays for good.
* `decay_adds_sites`: so if one thing does decay for good, the number of sites in a region passes every bound.
* `ticks_bound`: the least it can do. A region of at most `n` sites, with `q` values each, has fewer than
  `Σ qᵏ` ticks before it repeats. The forced growth is only logarithmic in time.
* `counter_orbit`, `logarithmic_loss`: that bound is reached, and every faster growth is allowed too.
* `retention_iff`: `H` histories can be kept on `n` sites exactly when `H ≤ qⁿ E`, with `E` states sent out. A closed update
  never raises `H`, so records alone force no more than that.
* `sites_used`: exact repair forever visits a different site each tick. These sites may already exist.
* `lambda_nonneg`: size without bound needs `Λ ≥ 0`. This is the sign of dark energy.

**Premises:** the world is alike on some large scale, so a region can be followed by itself; a site has
finitely many states; volume counts sites; something decays for good.
-/

noncomputable section
namespace E8Transitions.Region
open Filter Topology PersistenceMechanics.Requirements PersistenceMechanics.Growth

/-- **A full site has no clock.** -/
theorem full_stops {ν K : ℝ} (hν : ν ≠ 0) : E8Action.WeakField.clockSpeed ν K = 0 ↔ K = ν := by
  rw [E8Action.WeakField.clockSpeed, div_eq_zero_iff, or_iff_left hν, sub_eq_zero, eq_comm]

/-- **A fixed lattice undoes every decay.** On a lattice alike with period `L` nothing true at the start is
lost for good. -/
theorem fixed_no_decay {d L : ℕ} (hL : 0 < L) {A : Type*} [Finite A]
    (step : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (keep : Function.Injective step)
    (same : ∀ s w, step (fun x => s (x + w)) = fun x => step s (x + w)) (s : (Fin d → ℤ) → A)
    (hs : ∀ x w, s (x + (L : ℤ) • w) = s x) (alive : ((Fin d → ℤ) → A) → Prop) (h0 : alive s) (N : ℕ) :
    ∃ n, N ≤ n ∧ alive (step^[n] s) := by
  obtain ⟨n, hn, e⟩ := Alike.pattern_returns hL step keep same s hs
  refine ⟨n * N, Nat.le_mul_of_pos_left N hn, ?_⟩
  rwa [Function.iterate_mul, Function.iterate_fixed e N]

/-- A region: how many sites it has, and what each one holds. -/
abbrev State (A : Type*) := Σ n : ℕ, Fin n → A

/-- Only finitely many states of a region have at most `c` sites. -/
theorem state_finite {A : Type*} [Finite A] (c : ℝ) : {s : State A | (s.1 : ℝ) ≤ c}.Finite := by
  refine (Set.finite_range fun x : Σ n : Fin (⌊c⌋₊ + 1), Fin n → A => (⟨x.1, x.2⟩ : State A)).subset ?_
  rintro ⟨n, f⟩ h
  exact ⟨⟨⟨n, Nat.lt_succ_of_le (Nat.le_floor h)⟩, f⟩, rfl⟩

/-- **A lasting decay adds sites.** The update of a region may change its number of sites, but it merges no
states and leaves none out. If something is lost for good, the number of sites passes every bound. -/
theorem decay_adds_sites {A : Type*} [Finite A] (step : State A → State A)
    (keep : Function.Bijective step) (s : State A) (alive : State A → Prop) (h0 : alive s) (N : ℕ)
    (lost : ∀ n, N ≤ n → ¬ alive (step^[n] s)) :
    Tendsto (fun n => (step^[n] s).1) atTop atTop :=
  tendsto_natCast_atTop_iff.mp <| decay_grows
    (⟨step, fun s => s.1, state_finite, keep.1, keep.2⟩ : PMRequirements (State A)) s alive h0 N lost

/-- **The least growth.** `t` different states with at most `n` sites need `t ≤ Σ_{k ≤ n} qᵏ`. -/
theorem ticks_bound {A : Type*} [Fintype A] {t n : ℕ} (history : Fin t → State A)
    (new : Function.Injective history) (small : ∀ i, (history i).1 ≤ n) :
    t ≤ ∑ k ∈ Finset.range (n + 1), Fintype.card A ^ k := by
  let f : Fin t → Σ k : Fin (n + 1), Fin k → A :=
    fun i => ⟨⟨(history i).1, Nat.lt_succ_of_le (small i)⟩, (history i).2⟩
  have back : ∀ i, (fun x : Σ k : Fin (n + 1), Fin k → A => (⟨x.1, x.2⟩ : State A)) (f i) = history i :=
    fun _ => rfl
  have hf : Function.Injective f := fun i j h => new (by rw [← back i, ← back j, h])
  have := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_sigma, Finset.sum_range] using this

/-- **The sign of dark energy.** If the length factor passes every bound, the expansion law
`3H² = N/a³ + Λ` holds only with `Λ ≥ 0`. -/
theorem lambda_nonneg {a H : ℝ → ℝ} {N Λ : ℝ} (grow : Tendsto a atTop atTop)
    (law : ∀ᶠ t in atTop, 3 * H t ^ 2 = N / a t ^ 3 + Λ) : 0 ≤ Λ := by
  have h : Tendsto (fun t => N / a t ^ 3 + Λ) atTop (𝓝 (0 + Λ)) :=
    (((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp grow).const_div_atTop N).add_const Λ
  rw [zero_add] at h
  exact ge_of_tendsto h (law.mono fun t e => by rw [← e]; positivity)

/-- A regional countermodel. Any site budget large enough for a binary counter
can support lasting loss. The step may inspect the entire region. -/
theorem counter_orbit (b : ℕ → ℕ) (room : ∀ n, 2*n+1 < 2 ^ b n) :
    ∃ (step : Equiv.Perm (State Bool)) (s : State Bool),
      (∀ t : ℕ, (step^[t] s).1 = b t) ∧
      (∀ t : ℕ, 0 < t → step^[t] s ≠ s) := by
  classical
  let code (z : ℤ) := if z < 0 then 2*z.natAbs+1 else 2*z.natAbs
  let bits (k : ℕ) : Fin (2^k) ≃ (Fin k → Bool) := Fintype.equivOfCardEq (by simp)
  let pack (z : ℤ) : State Bool :=
    ⟨b z.natAbs, bits _ ⟨code z, by have := room z.natAbs; unfold code; split <;> omega⟩⟩
  let read (s : State Bool) := ((bits s.1).symm s.2).val
  have back (z : ℤ) : read (pack z) = code z := by simp [read, pack]
  have inj : Function.Injective pack := by
    intro x y h
    have eq := congrArg read h
    rw [back, back] at eq
    unfold code at eq
    split_ifs at eq <;> omega
  let f := Equiv.ofInjective pack inj
  let step := (Equiv.addRight (1 : ℤ)).extendDomain f
  have next (z : ℤ) : step (pack z) = pack (z+1) :=
    Equiv.Perm.extendDomain_apply_image _ f z
  have run (t : ℕ) : step^[t] (pack 0) = pack t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', ih, next, Nat.cast_succ]
  refine ⟨step, pack 0, fun t => ?_, fun t ht he => ?_⟩
  · rw [run]; simp [pack]
  · rw [run] at he
    have := inj he
    omega

/-- The logarithmic order in `ticks_bound` is attainable even with a predecessor
for every state. The lost predicate is equality with the initial record. -/
theorem logarithmic_loss :
    ∃ (step : Equiv.Perm (State Bool)) (s : State Bool),
      (∀ t : ℕ, (step^[t] s).1 = Nat.log 2 (2*t+1) + 1) ∧
      (∀ t : ℕ, 0 < t → step^[t] s ≠ s) :=
  counter_orbit _ fun _ => Nat.lt_pow_succ_log_self (by decide) _

/-- Exact local storage test. Count only jointly possible histories that must
remain distinguishable. The second output includes all export and scratch space.
Sufficiency concerns coding alone, with unrestricted local rearrangement. -/
theorem retention_iff (H A E : Type*) [Fintype H] [Fintype A] [Fintype E] (sites : ℕ) :
    Nonempty (H ↪ ((Fin sites → A) × E)) ↔
      Fintype.card H ≤ Fintype.card A ^ sites * Fintype.card E := by
  rw [Function.Embedding.nonempty_iff_card_le]
  simp

open E8Action.HomogeneousRouting E8Action.RecordSupply in
/-- **Exact repair forever uses one distinct address each tick.** After `t` ticks it has used `t` sites. -/
theorem sites_used {X A : Type*} [DecidableEq X] (o : X) (e : Equiv.Perm X) (r d : A) (hd : d ≠ r)
    (h : ∀ s : X → A × A, (∀ x, (s x).2 = r) → ∀ t, 1 ≤ t → (run o e t s o).1 = r) (t : ℕ) :
    ((Finset.range t).image fun m => (e ^ m) o).card = t := by
  have hopen := (forever_iff_open o e r d hd).mp h
  rw [Finset.card_image_of_injective, Finset.card_range]
  have key : ∀ m n, m < n → (e ^ m) o ≠ (e ^ n) o := fun m n hmn he => by
    refine hopen (n - m) (by omega) ((e ^ m).injective ?_)
    rw [← Equiv.Perm.mul_apply, ← pow_add, show m + (n - m) = n by omega, he]
  intro m n he
  rcases lt_trichotomy m n with hl | hl | hl
  · exact (key m n hl he).elim
  · exact hl
  · exact (key n m hl he.symm).elim

end E8Transitions.Region
