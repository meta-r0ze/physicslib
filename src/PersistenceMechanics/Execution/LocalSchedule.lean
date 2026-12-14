import PersistenceMechanics.Execution.InducedWhole

/-! A schedule is local metadata of one execution. A role is an instruction,
not a second part. The full product tests all cursor/payload combinations. -/
namespace PersistenceMechanics.ReversibleEncoding.LocalSchedule

variable {T X C D : Type*} (next : T → T) (act : T → X → X)

def step (s : T × X) : T × X := (next s.1, act s.1 s.2)

/-- Exact test for compressing the cursor. On each merged pair both the
successor codes and the observable actions must agree. -/
theorem compress_iff [Nonempty X] (q : X → C) (code : T → D)
    (localRule : ∀ t, Lumpable (act t) q) :
    Lumpable (step next act) (Prod.map code q) ↔
      ∀ t u, code t = code u →
        code (next t) = code (next u) ∧ ∀ x, q (act t x) = q (act u x) := by
  constructor
  · intro h t u e
    have same (x : X) := h (t,x) (u,x) (Prod.ext e rfl)
    exact ⟨congrArg Prod.fst (same (Classical.arbitrary X)),
      fun x => congrArg Prod.snd (same x)⟩
  · rintro h ⟨t,x⟩ ⟨u,y⟩ e
    obtain ⟨hn,ha⟩ := h t u (congrArg Prod.fst e)
    exact Prod.ext hn ((ha x).trans (localRule u x y (congrArg Prod.snd e)))

theorem clocked (q : X → C) (localRule : ∀ t, Lumpable (act t) q) :
    Lumpable (step next act) (Prod.map id q) := by
  rintro ⟨t,x⟩ ⟨u,y⟩ e
  have h : t = u := congrArg Prod.fst e
  subst u
  exact Prod.ext rfl (localRule t x y (congrArg Prod.snd e))

end PersistenceMechanics.ReversibleEncoding.LocalSchedule

namespace PersistenceMechanics.ReversibleEncoding.LocalSchedule

/-- On a prime cycle every deterministic clock quotient is faithful or constant.
This concerns cursor-only codes, not encodings jointly dependent on the payload. -/
theorem prime_clock {p : ℕ} [Fact p.Prime] {D : Type*} (code : ZMod p → D)
    (succ : ∀ t u, code t = code u → code (t+1) = code (u+1))
    (different : ∃ a b, code a ≠ code b) : Function.Injective code := by
  intro t u e
  by_contra h
  have shift (n : ℕ) : code (t+n) = code (u+n) := by
    induction n with
    | zero => simpa using e
    | succ n ih => simpa [add_assoc] using succ _ _ ih
  have period (x : ZMod p) : code x = code (x+(u-t)) := by
    have hs := shift (x-t).val
    rw [ZMod.natCast_zmod_val, show t+(x-t) = x by abel,
      show u+(x-t) = x+(u-t) by abel] at hs
    exact hs
  obtain ⟨a,b,hab⟩ := different
  have multiples (n : ℕ) : code a = code (a+n*(u-t)) := by
    induction n with
    | zero => simp
    | succ n ih => simpa [add_mul, add_assoc] using ih.trans (period (a+n*(u-t)))
  apply hab
  have hm := multiples ((b-a)/(u-t)).val
  rwa [ZMod.natCast_zmod_val, div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h)),
    add_sub_cancel] at hm

end PersistenceMechanics.ReversibleEncoding.LocalSchedule
