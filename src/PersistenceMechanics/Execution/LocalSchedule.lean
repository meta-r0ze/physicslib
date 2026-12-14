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
