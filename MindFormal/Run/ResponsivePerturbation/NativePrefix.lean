import MindFormal.Run.PhysicalGlobalNative

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The native first focus fixes the pulse until its own next release. -/
namespace MindFormal.ResponsivePerturbation
noncomputable section
open Set
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- This interval follows from the refractory separation of the native
records; no externally held pulse or calendar is supplied. -/
theorem first_focus_pulse (R : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (w : Fin N) (hfirst : ((R.native H true).search 0).event = some (0,w))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) (hp : t < R.pause true) (i : Fin N) :
    R.pulse t i = if i = w then 1 else 0 := by
  classical
  rw [physicalGlobal_native_focus_field R H t ht i]
  unfold nativeFocusPulse
  have he : (∃ k s, ((R.native H true).search k).event = some (s,i) ∧
      s ≤ t ∧ t < s+R.pause true) ↔ i = w := by
    constructor
    · rintro ⟨k,s,hk,hst,_⟩
      cases k with
      | zero =>
        have hh := Option.some.inj (hk.symm.trans hfirst)
        exact congrArg Prod.snd hh
      | succ k =>
        have hh := native_event_separated (R.native H true)
          (Nat.succ_pos k) hfirst hk
        exfalso
        linarith
    · intro hi
      subst i
      exact ⟨0,0,hfirst,ht.1,by simpa using hp⟩
  rw [he]
  split_ifs <;> rfl

end
end MindFormal.ResponsivePerturbation
