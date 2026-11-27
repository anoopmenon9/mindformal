import MindFormal.Chapters.Ch11.Identities
import MindFormal.Run.A641Practice.Writers
import MindFormal.Tools.A630PaperPrograms.HeldRow
import MindTag

set_option linter.style.header false

namespace MindFormal.A630PaperPrograms
noncomputable section
open scoped BigOperators

variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

def balancedRows (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) : Prop :=
  ∀ i,
    (0 < mindActivity s i → ∀ j, mindRelation s i j =
      ((1 - d.β) * d.drive (u i) (q i) (mindValue s i) + d.β * mindActivity s i) /
        (d.β * mindActivity s i + (1 - d.β) * presenceLoad d s) *
          d.presence (mindTrace s j)) ∧
    (mindActivity s i = 0 → (∀ j, d.presence (mindTrace s j) = 0) ∨
      ∑ j, mindRelation s i j * mindActivity s j = d.drive (u i) (q i) (mindValue s i))

theorem balancedRows_iff {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) :
    balancedRows I.drift u q s ↔ ∀ i j, structuralBracket I.drift u q s i j = 0 := by
  have hL : 0 ≤ presenceLoad I.drift s := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (A.presence_nonnegative _ (hs.2 j)) (hs.1 j)
  constructor
  · intro h i
    rcases lt_or_eq_of_le (hs.1 i) with hi | hi
    · exact (active_row_balance I.drift u q s i A.binding_positive A.binding_lt_one hi hL).mpr
        ((h i).1 hi)
    · exact (inactive_row_balance I.drift u q s i A.binding_lt_one hi.symm).mpr
        ((h i).2 hi.symm)
  · intro h i
    exact ⟨fun hi ↦ (active_row_balance I.drift u q s i A.binding_positive
      A.binding_lt_one hi hL).mp (h i), fun hi ↦
        (inactive_row_balance I.drift u q s i A.binding_lt_one hi).mp (h i)⟩

/-- 25.10.6, TM2.8. P: an admitted complete drift, physical state,
unit value horizons and identity vector response, as in TM2.2. H: one
presence is positive. C: zero continuous drift is exactly the joint
activity, D4, complete two-writer row and delivered-vector balance.
Inactive receivers retain both compatible cases. Gain cancels only in
this instantaneous equality. IV pulses and V's returned input still
enter q and u; a fixed hybrid mode additionally has to reproduce those
inputs. This asserts neither a settled running computer nor a stationary
law, a balance of noisy means, or deletion of the activity reflection. -/
@[clause "25.10" 6]
theorem result_25_10_6_L635 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s)
    (hτ : ∀ a, I.τ a = 1) (hk : ∀ v, I.response v = v)
    (hp : ∃ i, 0 < I.presence (mindTrace s i)) :
    (assembledDrift I.drift u q s = 0 ↔
      (∀ i, mindActivity s i =
        normalizedTarget I.drift.activity.σ I.drift.activity.g (assembledInputs I.drift u q s) i) ∧
      (∀ i l, mindTrace s i l = mindActivity s i) ∧
      balancedRows I.drift u q s ∧
      (∀ a b, ∑ j, I.presence (mindTrace s j) * mindValue s j b a = I.drift.reward u b)) := by
  have hk₀ : ∀ v, I.response v = 0 ↔ v = 0 := fun v ↦ by rw [hk]
  have hpoint := A641Practice.full_point_balance I.drift u q s A.rate_positive
    A.learning_positive (A.gain_positive _ (fun _ _ ↦ abs_nonneg _))
  constructor
  · intro hz
    obtain ⟨hx, hr, hW, _⟩ := hpoint.mp hz
    refine ⟨hx, hr, (balancedRows_iff A u q s hs).mpr hW, ?_⟩
    have hv := (Page.value_balance_iff A u q s hr hp hk₀).mp
      (fun i b a ↦ congrFun hz (.inr (.inr (.inl (i, b, a)))))
    simpa only [hτ, one_mul] using hv
  · rintro ⟨hx, hr, hW, hv⟩
    have hw := (balancedRows_iff A u q s hs).mp hW
    have hv' := (Page.value_balance_iff A u q s hr hp hk₀).mpr
      (by simpa only [hτ, one_mul] using hv)
    funext c
    rcases c with ⟨i, j⟩ | (i | (⟨i, b, a⟩ | ⟨i, l⟩))
    · change assembledDrift I.drift u q s (.inl (i, j)) = 0
      rw [relation_drift_eq, hw, mul_zero]
    · change I.drift.activity.ν * (_ - mindActivity s i) = 0
      rw [← hx i, sub_self, mul_zero]
    · exact hv' i b a
    · change I.rate l * (mindActivity s i - mindTrace s i l) = 0
      rw [hr, sub_self, mul_zero]

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- 25.10.7, TM2.9. P: one row with activity, presence, drive and
positive gain held constant and innovations suppressed. H: active
receiver, positive presence load and 0<beta<1. C: the rank-one map is a
projector and the displayed two-mode curve starts at any prescribed row
and solves the full row equation. Both decay rates are positive. These
holds are part of this comparison; they are not asserted of the native
computer or obtained by substituting an integrated gain in a changing row. -/
@[clause "25.10" 7]
theorem result_25_10_7_L635 {C : Type*} [Fintype C]
    (presence x w₀ : C → ℝ) (m β receiver input : ℝ)
    (hm : 0 < m) (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < receiver)
    (hS : 0 < load presence x) :
    (∀ w, project presence x (project presence x w) = project presence x w) ∧
    heldRow m β receiver input presence x w₀ 0 = w₀ ∧
    (∀ t, HasDerivAt (heldRow m β receiver input presence x w₀)
      (m • rowRhs β receiver input presence x
        (heldRow m β receiver input presence x w₀ t)) t) ∧
    0 < m * β * receiver ∧ 0 < m * damping β receiver presence x := by
  have hd : 0 < damping β receiver presence x :=
    add_pos (mul_pos hβ hr) (mul_pos (sub_pos.mpr hβ₁) hS)
  exact ⟨fun w ↦ project_idempotent presence x w hS.ne',
    heldRow_zero m β receiver input presence x w₀,
    heldRow_hasDerivAt m β receiver input presence x w₀ hS.ne' hd.ne',
    mul_pos (mul_pos hm hβ) hr, mul_pos hm hd⟩

end
end MindFormal.A630PaperPrograms
