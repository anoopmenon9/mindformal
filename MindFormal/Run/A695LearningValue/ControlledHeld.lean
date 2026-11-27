import MindFormal.Run.A695LearningValue.ControlledPrefix

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Release induction derives the native focus pulse from prefix
comparisons and strict guard clearance. A prescribed control does not
supply a native pulse or a selected event. -/
theorem controlled_held_focus (G : PhysicalGlobalData N n T Λ) {H : ℝ≥0}
    (R : ControlledPath G.data H) (held : Option (Fin N)) {error : ℝ}
    (hcorr : ∀ a : ℝ≥0, a ≤ H →
      (∀ s ∈ Ico 0 (a : ℝ), G.pulse s = heldMode held) →
      ∀ t ∈ Icc 0 (a : ℝ), ‖G.state t - R.path.IccExtend H.coe_nonneg t‖ ≤ error)
    (margins : ∀ t ∈ Icc 0 (H : ℝ), ∀ y : PhysicalState N n T Λ,
      ‖y.val - R.path.IccExtend H.coe_nonneg t‖ ≤ error →
      ∀ i, (0 ≤ G.reads.guards true y i ↔ held = some i)) :
    ∀ t ∈ Icc 0 (H : ℝ),
      ‖G.state t - R.path.IccExtend H.coe_nonneg t‖ ≤ error ∧
      G.pulse t = heldMode held := by
  -- the pulse through the native schedule on [0,H]
  have hfield (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
      G.pulse t = nativeFocusPulse (G.native H true) t :=
    funext fun i ↦ physicalGlobal_native_focus_field G H t ht i
  have hguard (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ))
      (hclose : ‖G.state t - R.path.IccExtend H.coe_nonneg t‖ ≤ error) (i : Fin N) :
      (0 ≤ G.reads.guards true (G.realPath t) i ↔ held = some i) :=
    margins t ht (G.realPath t) hclose i
  have hpulse : ∀ t ∈ Icc 0 (H : ℝ), G.pulse t = heldMode held := by
    cases hheld : held with
    | none =>
      have hq := native_schedule_quiet (G.native H true) (fun t ht hbefore i ↦ by
        have hp : ∀ s ∈ Ico 0 t, G.pulse s = heldMode none := by
          intro s hs
          rw [hfield s ⟨hs.1, hs.2.le.trans ht.2⟩]
          funext k
          unfold nativeFocusPulse heldMode
          have hA : ¬ ∃ l s', (G.native H true |>.search l).event = some (s', k) ∧ s' ≤ s ∧
              s < s' + G.pause true := by
            rintro ⟨l, s', hl, hs', -⟩
            linarith [hbefore l s' k hl, hs.2]
          simp [hA]
        have hc := hcorr ⟨t, ht.1⟩ (show (⟨t, ht.1⟩ : ℝ≥0) ≤ H from ht.2)
          (by rw [hheld]; exact hp) t ⟨ht.1, le_rfl⟩
        have := hguard t ht hc i
        rw [hheld] at this
        exact lt_of_not_ge fun h ↦ by simpa using this.mp h)
      intro t ht
      rw [hfield t ht]
      exact native_schedule_quiet_pulse _ hq t
    | some j =>
      have hp0 := G.pause_pos true
      have hsel := native_schedule_held (G.native H true) j (fun m hm hprev ↦ by
        have hmH : (0 : ℝ) ≤ (m : ℝ) * G.pause true := by positivity
        have hp : ∀ s ∈ Ico 0 ((m : ℝ) * G.pause true), G.pulse s = heldMode (some j) := by
          intro s hs
          rw [hfield s ⟨hs.1, hs.2.le.trans hm⟩]
          exact native_schedule_held_pulse _ j hprev hs.1 hs.2
        have hc := hcorr ⟨(m : ℝ) * G.pause true, hmH⟩ (show (⟨_, hmH⟩ : ℝ≥0) ≤ H from hm)
          (by rw [hheld]; exact hp) _ ⟨hmH, le_rfl⟩
        have hg := hguard _ ⟨hmH, hm⟩ hc
        rw [hheld] at hg
        refine ⟨(hg j).mpr rfl, fun i hij ↦ lt_of_not_ge fun h ↦ hij ?_⟩
        exact (Option.some.inj ((hg i).mp h)).symm)
      intro t ht
      rw [hfield t ht]
      set m := ⌊t / G.pause true⌋₊ + 1 with hm
      have htm : t < (m : ℝ) * G.pause true := by
        have := Nat.lt_floor_add_one (t / G.pause true)
        have h2 : t / G.pause true * G.pause true < (m : ℝ) * G.pause true := by
          apply mul_lt_mul_of_pos_right _ hp0
          rw [hm]; push_cast; exact this
        rwa [div_mul_cancel₀ t hp0.ne'] at h2
      refine native_schedule_held_pulse _ j (fun k hk ↦ hsel k ?_) ht.1 htm
      have hkf : k ≤ ⌊t / G.pause true⌋₊ := by omega
      have h1 : (k : ℝ) ≤ t / G.pause true :=
        (Nat.cast_le.mpr hkf).trans (Nat.floor_le (div_nonneg ht.1 hp0.le))
      calc (k : ℝ) * G.pause true ≤ t / G.pause true * G.pause true :=
            mul_le_mul_of_nonneg_right h1 hp0.le
        _ = t := div_mul_cancel₀ t hp0.ne'
        _ ≤ H := ht.2
  intro t ht
  refine ⟨hcorr H le_rfl (fun s hs ↦ hpulse s ⟨hs.1, hs.2.le⟩) t ht, hpulse t ht⟩


end
end MindFormal.A695LearningValue
