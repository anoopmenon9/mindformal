import MindFormal.Run.GroupsWorld.CompleteRecord
import MindFormal.Equations.NativeRaceCertificate
set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! Source race margins imply actual native marks. Releases include both
the entering refractory clock and the last native hit. A quiet reverse
label is excluded from every recorded slot, with no ellipticity premise. -/

namespace MindFormal.GroupsWorld.ObservedContinuation
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)

def nativeGuard (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool) : ℝ → Fin (N a) → ℝ :=
  fun t ↦ (r.member a).reads.guards c
    ((retractPath (processPath (r.continuous a) H ω)).IccExtend H.coe_nonneg t)

def nativeScore (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool) : ℝ → Fin (N a) → ℝ :=
  fun t ↦ (r.member a).reads.scores c
    ((retractPath (processPath (r.continuous a) H ω)).IccExtend H.coe_nonneg t)

def nativeSchedule (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool) :=
  carriedPathSchedule (r.member a).reads (r.member a).pause (r.pause_positive a)
    (r.release a ω) H.coe_nonneg (processPath (r.continuous a) H ω) c

def nativeRelease (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool) (k : ℕ) : ℝ :=
  max ((r.nativeSchedule H ω a c).release k) (r.release a ω c)

def nativeSearch (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool) (k : ℕ) :
    NativeSearch (r.nativeGuard H ω a c) (r.nativeScore H ω a c)
      (r.nativeRelease H ω a c k) H :=
  ((r.nativeSchedule H ω a c).search k).fromResidual (r.release a ω c)
    (fun i ↦ (show Continuous (fun t ↦ r.nativeGuard H ω a c t i) from by
      unfold nativeGuard
      fun_prop).continuousOn)

theorem native_record_slot (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool) (k : ℕ) :
    (r.records H ω a c).val.val k =
      match (r.nativeSearch H ω a c k).event with
      | none => emptyActionSlot (Fin (N a)) | some p => (p.1, Sum.inl p.2) := by
  change (carriedPathRecord (r.member a).reads (r.member a).pause
    (r.pause_positive a) (r.release a ω) H.coe_nonneg
    (processPath (r.continuous a) H ω) c).val k = _
  rw [carriedPathRecord_val]
  have he : (r.nativeSearch H ω a c k).event =
      ((r.nativeSchedule H ω a c).search k).event := rfl
  rw [he]
  have hs := native_schedule_events_unique
    (carriedPathSchedule (r.member a).reads (r.member a).pause
      (r.pause_positive a) (r.release a ω) H.coe_nonneg
      (processPath (r.continuous a) H ω) c) (r.nativeSchedule H ω a c) k
  rw [hs]
  cases ((r.nativeSchedule H ω a c).search k).event <;> rfl

/-- These are the source's before-first, awareness/qualification, rival,
and release inequalities on the actual continuing path, including all writers. -/
structure RaceMargin (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool) (k : ℕ)
    (w : Fin (N a)) (L U : ℝ) : Prop where
  released : r.nativeRelease H ω a c k ≤ U
  deadline : U ≤ H
  before : ∀ t, r.nativeRelease H ω a c k ≤ t → t < L →
    ∀ j, r.nativeGuard H ω a c t j < 0
  qualifies : 0 ≤ r.nativeGuard H ω a c U w
  dominates : ∀ t ∈ Icc L U, ∀ j, j ≠ w → 0 ≤ r.nativeGuard H ω a c t j →
    0 ≤ r.nativeGuard H ω a c t w ∧ r.nativeScore H ω a c t j < r.nativeScore H ω a c t w

theorem RaceMargin.native_mark {H : ℝ≥0} {ω : Ω} {a : A} {c : Bool} {k : ℕ}
    {w : Fin (N a)} {L U : ℝ} (h : r.RaceMargin H ω a c k w L U) :
    ∃ t ∈ Icc L U, (r.records H ω a c).val.val k = (t, Sum.inl w) := by
  obtain ⟨t, ht, he⟩ := native_first_certificate (r.nativeSearch H ω a c k) w
    h.released h.deadline h.before h.qualifies h.dominates
  exact ⟨t, ht, by rw [r.native_record_slot, he]⟩

theorem native_defers (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool) (k : ℕ)
    (h : ∀ t ∈ Icc (r.nativeRelease H ω a c k) H, ∀ j, r.nativeGuard H ω a c t j < 0) :
    (r.records H ω a c).val.val k = emptyActionSlot (Fin (N a)) := by
  rw [r.native_record_slot, native_deferral_certificate (r.nativeSearch H ω a c k) h]

/-- A strict guard barrier excludes a reverse assent at every native
index. It does not delete an invalid mark or assume the desired owner. -/
theorem native_label_absent (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool) (w : Fin (N a))
    (hquiet : ∀ t ∈ Icc 0 (H : ℝ), r.nativeGuard H ω a c t w < 0) :
    ∀ k, ((r.records H ω a c).val.val k).2 ≠ Sum.inl w := by
  intro k hl
  rw [r.native_record_slot] at hl
  cases he : (r.nativeSearch H ω a c k).event with
  | none => simp [he, emptyActionSlot] at hl
  | some p =>
    simp only [he, Sum.inl.injEq] at hl
    have ht := (r.nativeSearch H ω a c k).attained p.1 p.2 he
    have h0 : 0 ≤ p.1 := (r.release a ω c).coe_nonneg.trans
      ((le_max_right _ _).trans ht.1)
    exact (not_lt_of_ge (hl ▸ ht.2.2)) (hquiet p.1 ⟨h0, ht.2.1⟩)

end
end MindFormal.GroupsWorld.ObservedContinuation
