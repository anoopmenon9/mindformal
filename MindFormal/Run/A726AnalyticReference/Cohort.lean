import MindFormal.Run.A726AnalyticReference.Reference
import MindFormal.Run.PhysicalNativeReads
import MindFormal.Tools.A595Carried.Cohort

set_option linter.style.header false
set_option linter.style.longLine false

/-!
G19's fixed-cohort average (RC9.10). The cohort differs only in an awareness threshold α, uniform
on [α_lo, α_hi], entering EQUATIONS' IV guard; all other functions, the start and the received
stream are common. Where every member is in the same analytic native-release corner, every member's
reference is the same evaluated path with the same native records. If the computed target is at
least the target activity throughout the cue test, that activity is nondecreasing there, a member
recalls exactly when α is at most the evaluated test endpoint, and the reference population recall
is the clipped uniform mass [(x̄_i^end - α_lo)/(α_hi - α_lo)]_{[0,1]}.
-/

namespace MindFormal.A726AnalyticReference
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- An activity whose complete target is at least itself on [a, b] is nondecreasing there. -/
theorem learningReference_activity_monotone {d : MindDriftData (Fin N) n T Λ} {H' : ℝ≥0}
    (R : LearningReference d H') (i : Fin N) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ H')
    (htarget : ∀ s ∈ Icc a b, R.path.IccExtend H'.coe_nonneg s (.inr (.inl i)) ≤ R.target i s) :
    MonotoneOn (fun t ↦ R.path.IccExtend H'.coe_nonneg t (.inr (.inl i))) (Icc a b) := by
  obtain ⟨hint, hfree, _⟩ := learningReference_activity_reflected R i
  have hpath := learningReference_floor_inactive R
  have hx : ∀ t (ht : t ∈ Icc 0 (H' : ℝ)), R.path.IccExtend H'.coe_nonneg t (.inr (.inl i)) =
      R.start.val (.inr (.inl i)) + ∫ s in (0 : ℝ)..t, d.activity.ν * (R.target i s -
        (pathCoordinate R.path (.inr (.inl i))).IccExtend H'.coe_nonneg s) := by
    intro t ht
    rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem H'.coe_nonneg _ ht]
    have e : R.path ⟨t, ht⟩ = R.free ⟨t, ht⟩ := by rw [hpath]
    rw [e]
    exact hfree ⟨t, ht⟩
  intro t1 ht1 t2 ht2 h12
  have h1 : t1 ∈ Icc 0 (H' : ℝ) := ⟨ha.trans ht1.1, ht1.2.trans hb⟩
  have h2 : t2 ∈ Icc 0 (H' : ℝ) := ⟨ha.trans ht2.1, ht2.2.trans hb⟩
  simp only
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (by rw [uIcc_of_le h1.1, uIcc_of_le H'.coe_nonneg]; exact Icc_subset_Icc le_rfl h1.2))
    (hint.mono_set (by rw [uIcc_of_le h12, uIcc_of_le H'.coe_nonneg]; exact Icc_subset_Icc h1.1 h2.2))
  rw [hx t1 h1, hx t2 h2, ← hsplit]
  have hnn : 0 ≤ ∫ s in t1..t2, d.activity.ν * (R.target i s -
      (pathCoordinate R.path (.inr (.inl i))).IccExtend H'.coe_nonneg s) := by
    refine intervalIntegral.integral_nonneg h12 fun s hs ↦ ?_
    exact mul_nonneg d.activity.ν_pos.le (sub_nonneg.mpr (htarget s ⟨ht1.1.trans hs.1, hs.2.trans ht2.2⟩))
  linarith

/-- D with EQUATIONS' native IV/V reads Rd (true: the focus guard and attention score, false: the
masked action guard and output score). -/
def withReads (D : PhysicalCouplingData H N n T Λ) (Rd : PhysicalNativeReads N n T) :
    PhysicalCouplingData H N n T Λ :=
  { D with guard := fun c ↦ Rd.guards (Λ := Λ) c, score := fun c s ↦ Rd.scores (Λ := Λ) c s }

/-- The cohort member at awareness threshold α: everything common, the awareness bar α. -/
def cohortMember (D : PhysicalCouplingData H N n T Λ) (Rd : PhysicalNativeReads N n T) (α : ℝ) :
    PhysicalCouplingData H N n T Λ :=
  withReads D { Rd with awarenessBar := α }

/-- **RC9.10, the fixed-cohort reference recall average.** Every member of the awareness-threshold
cohort in the same analytic corner has the same evaluated reference and native records; if the
computed target is at least the target activity through the cue test [t*, t* + H], that activity is
nondecreasing there; member α recalls (its target activity reaches α at least once in the test,
onset included) exactly when α ≤ x̄_i^end; and the cohort's uniform average is
[(x̄_i^end - α_lo)/(α_hi - α_lo)]_{[0,1]}. -/
theorem cohort_reference {D : PhysicalCouplingData H N n T Λ} (hD : D.driver = 0)
    (Rd : PhysicalNativeReads N n T) {C : CornerData N n T Λ} {lo hi : ℝ} (hlohi : lo < hi)
    (hC : ∀ α ∈ Icc lo hi, AnalyticCorner (cohortMember D Rd α) C) (i : Fin N) {ts Ht : ℝ}
    (hts : 0 ≤ ts) (hHt : 0 ≤ Ht) (htest : ts + Ht ≤ H)
    (htarget : ∀ t ∈ Icc ts (ts + Ht), mindActivity (C.path t) i ≤
      normalizedTarget D.data.activity.σ D.data.activity.g
        (assembledInputs D.data (D.world.input (C.clocks D.pause D.pause_pos false).val t)
          (historyPulse (D.pause true) (C.clocks D.pause D.pause_pos true).val t) (C.path t)) i) :
    (∀ α ∈ Icc lo hi, (cohortMember D Rd α).coupledHistory = C.clocks D.pause D.pause_pos ∧
      ∀ t ∈ Icc 0 H, (physicalPathValue (cohortMember D Rd α).coupledPath).IccExtend
        D.horizon_nonneg t = C.path t) ∧
    MonotoneOn (fun t ↦ mindActivity (C.path t) i) (Icc ts (ts + Ht)) ∧
    (∀ α ∈ Icc lo hi, (∃ t ∈ Icc ts (ts + Ht), α ≤ mindActivity
        ((physicalPathValue (cohortMember D Rd α).coupledPath).IccExtend D.horizon_nonneg t) i) ↔
      α ≤ mindActivity (C.path (ts + Ht)) i) ∧
    volume.real {α | α ∈ Icc lo hi ∧ ∃ t ∈ Icc ts (ts + Ht), α ≤ mindActivity
        ((physicalPathValue (cohortMember D Rd α).coupledPath).IccExtend D.horizon_nonneg t) i} /
        (hi - lo) =
      max 0 (min 1 ((mindActivity (C.path (ts + Ht)) i - lo) / (hi - lo))) := by
  have hmem : ∀ α ∈ Icc lo hi, (cohortMember D Rd α).coupledHistory = C.clocks D.pause D.pause_pos ∧
      ∀ t ∈ Icc 0 H, (physicalPathValue (cohortMember D Rd α).coupledPath).IccExtend
        D.horizon_nonneg t = C.path t := fun α hα ↦
    have hDα : (cohortMember D Rd α).driver = 0 := hD
    ⟨(corner_reference hDα (hC α hα)).1, (corner_reference hDα (hC α hα)).2.2⟩
  have hlo : lo ∈ Icc lo hi := ⟨le_rfl, hlohi.le⟩
  -- the member at lo as a verified reference with the listed records
  set M := cohortMember D Rd lo
  set h := C.clocks D.pause D.pause_pos
  have hM : M.driver = 0 := hD
  set Rf := responseReference M hM h
  have hRf : ∀ t ∈ Icc 0 H, Rf.path.IccExtend (NNReal.coe_nonneg ⟨H, D.horizon_nonneg⟩) t = C.path t := by
    intro t ht
    obtain ⟨hh, hp⟩ := hmem lo hlo
    rw [← hp t ht]
    change (M.response h).IccExtend _ t = (physicalPathValue (M.physicalPath M.coupledHistory)).IccExtend _ t
    rw [hh]
    rfl
  have hwin : Icc ts (ts + Ht) ⊆ Icc 0 H := Icc_subset_Icc hts htest
  have hmono : MonotoneOn (fun t ↦ mindActivity (C.path t) i) (Icc ts (ts + Ht)) := by
    have h := learningReference_activity_monotone Rf i hts htest fun s hs ↦ by
      have hs0 := hwin hs
      simp only [LearningReference.target, hRf s hs0]
      exact htarget s hs
    intro t1 ht1 t2 ht2 h12
    have := h ht1 ht2 h12
    simp only [hRf t1 (hwin ht1), hRf t2 (hwin ht2)] at this
    exact this
  have hend : ts + Ht ∈ Icc ts (ts + Ht) := ⟨by linarith, le_rfl⟩
  have hrecall : ∀ α ∈ Icc lo hi, (∃ t ∈ Icc ts (ts + Ht), α ≤ mindActivity
        ((physicalPathValue (cohortMember D Rd α).coupledPath).IccExtend D.horizon_nonneg t) i) ↔
      α ≤ mindActivity (C.path (ts + Ht)) i := by
    intro α hα
    constructor
    · rintro ⟨t, ht, hle⟩
      rw [(hmem α hα).2 t (hwin ht)] at hle
      exact hle.trans (hmono ht hend ht.2)
    · intro hle
      exact ⟨ts + Ht, hend, by rw [(hmem α hα).2 _ (hwin hend)]; exact hle⟩
  refine ⟨hmem, hmono, hrecall, ?_⟩
  have hset : {α | α ∈ Icc lo hi ∧ ∃ t ∈ Icc ts (ts + Ht), α ≤ mindActivity
      ((physicalPathValue (cohortMember D Rd α).coupledPath).IccExtend D.horizon_nonneg t) i} =
      Icc lo hi ∩ Iic (mindActivity (C.path (ts + Ht)) i) := by
    ext α
    simp only [mem_ofPred_eq, mem_inter_iff, mem_Iic]
    exact ⟨fun ⟨hα, he⟩ ↦ ⟨hα, (hrecall α hα).mp he⟩, fun ⟨hα, he⟩ ↦ ⟨hα, (hrecall α hα).mpr he⟩⟩
  rw [hset]
  exact A595Carried.uniform_cohort hlohi

end
end MindFormal.A726AnalyticReference
