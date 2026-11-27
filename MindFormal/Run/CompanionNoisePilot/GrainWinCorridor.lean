import MindFormal.Run.CompanionNoisePilot.GrainReference
import MindFormal.Run.CompanionNoisePilot.GrainFirstEvent
import MindFormal.Run.AccessibleOutcome.Price
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Full native transfer of the constructed value corridor. The comparison
uses every coarse I--III/D4 coordinate and normal reflection; fixed-history
transport identifies the fine quiet response. Simultaneous focus/action is
allowed, and the actual positive-time first winner is a conclusion. -/
theorem grain_win_corridor
    {F : PhysicalCouplingData ((⟨1, by norm_num⟩ : ℝ≥0) : ℝ) 2 2 Unit Unit}
    {C : PhysicalCouplingData ((⟨1, by norm_num⟩ : ℝ≥0) : ℝ) 1 2 Unit Unit}
    (P : GrainPair F C) {x w U : ℝ} {z : Fin 2 → ℝ}
    (S : GrainReferenceData C x w z U) (hx : 0 < x) (hU : 0 ≤ U)
    (hz : ∀ j, x + z j < 1) (i : Fin 2)
    {c dw : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 4)
    (hcgap : ∀ j, 4 * c ≤ 1 - (x + z j)) (hdw : 0 ≤ dw)
    (hdriver : ∀ t, ‖C.driver t - grainReference C hx.le w z i t‖ ≤ dw)
    (hclose : 2 * dw * Real.exp (2 *
      (fullBoxLipschitz C.data C.regular (2 * U) (‖grainProposal x w z i‖ + c) : ℝ) *
        (⟨1, by norm_num⟩ : ℝ≥0)) < c) :
    ∃ t ∈ Ioc (0 : ℝ) 1, ((F.observe F.coupledPath false).search 0).event = some (t,i) := by
  let y := grainProposal x w z i
  have hquiet := AccessibleOutcome.quiet_corridor (H := (⟨1, by norm_num⟩ : ℝ≥0)) C y
    (grainProposal_physical hx.le w z i)
    ((grainProposal_zero x w z i).trans S.start.symm)
    (show 0 ≤ 2 * U by positivity) (norm_nonneg y) hc hdw
    (by
      intro s _
      calc
        ‖C.world.input (emptyHistory (Fin 1)) s‖ = ‖fun _ : Fin 1 ↦ 2 * U‖ :=
          congrArg norm (congrFun S.empty_input s)
        _ ≤ 2 * U := by simp [Real.norm_eq_abs,abs_of_nonneg hU])
    (fun t ↦ ContinuousMap.norm_coe_le_norm y t) hdriver hclose
  have hscores (t : HorizonTime ((⟨1, by norm_num⟩ : ℝ≥0) : ℝ)) (j : Fin 2) :
      |fineGrainReads.scores false (F.physicalPath (AccessibleOutcome.emptyClocks 2) t) j -
        (x + z j + if j = i then (2 - x - z j) * (t : ℝ) else 0)| < 2 * c := by
    rw [grain_empty_score P,← grainProposal_score x w z i j t]
    exact (grainLiftScore_close _ _ j).trans_lt
      (mul_lt_mul_of_pos_left (hquiet t).2 (by norm_num))
  have hrival : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, j ≠ i →
      F.flow.guard false ((F.flow.path (AccessibleOutcome.emptyClocks 2)).IccExtend
        F.horizon_nonneg s) j < 0 := by
    intro s hs j hji
    let t : HorizonTime ((⟨1, by norm_num⟩ : ℝ≥0) : ℝ) := ⟨s,hs⟩
    have hb := (abs_lt.mp (hscores t j)).2
    rw [ite_eq_right hji,add_zero] at hb
    change F.guard false ((F.physicalPath (AccessibleOutcome.emptyClocks 2)).IccExtend
      F.horizon_nonneg s) j < 0
    rw [show (F.physicalPath (AccessibleOutcome.emptyClocks 2)).IccExtend
      F.horizon_nonneg s = F.physicalPath (AccessibleOutcome.emptyClocks 2) t from
      (show Set.IccExtend F.horizon_nonneg
        (F.physicalPath (AccessibleOutcome.emptyClocks 2)) (t : ℝ) =
          F.physicalPath (AccessibleOutcome.emptyClocks 2) t from
        Set.IccExtend_val F.horizon_nonneg
          (F.physicalPath (AccessibleOutcome.emptyClocks 2)) t),P.fine_guard]
    change fineGrainReads.scores false
      (F.physicalPath (AccessibleOutcome.emptyClocks 2) t) j - 1 < 0
    linarith [hcgap j]
  have hwin : 0 ≤ F.flow.guard false ((F.flow.path (AccessibleOutcome.emptyClocks 2)).IccExtend
      F.horizon_nonneg (1 : ℝ)) i := by
    let t : HorizonTime ((⟨1, by norm_num⟩ : ℝ≥0) : ℝ) := ⟨1,by norm_num,le_rfl⟩
    have hb := (abs_lt.mp (hscores t i)).1
    simp only [ite_true,mul_one,show (t : ℝ) = 1 from rfl] at hb
    change 0 ≤ F.guard false ((F.physicalPath (AccessibleOutcome.emptyClocks 2)).IccExtend
      F.horizon_nonneg 1) i
    rw [show (F.physicalPath (AccessibleOutcome.emptyClocks 2)).IccExtend
      F.horizon_nonneg 1 = F.physicalPath (AccessibleOutcome.emptyClocks 2) t from
      (show Set.IccExtend F.horizon_nonneg
        (F.physicalPath (AccessibleOutcome.emptyClocks 2)) (t : ℝ) =
          F.physicalPath (AccessibleOutcome.emptyClocks 2) t from
        Set.IccExtend_val F.horizon_nonneg
          (F.physicalPath (AccessibleOutcome.emptyClocks 2)) t),P.fine_guard]
    change 0 ≤ fineGrainReads.scores false
      (F.physicalPath (AccessibleOutcome.emptyClocks 2) t) i - 1
    linarith
  obtain ⟨t,ht,he⟩ := simultaneous_first_label F.flow F.coupledHistory
    (physical_coupled_history_spec F) (by
      intro s j hs
      change 0 ≤ F.guard true s j at hs
      change 0 ≤ F.guard false s j
      rw [P.fine_guard] at hs ⊢
      exact (fineGrain_qualification s j false).mpr ((fineGrain_qualification s j true).mp hs))
    i hrival hwin
  have hstart (j : Fin 2) : F.guard false F.start j < 0 := by
    rw [P.fine_guard]
    change mindActivity F.start.val j + (mindValue F.start.val j 0 () -
      mindValue F.start.val j 1 ()) / 2 - 1 < 0
    rw [P.start,S.start]
    fin_cases j
    · change (1 / 2) * (2 * x) + (1 * z 0 - (-1) * z 0) / 2 - 1 < 0
      linarith [hz 0]
    · change (1 / 2) * (2 * x) + ((-1) * (-z 1) - 1 * (-z 1)) / 2 - 1 < 0
      linarith [hz 1]
  exact ⟨t,⟨AccessibleOutcome.first_event_positive F hstart ht.1 he,ht.2⟩,he⟩

end
end MindFormal.CompanionNoisePilot
