import MindFormal.Chapters.Ch07.A595Carried.CT1CalendarApprox

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory CoholdingExample ConceptPreparation
open scoped NNReal BigOperators

variable {N : ℕ}

/-- The same physical blank and view pulse follows every preparation.
Their two units of elapsed time are included in the bank and price. -/
def finishedPhases (m : ℝ) (bs : List (TrainingBlock N)) (z : Fin N → ℝ) :
    List (CalendarPhase N) :=
  ⟨totalDose bs/m+1,1,z⟩::⟨totalDose bs/m,1,0⟩::planPhases m bs

def finishedActivity (m : ℝ) (bs : List (TrainingBlock N)) (z : Fin N → ℝ) :=
  rampCalendar (finishedPhases m bs z)

theorem finished_levels (m : ℝ) (bs : List (TrainingBlock N)) (z : Fin N → ℝ)
    (hz : ∀ i,z i ∈ Icc 0 1) :
    ∀ p ∈ finishedPhases m bs z,∀ i,p.level i ∈ Icc 0 1 := by
  intro p hp i
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hz i
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨le_rfl,zero_le_one⟩
  exact planPhases_levels m bs p hp i

theorem finished_valid {m : ℝ} (hm : 0 < m) (bs : List (TrainingBlock N)) (z : Fin N → ℝ) :
    ∀ p ∈ finishedPhases m bs z,0 < p.duration ∧ 0 ≤ p.start := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨by norm_num,by linarith [div_nonneg (totalDose_nonneg bs) hm.le]⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨by norm_num,div_nonneg (totalDose_nonneg bs) hm.le⟩
  exact planPhases_valid hm bs p hp

theorem finished_bounds (m : ℝ) (bs : List (TrainingBlock N)) (z : Fin N → ℝ)
    (hz : ∀ i,z i ∈ Icc 0 1) (t : ℝ) (i : Fin N) :
    finishedActivity m bs z t i ∈ Icc 0 1 :=
  rampCalendar_bounds (by norm_num) _ (finished_levels m bs z hz) t i

theorem finished_lipschitz (m : ℝ) (bs : List (TrainingBlock N)) (z : Fin N → ℝ)
    (hz : ∀ i,z i ∈ Icc 0 1) (i : Fin N) :
    LipschitzWith (rampCalendarL 1 (finishedPhases m bs z))
      (fun t ↦ finishedActivity m bs z t i) :=
  rampCalendar_lipschitz (by norm_num) _ (finished_levels m bs z hz) i

theorem finished_zero {m : ℝ} (hm : 0 < m) (bs : List (TrainingBlock N)) (z : Fin N → ℝ) :
    finishedActivity m bs z 0=0 := rampCalendar_zero _ (finished_valid hm bs z)

theorem finished_prefix (m : ℝ) (bs : List (TrainingBlock N)) (z : Fin N → ℝ)
    {t : ℝ} (ht : t ≤ totalDose bs/m) :
    finishedActivity m bs z t=planActivity m bs t := by
  have h₁ : phaseRamp (⟨totalDose bs/m+1,1,z⟩ : CalendarPhase N) t=0 :=
    phaseRamp_before _ (by norm_num) (by linarith)
  have h₂ : phaseRamp (⟨totalDose bs/m,1,0⟩ : CalendarPhase N) t=0 :=
    phaseRamp_before _ (by norm_num) ht
  funext i
  simp only [finishedActivity,finishedPhases,rampCalendar,phaseBlend,h₁,h₂,sub_zero,
    one_mul,zero_mul,add_zero,planActivity]

theorem finished_end (m : ℝ) (bs : List (TrainingBlock N)) (z : Fin N → ℝ) :
    finishedActivity m bs z (totalDose bs/m+2)=z :=
  rampCalendar_latest _ _ (by norm_num) (by linarith)

theorem small_gain (bs : List (TrainingBlock N)) {ε C μ : ℝ}
    (hε : 0 < ε) (hC : 0 ≤ C) (hμ : 0 < μ) :
    ∃ q : ℚ,0 < q ∧ (q : ℝ) < μ ∧ (q : ℝ) < 1 ∧
      (∀ b ∈ bs,(q : ℝ) ≤ b.dose) ∧ (q : ℝ)*C < ε := by
  have hc : 0 < min (min (leastDose bs) (min μ 1)) (ε/(C+1)) :=
    lt_min (lt_min (leastDose_pos bs) (lt_min hμ zero_lt_one)) (div_pos hε (by positivity))
  obtain ⟨q,hq₀,hq⟩ := exists_rat_btwn hc
  have hq₁ := hq.trans_le (min_le_left _ _)
  have hqμ := (hq₁.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hqone := (hq₁.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  refine ⟨q,by exact_mod_cast hq₀,hqμ,hqone,
    fun b hb ↦ (hq₁.le.trans (min_le_left _ _)).trans (leastDose_le bs b hb),?_⟩
  have he := (lt_div_iff₀ (by positivity : 0 < C+1)).mp (hq.trans_le (min_le_right _ _))
  nlinarith

namespace ControlledBank

theorem final_ramps_error {P : Parameters} {H : ℝ≥0} {x : ℝ → Fin N → ℝ}
    (B : ControlledBank P H (start N) x (fun _ ↦ 0))
    (hx : ∀ t ∈ Icc (0 : ℝ) H,∀ i,x t i ∈ Icc 0 1)
    {K a : ℝ} (_hK : 0 ≤ K) (ha : 0 ≤ a) (hH : a+2 ≤ H)
    (hW : ∀ t ∈ Icc (0 : ℝ) H,‖fullBank (B.state t)‖ ≤ K) (i j : Fin N) :
    |mindRelation (B.state (a+2)) i j-mindRelation (B.state a) i j| ≤
      2*(calendarRelationL N P 1 1*K+calendarRelationM P 1 1 0) := by
  have hinc := calendar_transition_bound P (H := H) (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 0)
    x (calendarTrace P x) (fun _ ↦ 0) B.activity_continuous
    (calendarTrace_continuous P B.activity_continuous) continuous_const
    (fun t ↦ fullBank (B.state t)) (fullBank_continuous.comp B.continuous) 0
    (fun t ht k ↦ by
      rw [abs_of_nonneg (hx t ⟨ha.trans ht.1,ht.2.trans hH⟩ k).1]
      exact (hx t ⟨ha.trans ht.1,ht.2.trans hH⟩ k).2)
    (fun t ht k ↦ by
      have hr := B.trace_unit (fun _ ↦ by norm_num [start,mindTrace]) hx
        ⟨ha.trans ht.1,ht.2.trans hH⟩ k
      rw [← B.plain_trace,abs_of_nonneg hr.1]
      exact hr.2)
    (by intro _ _ _; norm_num)
    (fun t ht ↦ hW t ⟨ha.trans ht.1,ht.2.trans hH⟩)
    (fun t ht ↦ by simpa only [zero_add] using B.calendar_equation ht)
    ⟨ha,by linarith⟩ ⟨by linarith,hH⟩
  have hj := norm_le_pi_norm (fullBank (B.state (a+2))-fullBank (B.state a)) (i,j)
  change |mindRelation (B.state (a+2)) i j-mindRelation (B.state a) i j| ≤ _ at hj
  exact hj.trans (by simpa only [add_sub_cancel_left] using hinc)

end ControlledBank

end
end MindFormal.A595Carried.CT1
