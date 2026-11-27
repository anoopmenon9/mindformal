import MindFormal.Example.A640Settings.TraceLeading
import MindFormal.Example.A640Settings.Perturbation

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Settings.Native
noncomputable section
open Set MeasureTheory
open scoped NNReal

def traceGoal (fresh high : Bool) (t : ℝ) : ℝ :=
  mindActivity ((reference (traceMode fresh) high (1/10) (by norm_num)).state t) 0

theorem trace_reference_certificate (fresh : Bool) :
    ∃ h a : ℝ,0<h ∧ h<(shortHorizon:ℝ) ∧ 0≤a ∧ a≤1/4 ∧
      0<(if fresh then -1 else 1)*(traceGoal fresh true h-traceGoal fresh false h) ∧
      (fresh=false → a=(traceGoal fresh true h+traceGoal fresh false h)/2) ∧
      (fresh=true → a=1/10) := by
  obtain ⟨H,hH,hHH,hgap⟩ := trace_reference_gap fresh (1/10) (by norm_num) (by norm_num)
  cases fresh
  · obtain ⟨s,hs,hdownh⟩ := old_goal_declining true
    obtain ⟨r,hr,hdownl⟩ := old_goal_declining false
    let h := min H (min s r)/2
    have hh : 0<h := by dsimp only [h];positivity
    have hhH : h<H := by dsimp only [h];linarith [min_le_left H (min s r)]
    have hhs : h<s := by
      dsimp only [h]
      linarith [min_le_right H (min s r),min_le_left s r]
    have hhr : h<r := by
      dsimp only [h]
      linarith [min_le_right H (min s r),min_le_right s r]
    have ht : h∈Icc (0:ℝ) shortHorizon := ⟨hh.le,hhH.le.trans hHH.le⟩
    have hhigh := hdownh h ⟨hh,hhs⟩
    have hlow := hdownl h ⟨hh,hhr⟩
    rw [extended_eq_native _ _ _ _ _ ht] at hhigh hlow
    have hg := hgap h ⟨hh,hhH.le⟩
    simp only [Bool.false_eq_true,ite_false,one_mul] at hg
    change 0<traceGoal false true h-traceGoal false false h at hg
    change 0<traceGoal false true h ∧ traceGoal false true h<1/4 at hhigh
    change 0<traceGoal false false h ∧ traceGoal false false h<1/4 at hlow
    refine ⟨h,(traceGoal false true h+traceGoal false false h)/2,hh,
      hhH.trans hHH,by linarith [hhigh.1,hlow.1],by linarith [hhigh.2,hlow.2],?_,?_,?_⟩
    · simpa using hg
    · intro _;rfl
    · intro hbad;cases hbad
  · let h := H/2
    have hh : 0<h := half_pos hH
    have hhH : h<H := by dsimp only [h];linarith
    refine ⟨h,1/10,hh,hhH.trans hHH,by norm_num,by norm_num,?_,?_,?_⟩
    · exact hgap h ⟨hh,hhH.le⟩
    · intro hbad;cases hbad
    · intro _;rfl

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B)

/-- The complete finite comparison, including the common bar, positive
original amplitudes, measurable joint event and the actual two records. -/
def TraceExperimentClaim (fresh : Bool) (p : ℝ) : Prop :=
    ∃ h a ε : ℝ,∃ hε : 0<ε,∃ ha : 0≤a,
      0<h ∧ h<(shortHorizon:ℝ) ∧ a≤1/4 ∧
      (fresh=true → a=1/10) ∧ ∃ good : Set Ω,
      MeasurableSet good ∧ 1-p≤B.μ.real good ∧ ∀ z∈good,
        (let X := fun high ↦ mindActivity
          (((experiment B hB (traceMode fresh) high ε a hε ha shortHorizon).supportHistory z).state h) 0
         0<(if fresh then -1 else 1)*(X true-X false) ∧
           (fresh=false → X false<a ∧ a<X true)) ∧
        ∀ high : Bool,
          (let G := (experiment B hB (traceMode fresh) high ε a hε ha shortHorizon).supportHistory z
           ((G.native shortHorizon false).search 0).event=some (0,2) ∧
           ((G.native shortHorizon true).search 0).event=some (0,focusIndex (traceMode fresh)) ∧
           ∀ t∈Ioc 0 h,G.input t=after (traceMode fresh) ∧ G.pulse t=focus (traceMode fresh))

/-- MS6.2a/b as finite native positive-noise comparisons. In the old-goal
case the common midpoint bar separates actual awareness. Every first focus,
first act and changed input is derived from the original records. No bank,
gain, pool contributor or trace is frozen during the comparison. -/
theorem finite_trace_comparison (fresh : Bool) {p : ℝ} (hp : 0<p) :
    TraceExperimentClaim B hB fresh p := by
  obtain ⟨h,a,hh,hhH,ha,ha1,hgap,ham,han⟩ := trace_reference_certificate fresh
  let gap := (if fresh then -1 else 1)*(traceGoal fresh true h-traceGoal fresh false h)
  let δ := gap/8
  have hδ : 0<δ := div_pos hgap (by norm_num)
  obtain ⟨ε,hε,good,hgm,hgp,hgood⟩ := paired_settings_event B hB (traceMode fresh) hδ hp ha ha1
  refine ⟨h,a,ε,hε,ha,hh,hhH,ha1,han,good,hgm,hgp,fun z hz ↦ ?_⟩
  have ht : h∈Icc (0:ℝ) shortHorizon := ⟨hh.le,hhH.le⟩
  have he (high : Bool) :
      |mindActivity (((experiment B hB (traceMode fresh) high ε a hε ha shortHorizon).supportHistory z).state h) 0-
        traceGoal fresh high h|<δ :=
    (norm_le_pi_norm
      (((experiment B hB (traceMode fresh) high ε a hε ha shortHorizon).supportHistory z).state h-
        (reference (traceMode fresh) high (1/10) (by norm_num)).state h) (.inr (.inl 0))).trans_lt
      ((hgood z hz high).2 h ht)
  constructor
  · dsimp only
    have hh' := abs_lt.mp (he true)
    have hl' := abs_lt.mp (he false)
    constructor
    · cases fresh <;> norm_num [δ,gap] at hh' hl' hgap ⊢ <;> linarith
    · intro hf
      subst fresh
      have hm := ham rfl
      norm_num [δ,gap] at hh' hl' hgap
      constructor <;> linarith
  · intro high
    dsimp only
    let G := (experiment B hB (traceMode fresh) high ε a hε ha shortHorizon).supportHistory z
    have hi0 : G.state 0=(initial (traceMode fresh)).val :=
      actual_initial B hB (traceMode fresh) high ε a hε ha shortHorizon z
    have hr : G.reads=(mind (traceMode fresh) high 1 a).reads := reads_eq _ _ _ _
    refine ⟨?_,?_,fun t htt ↦ ?_⟩
    · simpa only [winner,Bool.false_eq_true,ite_false] using
        initial_events G (traceMode fresh) high a ha1 hi0 hr shortHorizon false
    · simpa only [winner,ite_true] using
        initial_events G (traceMode fresh) high a ha1 hi0 hr shortHorizon true
    · have htH : t∈Ioc (0:ℝ) shortHorizon := ⟨htt.1,htt.2.trans hhH.le⟩
      have ht1 : t<1 := lt_of_le_of_lt htH.2 (by change (1/2:ℝ)<1;norm_num)
      exact ⟨actual_return B hB (traceMode fresh) high ε a hε ha shortHorizon
        (hgood z hz high).1 ha1 htH ht1.le,
        pulse_eq G (traceMode fresh) high a ha1 hi0 hr
          (actual_pause B hB (traceMode fresh) high ε a hε ha shortHorizon z true)
          shortHorizon ⟨htt.1.le,htH.2⟩ ht1⟩

end
end MindFormal.A640Settings.Native
