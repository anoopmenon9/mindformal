import MindFormal.Chapters.Ch07.PracticeSequence
import MindFormal.Chapters.Ch07.PracticeThresholds
import MindFormal.Run.ReferenceConvolution
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! LI4.2--3: derive the query curve from I on a verified held target,
then test the existing full native race. Other coordinates are unrestricted. -/
namespace MindFormal.HeldPracticeRace
noncomputable section
open Set
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem deadline (G : PhysicalGlobalData N n T Λ) {H : ℝ} (hH : 0 ≤ H)
    (i : Fin N) (hout : G.reads.outputs i=true)
    (mono : MonotoneOn (fun t ↦ PracticeSequence.score G t i) (Icc 0 H))
    (rivals : ∀ t ∈ Icc 0 H, ∀ j, j≠i → G.reads.outputs j=true →
      G.reads.actionBar ≤ PracticeSequence.score G t j →
      PracticeSequence.score G t j < PracticeSequence.score G t i) :
    (∃ t ∈ Icc 0 H, ((G.native H false).search 0).event=some (t,i)) ↔
      G.reads.actionBar ≤ PracticeSequence.score G H i := by
  let S := (G.native H false).search 0
  constructor
  · rintro ⟨t,ht,he⟩
    have hq := (S.attained t i he).2.2
    rw [PracticeSequence.guard_eq,ite_eq_left hout] at hq
    exact (by linarith : G.reads.actionBar ≤ PracticeSequence.score G t i).trans
      (mono ht ⟨hH,le_rfl⟩ ht.2)
  · intro hq
    have hqual : 0 ≤ G.reads.guards false (G.realPath H) i := by
      rw [PracticeSequence.guard_eq,ite_eq_left hout];linarith
    obtain ⟨t,j,he,ht⟩ := native_qualified_by S ⟨by simpa only [(G.native H false).initial_release] using hH,le_rfl⟩ i hqual
    have ha := S.attained t j he
    have htime : t ∈ Icc 0 H := ⟨by simpa only [(G.native H false).initial_release] using ha.1,ht⟩
    have hj : j=i := by
      by_contra hn
      have hjq := ha.2.2
      rw [PracticeSequence.guard_eq] at hjq
      split_ifs at hjq with ho
      · have hlt := rivals t htime j hn ho (by linarith)
        have hiq : 0 ≤ G.reads.guards false (G.realPath t) i := by
          rw [PracticeSequence.guard_eq,ite_eq_left hout];linarith
        have hmax := S.maximal t j he i hiq
        change PracticeSequence.score G t i ≤ PracticeSequence.score G t j at hmax
        linarith
      · norm_num at hjq
    exact ⟨t,htime,by simpa only [hj] using he⟩

theorem query_curve {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (G : PhysicalGlobalData N n T Λ) (i : Fin N) {V Tq : ℝ}
    (path : ∀ t ∈ Icc 0 (H:ℝ), G.realPath t=R.realPath t)
    (read : ∀ s : PhysicalState N n T Λ, G.reads.scores false s i=mindActivity s.val i+V)
    (initial : mindActivity (R.realPath 0).val i=0)
    (held : ∀ s ∈ Ioc 0 (H:ℝ), R.target i s=Tq) :
    ∀ t ∈ Icc 0 (H:ℝ), PracticeSequence.score G t i=V+(1-Real.exp (-d.activity.ν*t))*Tq := by
  intro t ht
  have hc := learningReference_activity_const R i (t0 := 0) (c := Tq) le_rfl ht.1 ht.2
    (fun s hs ↦ held s ⟨hs.1,hs.2.trans ht.2⟩)
  change mindActivity (R.realPath t).val i=referenceActivity d.activity.ν Tq
    (mindActivity (R.realPath 0).val i) (t-0) at hc
  rw [initial] at hc
  unfold PracticeSequence.score
  rw [read,path t ht,hc]
  dsimp [referenceActivity]
  ring

theorem context {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {V base Q x Gload g omega : ℝ} (hH : 0 < (H:ℝ))
    (hn : 0 < d.activity.ν) (hG : 0 < Gload) (hg : 0 ≤ g)
    (hchi : 0 < omega-V)
    (hbranch : g+(omega-V)/(1-Real.exp (-d.activity.ν*H)) < 1)
    (hbar : G.reads.actionBar=omega) (hout : G.reads.outputs i=true)
    (path : ∀ t ∈ Icc 0 (H:ℝ), G.realPath t=R.realPath t)
    (read : ∀ s : PhysicalState N n T Λ, G.reads.scores false s i=mindActivity s.val i+V)
    (initial : mindActivity (R.realPath 0).val i=0)
    (held : ∀ s ∈ Ioc 0 (H:ℝ), R.target i s=PracticeThresholds.target (base-Q*x) Gload g)
    (rivals : ∀ t ∈ Icc 0 (H:ℝ), ∀ j, j≠i → G.reads.outputs j=true →
      omega ≤ PracticeSequence.score G t j →
      PracticeSequence.score G t j < PracticeSequence.score G t i) :
    (∀ t ∈ Icc 0 (H:ℝ), PracticeSequence.score G t i=
      V+(1-Real.exp (-d.activity.ν*t))*PracticeThresholds.target (base-Q*x) Gload g) ∧
    ((∃ t ∈ Icc 0 (H:ℝ), ((G.native H false).search 0).event=some (t,i)) ↔
      PracticeThresholds.required Gload g ((omega-V)/(1-Real.exp (-d.activity.ν*H))) ≤ base-Q*x) := by
  let Tq := PracticeThresholds.target (base-Q*x) Gload g
  have hT : 0 ≤ Tq := le_max_right _ _
  have curve t (ht : t ∈ Icc 0 (H:ℝ)) : PracticeSequence.score G t i=
      V+(1-Real.exp (-d.activity.ν*t))*Tq := by
    have hc := learningReference_activity_const R i (t0 := 0) (c := Tq) le_rfl ht.1 ht.2
      (fun s hs ↦ held s ⟨hs.1,hs.2.trans ht.2⟩)
    change mindActivity (R.realPath t).val i=referenceActivity d.activity.ν Tq
      (mindActivity (R.realPath 0).val i) (t-0) at hc
    rw [initial] at hc
    unfold PracticeSequence.score
    rw [read,path t ht,hc]
    dsimp [referenceActivity]
    ring
  have mono : MonotoneOn (fun t ↦ PracticeSequence.score G t i) (Icc 0 (H:ℝ)) := by
    intro a ha b hb hab
    change PracticeSequence.score G a i ≤ PracticeSequence.score G b i
    rw [curve a ha,curve b hb]
    have he : Real.exp (-d.activity.ν*b) ≤ Real.exp (-d.activity.ν*a) :=
      Real.exp_le_exp.mpr (by nlinarith)
    nlinarith
  have hgam : 0 < 1-Real.exp (-d.activity.ν*H) := by
    have he := Real.exp_lt_one_iff.mpr (show -d.activity.ν*(H:ℝ) < 0 by nlinarith)
    linarith
  refine ⟨curve,?_⟩
  rw [deadline G H.coe_nonneg i hout mono (by simpa only [hbar] using rivals),
    curve H ⟨H.coe_nonneg,le_rfl⟩,hbar]
  have ht := PracticeThresholds.query_threshold (S := base-Q*x) hG hg hgam hchi hbranch
  convert ht using 1
  constructor <;> intro h <;> linarith

/-- Zero target is a hold on I's target, not on II, III, gain or other I rows. -/
theorem fading {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (k : Fin N) {t : ℝ} (ht : 0 ≤ t) (hH : t ≤ H)
    (zero_target : ∀ s ∈ Ioc 0 t, R.target k s=0) :
    mindActivity (R.realPath t).val k=mindActivity (R.realPath 0).val k*Real.exp (-d.activity.ν*t) := by
  have h := learningReference_activity_const R k (t0 := 0) le_rfl ht hH zero_target
  change mindActivity (R.realPath t).val k=referenceActivity d.activity.ν 0
    (mindActivity (R.realPath 0).val k) (t-0) at h
  simpa [referenceActivity] using h

theorem delay {base req Q x0 nu : ℝ} (hQ : 0 < Q*x0) (hn : 0 < nu)
    (hreq : 0 < base-req) (hentry : base-req < Q*x0) :
    let cut := (1/nu)*Real.log ((Q*x0)/(base-req))
    0 < cut ∧ (∀ d, req ≤ base-Q*(x0*Real.exp (-nu*d)) ↔ cut ≤ d) ∧
    (∀ d, base ≤ req → ¬req ≤ base-Q*(x0*Real.exp (-nu*d))) := by
  intro cut
  refine ⟨mul_pos (div_pos zero_lt_one hn) (Real.log_pos ((one_lt_div hreq).mpr hentry)),
    fun d ↦ PracticeThresholds.delay hQ hn (by linarith),?_⟩
  intro d h hq
  have hp := mul_pos hQ (Real.exp_pos (-nu*d))
  nlinarith

theorem context_delay {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (pauseH : ℝ → ℝ≥0) (B : ∀ delay, LearningReference d (pauseH delay))
    (R : ℝ → LearningReference d H) (G : ℝ → PhysicalGlobalData N n T Λ) (i context : Fin N)
    {V base Q x0 Gload g omega : ℝ} (hH : 0 < (H:ℝ))
    (hn : 0 < d.activity.ν) (hG : 0 < Gload) (hg : 0 ≤ g) (hQ : 0 < Q*x0)
    (hdelay : ∀ delay ∈ Ici (0:ℝ), delay ≤ pauseH delay)
    (context_initial : ∀ delay ∈ Ici (0:ℝ), mindActivity ((B delay).realPath 0).val context=x0)
    (context_zero : ∀ delay ∈ Ici (0:ℝ), ∀ s ∈ Ioc 0 delay, (B delay).target context s=0)
    (hchi : 0 < omega-V)
    (hbranch : g+(omega-V)/(1-Real.exp (-d.activity.ν*H)) < 1)
    (hbar : ∀ delay ∈ Ici (0:ℝ), (G delay).reads.actionBar=omega)
    (hout : ∀ delay ∈ Ici (0:ℝ), (G delay).reads.outputs i=true)
    (path : ∀ delay ∈ Ici (0:ℝ), ∀ t ∈ Icc 0 (H:ℝ), (G delay).realPath t=(R delay).realPath t)
    (read : ∀ delay ∈ Ici (0:ℝ), ∀ s : PhysicalState N n T Λ,
      (G delay).reads.scores false s i=mindActivity s.val i+V)
    (initial : ∀ delay ∈ Ici (0:ℝ), mindActivity ((R delay).realPath 0).val i=0)
    (held : ∀ delay ∈ Ici (0:ℝ), ∀ s ∈ Ioc 0 (H:ℝ), (R delay).target i s=
      PracticeThresholds.target (base-Q*mindActivity ((B delay).realPath delay).val context) Gload g)
    (rivals : ∀ delay ∈ Ici (0:ℝ), ∀ t ∈ Icc 0 (H:ℝ), ∀ j,
      j≠i → (G delay).reads.outputs j=true → omega ≤ PracticeSequence.score (G delay) t j →
        PracticeSequence.score (G delay) t j < PracticeSequence.score (G delay) t i) :
    let req := PracticeThresholds.required Gload g ((omega-V)/(1-Real.exp (-d.activity.ν*H)))
    let cut := (1/d.activity.ν)*Real.log ((Q*x0)/(base-req))
    (∀ delay ∈ Ici (0:ℝ),
      (∃ t ∈ Icc 0 (H:ℝ), (((G delay).native H false).search 0).event=some (t,i)) ↔
        req ≤ base-Q*(x0*Real.exp (-d.activity.ν*delay))) ∧
    (req<base → ∀ delay ∈ Ici (0:ℝ),
      (∃ t ∈ Icc 0 (H:ℝ), (((G delay).native H false).search 0).event=some (t,i)) ↔ cut≤delay) ∧
    (0<base-req → base-req<Q*x0 → 0<cut) ∧
    (base≤req → ∀ delay ∈ Ici (0:ℝ),
      ¬∃ t ∈ Icc 0 (H:ℝ), (((G delay).native H false).search 0).event=some (t,i)) := by
  intro req cut
  have decay delay (hd : delay ∈ Ici (0:ℝ)) :
      mindActivity ((B delay).realPath delay).val context=x0*Real.exp (-d.activity.ν*delay) := by
    have h := fading (B delay) context hd (hdelay delay hd) (context_zero delay hd)
    simpa only [context_initial delay hd] using h
  have c delay hd := (HeldPracticeRace.context (R delay) (G delay) i hH hn hG hg hchi hbranch
    (hbar delay hd) (hout delay hd) (path delay hd) (read delay hd)
    (initial delay hd) (by intro s hs;rw [held delay hd s hs,decay delay hd]) (rivals delay hd)).2
  refine ⟨c,fun hb delay hd ↦ ?_,fun hb he ↦ ?_,fun hb delay hd he ↦ ?_⟩
  · exact (c delay hd).trans (PracticeThresholds.delay hQ hn hb)
  · exact mul_pos (div_pos zero_lt_one hn) (Real.log_pos ((one_lt_div hb).mpr he))
  · have hq := (c delay hd).mp he
    have hp := mul_pos hQ (Real.exp_pos (-d.activity.ν*delay))
    nlinarith

end
end MindFormal.HeldPracticeRace
