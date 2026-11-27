import MindFormal.Example.A695LogicPaper.PathTransfer
import MindFormal.Example.A695LogicPaper.Noise
import MindFormal.Example.A695LogicPaper.NativeEvents
import MindFormal.Example.A695LogicPaper.Mechanisms
import MindFormal.Run.A652Semantic.ExperimentData
import MindFormal.Example.A617Judgment.EpisodeEvent

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Live
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open Set MeasureTheory A617Judgment.EpisodeFamily NativeCore
open scoped NNReal
variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- A finite, strictly positive live parameter, chosen after the neutral
certificate and uniformly for every read in its finite battery. -/
theorem finite_parameter (P : Parameters) (H : ℝ≥0) {U R d : ℝ}
    (hU : 0 ≤ U) (hR : 0 ≤ R) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ 2*ε < d ∧
      2*(transferF (N := N) P U (R+1)*ε*H)*
        Real.exp (2*transferL (N := N) P U (R+1)*H) < min 1 d := by
  obtain ⟨ε,he,he1,he2,herr⟩ := finite_live_choice
    (d:=min 1 d) H.coe_nonneg (transferL_nonneg (N := N) P U (R+1))
    (transferF_nonneg (N := N) P (U := U) (R := R+1) hU (by linarith))
    (lt_min (by norm_num) hd)
  exact ⟨ε,he,he1,he2.trans_le (min_le_right _ _),herr⟩

set_option maxHeartbeats 800000 in
-- Reducing both native solver records exposes their complete fields.
/-- The neutral calendar is the external, act-independent baseline.
Both physical solutions use their own actual native histories. -/
theorem paths (P : Parameters) (ε α : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hα : 0 < α) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (u : Ω → ℝ → Fin N → ℝ)
    (hu : ∀ ω t h,W.world t h ω=u ω t) {U R : ℝ} (hU : 0 ≤ U) (hR : 0 ≤ R)
    (hub : ∀ ω t,0 ≤ u ω t ∧ ‖u ω t‖ ≤ U)
    (he1 : 2*(transferF (N := N) P U (R+1)*ε*H)*
      Real.exp (2*transferL (N := N) P U (R+1)*H) < 1)
    (ω : Ω)
    (he : (liveExperiment P ε α hε hε1 hα B hB H W).own.data.toPhysicalNoiseData.Good ω)
    (hr : (experimentWorld P B hB H W).own.data.toPhysicalNoiseData.Good ω)
    (hbox : ∀ t ∈ Icc (0:ℝ) H,
      ‖coreState (((experimentWorld P B hB H W).supportHistory ω).state t)‖ ≤ R)
    (hpulse : ∀ t ∈ Icc (0:ℝ) H,
      ((experimentWorld P B hB H W).supportHistory ω).pulse t=0)
    (hw : ∀ t : ℝ≥0,t ≤ H →
      coreState (((liveExperiment P ε α hε hε1 hα B hB H W).supportHistory ω).driver t)=
      coreState (((experimentWorld P B hB H W).supportHistory ω).driver t)) :
    let G := (liveExperiment P ε α hε hε1 hα B hB H W).supportHistory ω
    let Q := (experimentWorld P B hB H W).supportHistory ω
    ∀ t ∈ Icc (0:ℝ) H,
      ‖coreState (G.state t)-coreState (Q.state t)‖ ≤
        2*(transferF (N := N) P U (R+1)*ε*H)*
          Real.exp (2*transferL (N := N) P U (R+1)*H) := by
  intro G Q
  have hG : G.data=liveData P ε α hε hα := A652Semantic.history_data _ ω
  have hQ : Q.data=neutralData P := A652Semantic.history_data _ ω
  have hs : coreState G.start.val=coreState Q.start.val := by
    rw [A652Semantic.history_start,A652Semantic.history_start]
    rfl
  have hinputQ (t : ℝ) (ht : 0 ≤ t) : Q.input t=u ω t := by
    rw [physicalGlobal_input_eq Q t.toNNReal t ⟨ht,by simp⟩]
    unfold PhysicalWorld.input
    rw [max_eq_left ht]
    change (if (experimentWorld P B hB H W).own.data.toPhysicalNoiseData.Good ω
      then W.world t _ ω else 0)=_
    rw [ite_eq_left hr,hu]
  have hinputG (t : ℝ) (ht : 0 ≤ t) (i : Fin N) :
      u ω t i ≤ G.input t i ∧ G.input t i ≤ u ω t i+ε := by
    let past := actionPast t ((G.toFinite t.toNNReal).coupledHistory false).val
    have hi : G.input t=u ω t+actReturn ε (t,past) := by
      rw [physicalGlobal_input_eq G t.toNNReal t ⟨ht,by simp⟩]
      unfold PhysicalWorld.input
      rw [max_eq_left ht]
      change (if (liveExperiment P ε α hε hε1 hα B hB H W).own.data.toPhysicalNoiseData.Good ω
        then (liveWorld P ε α hε hα B W).world t _ ω else 0)=_
      rw [ite_eq_left he]
      change W.world t past ω+actReturn ε (t,past)=_
      rw [hu]
    rw [hi]
    exact ⟨le_add_of_nonneg_right (actReturn_bound hε.le _ i).1,
      add_le_add le_rfl (actReturn_bound hε.le _ i).2⟩
  have hh := live_path_transfer P ε α hε hε1 hα H U R hU hR G Q hG hQ hs
    (fun t ↦ hw ⟨t,t.property.1⟩ (by exact_mod_cast t.property.2))
    (fun t ht ↦ by rw [hinputQ t ht.1]; exact ⟨(hub ω t).2,(hub ω t).1⟩)
    (fun t ht i ↦ by rw [hinputQ t ht.1]; exact hinputG t ht.1 i) hpulse hbox he1
  exact fun t ht ↦ (hh t ht).1

/-- Full finite native transfer, with unchanged event price and no cap on
values. Neutral acquisition and its strict finite certificate are supplied
exactly as in LM1.7; live verdicts, events and returns are conclusions. -/
theorem finite_native_transfer (P : Parameters) (α : ℝ) (hα : 0 < α)
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (u : Ω → ℝ → Fin N → ℝ)
    (hu : ∀ ω t h,W.world t h ω=u ω t) {U R d p : ℝ}
    (hU : 0 ≤ U) (hR : 0 ≤ R) (hd : 0 < d)
    (hub : ∀ ω t,0 ≤ u ω t ∧ ‖u ω t‖ ≤ U)
    {K : Type*} (read : K → HorizonTime (H:ℝ)) (item : K → Fin N)
    (bit : K → Bool) (bar : K → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (htH : t+1/24 ≤ H)
    (A : Set Ω) (hA : MeasurableSet A) (hm : 1-p ≤ B.μ.real A)
    (hc : ∀ ω ∈ A,
      (∀ s ∈ Icc (0:ℝ) H,
        ‖coreState (((experimentWorld P B hB H W).supportHistory ω).state s)‖ ≤ R) ∧
      (∀ s ∈ Icc (0:ℝ) H,
        ((experimentWorld P B hB H W).supportHistory ω).pulse s=0) ∧
      (∀ k, if bit k then bar k+d ≤ mindActivity
        (((experimentWorld P B hB H W).supportHistory ω).state (read k)) (item k)
        else mindActivity (((experimentWorld P B hB H W).supportHistory ω).state
          (read k)) (item k)+d ≤ bar k) ∧
      ∃ i,α+2*d ≤ mindActivity
        (((experimentWorld P B hB H W).supportHistory ω).state t) i) :
    ∃ ε : ℝ, ∃ he : 0 < ε, ∃ he1 : ε < 1,
      2*ε < d ∧ ∃ S : Set Ω, MeasurableSet S ∧ 1-p ≤ B.μ.real S ∧
      ∀ ω ∈ S,
        (∀ k, (bar k ≤ mindActivity
          (((liveExperiment P ε α he he1 hα B hB H W).supportHistory ω).state
            (read k)) (item k)) ↔ bit k=true) ∧
        (let G := (liveExperiment P ε α he he1 hα B hB H W).supportHistory ω
         ∃ tf ifocus ta iact,
           tf ∈ Icc (0:ℝ) t ∧ ((G.native H true).search 0).event=some (tf,ifocus) ∧
           ta ∈ Icc (0:ℝ) t ∧ ((G.native H false).search 0).event=some (ta,iact) ∧
           ta+1/48 < H ∧ actReturn ε (ta+1/48,actionPast (ta+1/48)
             (((G.toFinite (ta+1/48).toNNReal).coupledHistory false).val)) iact=ε ∧
           G.input (ta+1/48) iact=u ω (ta+1/48) iact+ε) := by
  let := B.probability
  obtain ⟨ε,he,he1,he2,herr⟩ := finite_parameter (N := N) P H hU hR hd
  have herr1 := herr.trans_le (min_le_left _ _)
  have herrd := herr.trans_le (min_le_right _ _)
  obtain ⟨S,hS,hSm,hSp⟩ := A617Judgment.event_restrict_ae B.μ
    (fun s hs ↦ B.filtration.le 0 _ (hB s hs)) A hA _
    (core_driver_ae P ε α he he1 hα B hB H W)
  refine ⟨ε,he,he1,he2,S,hS,by rw [hSm]; exact hm,?_⟩
  intro ω hω
  obtain ⟨ha,hge,hgr,hw⟩ := hSp ω hω
  obtain ⟨hbox,hpulse,hread,i,hi⟩ := hc ω ha
  have hpath := paths P ε α he he1 hα B hB H W u hu hU hR hub herr1 ω
    hge hgr hbox hpulse hw
  have hdifference (s : HorizonTime (H:ℝ)) (i : Fin N) :
      |mindActivity (((liveExperiment P ε α he he1 hα B hB H W).supportHistory ω).state s) i-
        mindActivity (((experimentWorld P B hB H W).supportHistory ω).state s) i| < d := by
    have hh := norm_le_pi_norm
      (coreState (((liveExperiment P ε α he he1 hα B hB H W).supportHistory ω).state s)-
        coreState (((experimentWorld P B hB H W).supportHistory ω).state s))
      (.inr (.inl i))
    exact (hh.trans (hpath s s.property)).trans_lt herrd
  constructor
  · intro k
    have hh := hdifference (read k) (item k)
    have hr := hread k
    cases hb : bit k
    · simp only [hb,Bool.false_eq_true,↓reduceIte] at hr
      simp only [Bool.false_eq_true,iff_false,not_le]
      linarith [(abs_lt.mp hh).2]
    · simp only [hb,↓reduceIte] at hr
      simp only [iff_true]
      linarith [(abs_lt.mp hh).1]
  · have hactive : ∃ i,α+2*ε < mindActivity
        (((liveExperiment P ε α he he1 hα B hB H W).supportHistory ω).state t) i := by
      refine ⟨i,?_⟩
      have htH' : t ≤ H := by linarith
      have hh := hdifference ⟨t,ht,htH'⟩ i
      linarith [(abs_lt.mp hh).1]
    obtain ⟨tf,f,ta,a,htf,hef,hta,hea,hrH,hret,hin⟩ :=
      native_events P ε α he he1 hα B hB H W ω hge ht htH hactive
    refine ⟨tf,f,ta,a,htf,hef,hta,hea,hrH,hret,?_⟩
    simpa only [hu] using hin

end
end MindFormal.A695LogicPaper.Live
