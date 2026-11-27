import MindFormal.Example.A695LogicPaper.Transfer

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Live
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open Set MeasureTheory A617Judgment.EpisodeFamily NativeCore
open scoped NNReal
variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The live transfer at a fixed primitive perturbation. The quantitative
condition is uniform in the neutral world, so a single choice applies to
every word of a finite battery. Native events remain conclusions. -/
theorem at_parameter (P : Parameters) (α : ℝ) (hα : 0 < α)
    (ε : ℝ) (he : 0 < ε) (he1 : ε < 1)
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (u : Ω → ℝ → Fin N → ℝ)
    (hu : ∀ ω t h,W.world t h ω=u ω t) {U R d p : ℝ}
    (hU : 0 ≤ U) (hR : 0 ≤ R)
    (he2 : 2*ε < d)
    (herr : 2*(transferF (N := N) P U (R+1)*ε*H)*
      Real.exp (2*transferL (N := N) P U (R+1)*H) < min 1 d)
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
    ∃ S : Set Ω, MeasurableSet S ∧ 1-p ≤ B.μ.real S ∧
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
  have herr1 := herr.trans_le (min_le_left _ _)
  have herrd := herr.trans_le (min_le_right _ _)
  obtain ⟨S,hS,hSm,hSp⟩ := A617Judgment.event_restrict_ae B.μ
    (fun s hs ↦ B.filtration.le 0 _ (hB s hs)) A hA _
    (core_driver_ae P ε α he he1 hα B hB H W)
  refine ⟨S,hS,by rw [hSm]; exact hm,?_⟩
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
