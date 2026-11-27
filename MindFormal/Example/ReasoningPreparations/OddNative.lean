import MindFormal.Example.ReasoningPreparations.OddRun
import MindFormal.Example.ReasoningPreparations.OddMargins
import MindFormal.Example.ReasoningPreparations.FiniteProbability
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.ReasoningPreparations
noncomputable section
open Set MeasureTheory MindFormal.TaskPreparations
open scoped NNReal BigOperators

/-- The primitive tiny-noise fifteen-content mind makes all four native
reports. The two rating bins differ; the independent numerical route gives
the same YES. One joint failure allowance includes every moving coordinate. -/
theorem odd_native {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω (Coord 15)) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-4*fullFailure 15≤G.μ.real good ∧
      4*fullFailure 15<1/1000000 ∧
      ∀ ω ∈ good, ∀ a : Fin 4, ∃ t ∈ Icc (oddLo a:ℝ) (oddHi a:ℝ),
        (oddExperiment a G hG).supportRecord 1 false 0 ω=(t,Sum.inl (oddWinner a)) := by
  have each (a : Fin 4) := odd_event a G hG
  choose good hgm hp hscore using each
  have hrecords (a : Fin 4) (ω : Ω) (hω : ω ∈ good a) :
      ∃ t ∈ Icc (oddLo a:ℝ) (oddHi a:ℝ),
        (oddExperiment a G hG).supportRecord 1 false 0 ω=(t,Sum.inl (oddWinner a)) := by
    let E := oddExperiment a G hG
    let P := E.supportHistory ω
    have hm := odd_margins a
    have ht := odd_margin_data.1 a
    have hl0 : (0:ℝ)≤oddLo a := by exact_mod_cast ht.1
    have hlu : (oddLo a:ℝ)≤oddHi a := by exact_mod_cast ht.2.1
    have hu1 : (oddHi a:ℝ)≤1 := by exact_mod_cast ht.2.2.1
    have bar : E.mind.reads.actionBar=(1/1000:ℝ) := by
      norm_num [E,oddExperiment,experiment,mind,RationalMind.toInstance,oddData,data]
    have mask (i : Fin 15) : E.mind.reads.outputs i=true ↔ i.val<7 := by
      change decide (i.val<7)=true ↔ i.val<7
      simp
    have guard (s : ℝ) (i : Fin 15) : P.reads.guards false (P.realPath s) i=
        if E.mind.reads.outputs i then P.reads.scores false (P.realPath s) i-1/1000 else -1 := by
      change (if E.mind.reads.outputs i then
        P.reads.scores false (P.realPath s) i-E.mind.reads.actionBar else -1)=_
      rw [bar]
    have small : (1/10^50:ℝ)<1/10^12 := by norm_num
    obtain ⟨t,htt,hev⟩ := native_first_certificate ((P.native 1 false).search 0)
      (oddWinner a) (L:=(oddLo a:ℝ)) (U:=(oddHi a:ℝ))
      (by rw [(P.native 1 false).initial_release]; exact hl0.trans hlu) hu1
      (by
        intro s hs hsl i
        rw [(P.native 1 false).initial_release] at hs
        rw [guard]
        split_ifs with ho
        · have hc := hm.1 s ⟨hs,hsl.le⟩ i ((mask i).mp ho)
          have he := (abs_lt.mp (hscore a ω hω s ⟨hs,hsl.le.trans (hlu.trans hu1)⟩ i)).2
          change P.reads.scores false (P.realPath s) i-1/1000<0
          linarith
        · norm_num)
      (by
        rw [guard,ite_eq_left ((mask _).mpr ht.2.2.2.2.2)]
        have he := (abs_lt.mp (hscore a ω hω (oddHi a) ⟨hl0.trans hlu,hu1⟩ (oddWinner a))).1
        have hc := hm.2.1
        change 0≤P.reads.scores false (P.realPath (oddHi a)) (oddWinner a)-1/1000
        linarith)
      (by
        intro s hs i hi hq
        rw [guard] at hq
        split_ifs at hq with ho
        · have hc := hm.2.2 s ⟨hl0.trans hs.1,hs.2⟩ i ((mask i).mp ho) hi
          have he := (abs_lt.mp (hscore a ω hω s ⟨hl0.trans hs.1,hs.2.trans hu1⟩ i)).2
          exact False.elim (by linarith)
        · norm_num at hq)
    exact ⟨t,htt,(E.support_record_event_iff 1 false 0 ω t (oddWinner a)).mpr hev⟩
  let := G.probability
  have hj := finite_intersection_mass G.μ good hgm (fun _ ↦ fullFailure 15) hp
  have hsum : (∑ _ : Fin 4, fullFailure 15)=4*fullFailure 15 := by simp
  rw [hsum] at hj
  exact ⟨⋂ a,good a,MeasurableSet.iInter hgm,hj,odd_failure_small,
    fun ω hω a ↦ hrecords a ω (mem_iInter.mp hω a)⟩

end
end MindFormal.ReasoningPreparations
