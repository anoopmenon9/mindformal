import MindFormal.Example.A695LearningValue.HelpfulCount
import MindFormal.Example.A695LearningValue.HelpfulNoiseBudget

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Helpful
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

theorem finite_retention (eps : ℝ) (heps : 0 < eps) (H : ℝ≥0) {ζ : ℝ} (hζ : 0 < ζ)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (hsmall : eps ≤ smallAmplitude H ζ) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-ζ ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        (∀ t ∈ Icc 0 (H:ℝ), ∀ i,
          1/5 < mindActivity ((actual eps heps G hG ω).state t) i) ∧
        (∀ t ∈ Icc (1/10) (H:ℝ), ∀ i j,
          6 < mindRelation ((actual eps heps G hG ω).state t) i j) ∧
        (∀ t ∈ Icc (1/10) (H:ℝ), ∀ i, (actual eps heps G hG ω).pulse t i=0) ∧
        (∀ m, (((actual eps heps G hG ω).native H false).search m).event=none) ∧
        ∀ m, (((actual eps heps G hG ω).native H true).search m).event =
          if m<10 ∧ (m:ℝ)/100 ≤ H then some ((m:ℝ)/100,turn m) else none := by
  obtain ⟨good,hm,hp,hgood⟩ := finite_event eps heps H hζ G hG hsmall
  refine ⟨good,hm,hp,?_⟩
  intro ω hω
  obtain ⟨_,hc,hr⟩ := hgood ω hω
  let D := actual eps heps G hG ω
  have he (t : ℝ) (ht : t ∈ Icc 0 (H:ℝ)) (c : Coord) :
      |D.state t c-(R 1).state t c| < 1/100 :=
    ((norm_le_pi_norm (D.state t-(R 1).state t) c).trans_lt (hc t ht)).trans_le
      recordRadius_small
  have hact (t : ℝ) (ht : t ∈ Icc 0 (H:ℝ)) (i : Fin 2) :
      mindActivity (D.state t) i ≤ 101/100 := by
    have hh := (abs_lt.mp (he t ht (.inr (.inl i)))).2
    have href : x 1 i t ≤ 1 := by
      fin_cases i
      · change x 1 0 t ≤ 1
        linarith [x_total 1 ht.1,x_nonnegative 1 1 t]
      · change x 1 1 t ≤ 1
        linarith [x_total 1 ht.1,x_nonnegative 1 0 t]
    change mindActivity (D.state t) i-x 1 i t < 1/100 at hh
    linarith
  refine ⟨?_,?_,?_,?_,hr⟩
  · intro t ht i
    have hh := (abs_lt.mp (he t ht (.inr (.inl i)))).1
    change -(1/100) < mindActivity (D.state t) i-x 1 i t at hh
    linarith [x_survives 1 i ht.1]
  · intro t ht i j
    have hh := (abs_lt.mp (he t ⟨by linarith [ht.1],ht.2⟩ (.inl (i,j)))).1
    change -(1/100) < mindRelation (D.state t) i j-w 1 i j t at hh
    linarith [(w_acquired 1 i j ht.1).1]
  · intro t ht i
    have htH : t∈Icc 0 (H:ℝ) := ⟨by linarith [ht.1],ht.2⟩
    rw [physicalGlobal_native_focus_field D H t htH i,
      native_pulse_of_records (D.native H true) ((R 1).native H true) (by
        intro k
        rw [hr k,native_focus_record]),
      ← physicalGlobal_native_focus_field (R 1) H t htH i]
    exact pulse_off 1 ht.1 i
  · intro m
    cases ha : ((D.native H false).search m).event with
    | none => rfl
    | some z =>
      have hl := native_event_time_lower (D.native H false) m z.1 z.2 ha
      have hpause : D.pause false=1 := by
        change (mind eps).pause false=1
        norm_num [mind,Holding.withClock,data,RationalMind.toInstance]
      rw [hpause] at hl
      have ht0 : 0 ≤ z.1 := (mul_nonneg (Nat.cast_nonneg m) (by norm_num)).trans hl
      have hh := ((D.native H false).search m).attained z.1 z.2 ha
      have hq := hh.2.2
      have hg : D.reads.guards false (D.realPath z.1) z.2 =
          mindActivity (D.state z.1) z.2-2 := by
        have hread : D.reads = (mind eps).reads := rfl
        rw [hread]
        simp [PhysicalNativeReads.guards,physicalReadState,mind,Holding.withClock,data,
          RationalMind.toInstance,
          RationalMind.readMap,linearRead_apply,mindActivity,PhysicalGlobalData.state]
      rw [hg] at hq
      exact False.elim (by linarith [hact z.1 ⟨ht0,hh.2.1⟩ z.2])

end
end MindFormal.A695LearningValue.Helpful
