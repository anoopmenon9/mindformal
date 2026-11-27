import MindFormal.Example.A695LearningValue.HarmfulNoiseBudget

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Harmful
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

def Retained (D : PhysicalGlobalData 3 2 Unit Unit) (i : Fin 3) : Prop :=
  ∀ t ∈ Icc 0 (horizon : ℝ),need fixedPause ≤ mindActivity (D.state t) i

/-- The two originally encoded memory items are 0 and 1. The supported
associate remains in every pool but is not counted as an encoded item. -/
def retainedCount (D : PhysicalGlobalData 3 2 Unit Unit) : ℕ :=
  (if Retained D 0 then 1 else 0)+(if Retained D 1 then 1 else 0)

variable {Ω : Type*} [MeasurableSpace Ω]

theorem actual_initial (eps : ℝ) (heps : 0 < eps)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) :
    (actual eps heps G hG ω).state 0 = initialState fixedPause := by
  rw [physicalGlobal_state_zero]
  rfl

/-- A complete finite native loss event, with all original noise rows,
both writers, all values and traces, the full pool and actual race records. -/
theorem finite_loss (eps : ℝ) (heps : 0 < eps) {ζ : ℝ} (hζ : 0 < ζ)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (hsmall : eps ≤ smallAmplitude horizon ζ) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-ζ ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        retainedCount (actual eps heps G hG ω) = 1 ∧
        (∀ t ∈ Icc 0 (horizon : ℝ),
          need fixedPause < mindActivity ((actual eps heps G hG ω).state t) 0) ∧
        mindActivity ((actual eps heps G hG ω).state horizon) 1 < need fixedPause ∧
        (∀ t ∈ Icc 0 (horizon : ℝ),∀ i,
          1/40 < mindActivity ((actual eps heps G hG ω).state t) i) ∧
        (∀ i j,mindRelation ((actual eps heps G hG ω).state 0) i j = 0) ∧
        (∀ i j,0 < mindRelation
          ((actual eps heps G hG ω).state (fixedPause : ℝ)) i j) ∧
        (∀ m,(((actual eps heps G hG ω).native horizon false).search m).event = none) ∧
        ∀ m,(((actual eps heps G hG ω).native horizon true).search m).event =
          if m < 3 then some ((m : ℝ)*(fixedPause : ℝ),turn m) else none := by
  obtain ⟨good,hm,hp,hgood⟩ := finite_event eps heps horizon le_rfl hζ G hG hsmall
  refine ⟨good,hm,hp,?_⟩
  intro ω hω
  obtain ⟨_,hc,hr⟩ := hgood ω hω
  let D := actual eps heps G hG ω
  have he (t : ℝ) (ht : t ∈ Icc 0 (horizon : ℝ)) (c : Coord) :
      |D.state t c-(R 1 fixedPause).state t c| < recordRadius :=
    (norm_le_pi_norm (D.state t-(R 1 fixedPause).state t) c).trans_lt (hc t ht)
  have hfirst (t : ℝ) (ht : t ∈ Icc 0 (horizon : ℝ)) :
      need fixedPause < mindActivity (D.state t) 0 := by
    have hh := (abs_lt.mp (he t ht (.inr (.inl 0)))).1
    change -recordRadius < mindActivity (D.state t) 0-x 1 fixedPause 0 t at hh
    have hf := first_retained 1 fixedPause ht.1 ht.2
    have hb := retained_radius
    have hp := sq_pos_of_pos fixedPause.property.1
    unfold need chi at *
    linarith
  have hlost : mindActivity (D.state horizon) 1 < need fixedPause := by
    have hh := (abs_lt.mp (he horizon ⟨horizon.property,le_rfl⟩ (.inr (.inl 1)))).2
    change mindActivity (D.state horizon) 1-x 1 fixedPause 1 horizon < recordRadius at hh
    have hb := lost_radius
    have hl := second_endpoint_lost 1 fixedPause (by rfl)
    change x 1 fixedPause 1 horizon < need fixedPause at hl
    linarith
  have hcount : retainedCount D = 1 := by
    have hf : Retained D 0 := fun t ht ↦ (hfirst t ht).le
    have hn : ¬Retained D 1 := fun h ↦
      (not_lt_of_ge (h horizon ⟨horizon.property,le_rfl⟩)) hlost
    simp only [retainedCount,ite_eq_left hf,ite_eq_right hn,Nat.add_zero]
  have hact (t : ℝ) (ht : t ∈ Icc 0 (horizon : ℝ)) (i : Fin 3) :
      mindActivity (D.state t) i ≤ 101/100 := by
    have hh := (abs_lt.mp (he t ht (.inr (.inl i)))).2
    change mindActivity (D.state t) i-x 1 fixedPause i t < recordRadius at hh
    linarith [x_upper 1 fixedPause i ht.1,recordRadius_small]
  refine ⟨hcount,hfirst,hlost,?_,?_,?_,?_,?_⟩
  · intro t ht i
    have hh := (abs_lt.mp (he t ht (.inr (.inl i)))).1
    change -recordRadius < mindActivity (D.state t) i-x 1 fixedPause i t at hh
    linarith [(early_lower 1 fixedPause i ht.1 ht.2).1,recordRadius_small]
  · intro i j
    rw [actual_initial]
    rfl
  · intro i j
    have htH : (fixedPause : ℝ) ∈ Icc 0 (horizon : ℝ) :=
      ⟨fixedPause.property.1.le,by
        change (fixedPause : ℝ) ≤ 3*(fixedPause : ℝ)
        linarith [fixedPause.property.1]⟩
    have hh := (abs_lt.mp (he fixedPause htH (.inl (i,j)))).1
    change -recordRadius < mindRelation (D.state fixedPause) i j-
      w 1 fixedPause i j fixedPause at hh
    have hw := writer_lower 1 fixedPause htH.1 htH.2 i j
    have hb := retained_radius
    have hw1 : (3/5000000 : ℝ) ≤ w 1 fixedPause i j fixedPause := by
      calc
        (3/5000000 : ℝ) = (3/50)*(fixedPause : ℝ) := by norm_num [fixedPause]
        _ ≤ w 1 fixedPause i j fixedPause := hw
    norm_num [chi,fixedPause] at hb
    change 0 < mindRelation (D.state fixedPause) i j
    linarith
  · intro m
    cases ha : ((D.native horizon false).search m).event with
    | none => rfl
    | some z =>
      have hl := native_event_time_lower (D.native horizon false) m z.1 z.2 ha
      have hpause : D.pause false = 1 := by
        change (mind eps fixedPause).pause false = 1
        norm_num [mind,Holding.withClock,data,RationalMind.toInstance]
      rw [hpause] at hl
      have ht0 : 0 ≤ z.1 := (mul_nonneg (Nat.cast_nonneg m) (by norm_num)).trans hl
      have hh := ((D.native horizon false).search m).attained z.1 z.2 ha
      have hq := hh.2.2
      have hg : D.reads.guards false (D.realPath z.1) z.2 =
          mindActivity (D.state z.1) z.2-2 := by
        have hread : D.reads = (mind eps fixedPause).reads := rfl
        rw [hread]
        simp [PhysicalNativeReads.guards,physicalReadState,mind,Holding.withClock,data,
          RationalMind.toInstance,RationalMind.readMap,linearRead_apply,mindActivity,
          PhysicalGlobalData.state]
      rw [hg] at hq
      exact False.elim (by linarith [hact z.1 ⟨ht0,hh.2.1⟩ z.2])
  · intro m
    rw [hr]
    by_cases hm : m < 3
    · have hmH : (m : ℝ)*(fixedPause : ℝ) ≤ horizon :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hm.le) fixedPause.property.1.le
      simp only [hm,hmH,and_self,ite_true]
    · simp only [hm,false_and,ite_false]

end
end MindFormal.A695LearningValue.Harmful
