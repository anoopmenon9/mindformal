import MindFormal.Example.A695LearningValue.FormationMeasurable

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Formation
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A positive set of actual original-noise runs passes the first whole
battery. The values, gain, both records and the received stream are derived. -/
theorem passing_event (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (K : ℕ) (hK : 1 ≤ K) :
    ∃ good : Set Ω, MeasurableSet good ∧ 0 < G.μ good ∧
      ∀ ω ∈ good, (∀ t, 0 ≤ t → (global G hG ω).input t = input t) ∧
        live (global G hG ω) ∧ record (global G hG ω) (horizon K) ∧
          formedBy (global G hG ω) K := by
  obtain ⟨r,hr,hrs,htest⟩ := passing_radius
  obtain ⟨l,hl,hls,hlive⟩ := live_radius true
  have hd : 0 < min r l := lt_min hr hl
  have hrd : min r l/2 ≤ r := by linarith [min_le_left r l]
  have hld : min r l/2 ≤ l := by linarith [min_le_right r l]
  obtain ⟨good,hm,hp,hall⟩ := path_positive G hG true (horizon K) hd
    ((min_le_left r l).trans hrs)
  refine ⟨good,hm,hp,fun ω hω ↦ ?_⟩
  obtain ⟨hu,hs,hrec⟩ := hall ω hω
  have ht (a : Fin 5) : 0 < test a ((global G hG ω).state (readTime a)) :=
    htest a _ (((hs _ (read_mem K a)).1).trans hrd)
  have hv (a : Fin 3) : 0 < liveTest a ((global G hG ω).state 1) :=
    hlive a _ (((hs 1 (one_mem K)).1).trans hld)
  have hmar (t : ℝ) (ht : t ∈ Icc 0 (horizon K : ℝ)) (i : Fin 4) :
      nativeMargin (global G hG ω) t i = margin (input t) ((global G hG ω).state t) i :=
    native_margin_eq G hG ω t (hu t ht.1) (hs t ht).2 i
  have h3 := ht 0
  have h4 := ht 1
  have h5 := ht 2
  have h60 := ht 3
  have h61 := ht 4
  change 0 < margin (input 3) ((global G hG ω).state 3) 2 at h3
  change 0 < -margin (input 4) ((global G hG ω).state 4) 2 at h4
  change 0 < -margin (input 5) ((global G hG ω).state 5) 2 at h5
  change 0 < margin (input 6) ((global G hG ω).state 6) 0 at h60
  change 0 < margin (input 6) ((global G hG ω).state 6) 1 at h61
  have hb : battery (global G hG ω) 0 := by
    norm_num only [battery,recurrence,Nat.cast_zero,mul_zero,zero_add]
    rw [hmar 3 (read_mem K 0),hmar 4 (read_mem K 1),hmar 5 (read_mem K 2),
      hmar 6 (read_mem K 3) 0,hmar 6 (read_mem K 3) 1]
    exact ⟨h3,neg_pos.mp h4,neg_pos.mp h5,h60,h61⟩
  exact ⟨hu,live_of_radius G hG ω hu hv,hrec,0,by omega,hb⟩

/-- A second positive set, on the same original experiment, fails every
forward battery through K while keeping the same active stream and records. -/
theorem failing_event (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (K : ℕ) :
    ∃ good : Set Ω, MeasurableSet good ∧ 0 < G.μ good ∧
      ∀ ω ∈ good, (∀ t, 0 ≤ t → (global G hG ω).input t = input t) ∧
        live (global G hG ω) ∧ record (global G hG ω) (horizon K) ∧
          ¬formedBy (global G hG ω) K := by
  obtain ⟨r,hr,hrs,htest⟩ := failing_radius K
  obtain ⟨l,hl,hls,hlive⟩ := live_radius false
  have hd : 0 < min r l := lt_min hr hl
  have hrd : min r l/2 ≤ r := by linarith [min_le_left r l]
  have hld : min r l/2 ≤ l := by linarith [min_le_right r l]
  obtain ⟨good,hm,hp,hall⟩ := path_positive G hG false (horizon K) hd
    ((min_le_left r l).trans hrs)
  refine ⟨good,hm,hp,fun ω hω ↦ ?_⟩
  obtain ⟨hu,hs,hrec⟩ := hall ω hω
  have hv (a : Fin 3) : 0 < liveTest a ((global G hG ω).state 1) :=
    hlive a _ (((hs 1 (one_mem K)).1).trans hld)
  refine ⟨hu,live_of_radius G hG ω hu hv,hrec,?_⟩
  rintro ⟨m,hm,hb⟩
  have hf := htest ⟨m,hm⟩ ((global G hG ω).state (recurrence m))
    (((hs _ (recurrence_mem K m hm)).1).trans hrd)
  have he := native_margin_eq G hG ω (recurrence m)
    (hu _ (recurrence_mem K m hm).1) (hs _ (recurrence_mem K m hm)).2 2
  have hb' := hb.1
  rw [he] at hb'
  exact (not_lt_of_ge hb'.le) hf

/-- The native events, not prescribed-reference outcomes, have positive
original mass on both sides of every finite recurrence cutoff. The explicit
measurable witnesses also carry the common received stream and both records. -/
theorem positive_both (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (K : ℕ) (hK : 1 ≤ K) :
    0 < G.μ {ω | formedBy (global G hG ω) K} ∧
    0 < G.μ {ω | ¬formedBy (global G hG ω) K} ∧
    ∃ pass fail : Set Ω,
      MeasurableSet pass ∧ MeasurableSet fail ∧
      0 < G.μ pass ∧ 0 < G.μ fail ∧
      (∀ ω ∈ pass, live (global G hG ω) ∧ formedBy (global G hG ω) K) ∧
      (∀ ω ∈ fail, live (global G hG ω) ∧ ¬formedBy (global G hG ω) K) ∧
      ∀ ω ∈ pass, ∀ ω' ∈ fail,
        (∀ t, 0 ≤ t → (global G hG ω).input t = input t ∧
          (global G hG ω').input t = input t) ∧
        ∀ c m, (((global G hG ω).native (horizon K) c).search m).event =
          (((global G hG ω').native (horizon K) c).search m).event := by
  obtain ⟨pass,hmp,hpp,hpass⟩ := passing_event G hG K hK
  obtain ⟨fail,hmf,hpf,hfail⟩ := failing_event G hG K
  refine ⟨hpp.trans_le (measure_mono ?_),hpf.trans_le (measure_mono ?_),
    pass,fail,hmp,hmf,hpp,hpf,?_,?_,?_⟩
  · exact fun ω hω ↦ (hpass ω hω).2.2.2
  · exact fun ω hω ↦ (hfail ω hω).2.2.2
  · exact fun ω hω ↦ ⟨(hpass ω hω).2.1,(hpass ω hω).2.2.2⟩
  · exact fun ω hω ↦ ⟨(hfail ω hω).2.1,(hfail ω hω).2.2.2⟩
  · intro ω hω ω' hω'
    exact ⟨fun t ht ↦ ⟨(hpass ω hω).1 t ht,(hfail ω' hω').1 t ht⟩,
      same_record G hG ω ω' (horizon K) (hpass ω hω).2.2.1 (hfail ω' hω').2.2.1⟩

end
end MindFormal.A695LearningValue.Formation
