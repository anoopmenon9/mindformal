import MindFormal.Example.A617Judgment.SequentialNative
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment.Sequential
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Noise → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B} {ω : Ω}

namespace PathCertificate
variable {different : Bool} {r : Native different false hB} {L : r.Regulator}
  (C : PathCertificate L ω)

theorem awareness_dominates {t : ℝ} (ht : t ∈ Icc 0 (11 / 5 : ℝ)) :
    49 / 100 ≤ mindActivity (C.path.state t) 4 ∧
    ∀ i : Fin 5, i ≠ 4 → mindActivity (C.path.state t) i ≤ 251 / 1000 := by
  constructor
  · have hb := sharp_activity_bounds C.path 4 ht.1
      (fun s hs ↦ C.noise _ _ (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans ht.2)))
      (a:=11 / 20) (b:=1) (fun s hs ↦ by
        simpa using C.broad_target ⟨hs.1,hs.2.trans ht.2⟩
          ((broad_checked different false (stage s)).2.2.1 rfl).2)
    rw [C.nu,C.initial] at hb
    norm_num [mindActivity,start,RedundantPrice.held] at hb
    have he : Real.exp (-t) ≤ 1 := by
      simpa using Real.exp_le_exp.mpr (show -t ≤ 0 by linarith [ht.1])
    simp only [mindActivity]
    nlinarith [hb.1]
  · intro i hi
    by_cases h01 : i = 0 ∨ i = 1
    · have hh := C.zero_start_upper i hi ht (cap:=1 / 4) (by norm_num) (by
        intro s hs
        have hsH : s ∈ Icc 0 (11 / 5 : ℝ) := ⟨hs.1,hs.2.trans ht.2⟩
        have hf := ((broad_checked different false (stage s)).2.2.1 rfl).1
        rcases h01 with rfl | rfl
        · simpa using (C.broad_target hsH (hf 0)).2
        · simpa using (C.broad_target hsH (hf 1)).2)
      linarith
    · have hh := C.slot_bounds ht
      have h23 : i = 2 ∨ i = 3 := by omega
      rcases h23 with rfl | rfl <;> cases different <;>
        norm_num at hh ⊢ <;> linarith [hh.1,hh.2]

include C in
theorem awareness_event (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 (11 / 5 : ℝ))
    (hr : (actual L).nativeRelease (11 / 5) ω () true k = t) :
    ((actual L).nativeSearch (11 / 5) ω () true k).event = some (t,4) := by
  have hb := C.awareness_dominates ht
  apply release_event true k ht hr 4
  · rw [C.native_guard true 4 ht]
    norm_num only [ite_true]
    linarith [hb.1]
  · intro j _ hj
    rw [C.native_score true j ht,C.native_score true 4 ht]
    norm_num only [ite_true,add_zero]
    linarith [hb.2 j hj,hb.1]

include C in
theorem awareness_records :
    ((actual L).records (11 / 5) ω () true).val.val 0 = ((0 : ℝ),Sum.inl 4) ∧
    ((actual L).records (11 / 5) ω () true).val.val 1 = ((11 / 10 : ℝ),Sum.inl 4) := by
  have h0 : (actual L).nativeRelease (11 / 5) ω () true 0 = 0 := by
    simpa using initial_release (L:=L) (ω:=ω) true
  have e0 := C.awareness_event 0 (by norm_num : (0 : ℝ) ∈ Icc 0 (11 / 5 : ℝ)) h0
  let S := (actual L).nativeSchedule (11 / 5) ω () true
  have e0' : (S.search 0).event = some (0,4) := e0
  have hp : mind.pause true = (11 / 10 : ℝ) := by
    norm_num [mind,RationalMind.toInstance,data]
  have h1' : S.release 1 = (11 / 10 : ℝ) := by
    have hh := S.next_release 0 0 4 e0'
    simpa [actual,PrimitiveGroup.NativeContinuation.Regulator.observed,primitive,hp] using hh
  have h1 : (actual L).nativeRelease (11 / 5) ω () true 1 = 11 / 10 := by
    change max (S.release 1) 0 = 11 / 10
    rw [h1']; norm_num
  have e1 := C.awareness_event 1
    (by norm_num : (11 / 10 : ℝ) ∈ Icc 0 (11 / 5 : ℝ)) h1
  constructor
  · rw [(actual L).native_record_slot,e0]
  · rw [(actual L).native_record_slot,e1]

end PathCertificate
end
end MindFormal.A617Judgment.Sequential
