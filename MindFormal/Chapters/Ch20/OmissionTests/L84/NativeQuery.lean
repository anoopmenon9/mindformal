import MindFormal.Chapters.Ch20.OmissionTests.L84.QueryReads

set_option linter.style.header false

/-! Opposite first native responses from the complete query bounds.
This pathwise theorem keeps the initial release, all output exclusions,
the finite ramp, III's read contribution and the original innovations. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (noise : ℝ)

theorem query_first_native (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift)
    (hreads : G.reads = (exposureInstance hν hlam noise).reads) (arm : Bool)
    (hνlarge : (10 ^ 60 : ℝ) ≤ (ν : ℝ)) {b : ℝ} (hb : b ≤ 1 / 10 ^ 60)
    (hstart : ∀ i, G.x 4 i ≤ 1 / 10 ^ 10)
    (hinput : ∀ u ∈ Icc (4 : ℝ) (4 + queryDuration ν), G.input u = omissionQuery)
    (hloads : ∀ u ∈ Icc (4 : ℝ) (4 + queryDuration ν),
      QueryLoadBounds (assembledInputs (exposureInstance hν hlam noise).drift
        omissionQuery (G.pulse u) (G.state u)) (queryRoute arm) (G.x u 2) (G.x u 3))
    (hnoise : ∀ u ∈ Icc (0 : ℝ) (4 + queryDuration ν), ∀ k : Fin 6,
      |G.driver u.toNNReal (.inr (.inl k))| ≤ b)
    (hearly : ∀ t ∈ Icc (0 : ℝ) 4, ∀ i : Fin 6, i.val < 2 → G.x t i ≤ 1 / 500)
    (hvalue : ∀ t ∈ Icc (0 : ℝ) 5, ∀ i, |mindValue (G.state t) i 0 ()| ≤ 1 / 500) :
    ∃ t ∈ Icc (4 : ℝ) (4+queryDuration ν),
      ((G.native 5 false).search 0).event = some (t,if arm then 1 else 0) := by
  let U := 4+queryDuration ν
  let p := 4+10 / (ν : ℝ)
  let winner : Fin 6 := if arm then 1 else 0
  let rival : Fin 6 := if arm then 0 else 1
  let c : ℝ := if arm then 11 / 100 else 7 / 50
  let cap : ℝ := if arm then 1 / 50 else 9 / 100
  have hνR : 0 < (ν : ℝ) := by exact_mod_cast hν
  have hνeq : G.data.activity.ν = (ν : ℝ) := by
    rw [hdata]
    simp [exposureInstance,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]
  have h4U : 4 ≤ U := by
    dsimp [U]
    linarith [query_duration_positive hν]
  have hU5 : U ≤ 5 := by
    have hD : queryDuration ν ≤ 1 := by
      rw [queryDuration,div_le_iff₀ hνR]
      linarith
    dsimp [U]
    linarith
  have h4p : 4 ≤ p := by
    have hh : 0 ≤ 10 / (ν : ℝ) := div_nonneg (by norm_num) hνR.le
    dsimp [p]
    linarith
  have hpU : p ≤ U := by
    dsimp [p,U,queryDuration]
    have hh : 10 / (ν : ℝ) ≤ 100 / (ν : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hνR.le
    linarith
  have hp0 : 0 ≤ p := by linarith
  have htarget := query_target_corridor hν hlam noise G hdata arm hb hstart hinput hloads
    (fun u hu k ↦ hnoise u ⟨by linarith [hu.1],hu.2⟩ k)
  have hv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 5) (i : Fin 6) :=
    query_value_read_bill hν hlam noise G hreads (hvalue t ht) i
  have hwin : (1 / 10 : ℝ) ≤ G.reads.scores false (G.realPath U) winner := by
    have hh := (omission_activity_read_bounds G winner hp0 hpU
      (fun u hu ↦ hnoise u hu winner)
      (fun u hu ↦ ⟨htarget.2 u hu,(G.target_bounds winner u).2.le⟩)).1
    have hnon : 0 ≤ G.x p winner := (G.realPath p).property.1 winner
    have hm := referenceActivity_start_mono (ν := G.data.activity.ν) (c := c)
      (t := U-p) hnon
    have htime : (ν : ℝ)*(U-p) = 90 := by
      dsimp [U,p,queryDuration]
      field_simp
      ring
    have he : Real.exp (-G.data.activity.ν*(U-p)) ≤ 1 / 10000 := by
      rw [hνeq,neg_mul,htime]
      exact query_exp_ramp (by norm_num : (10 : ℝ) ≤ 90)
    rw [neg_mul] at he
    have hbv := (abs_le.mp (hv U ⟨by linarith,hU5⟩ winner)).1
    change referenceActivity G.data.activity.ν c (G.x p winner) (U-p)-4*b ≤ G.x U winner at hh
    dsimp only [c] at hm
    change referenceActivity G.data.activity.ν c 0 (U-p) ≤
      referenceActivity G.data.activity.ν c (G.x p winner) (U-p) at hm
    cases arm <;> norm_num [c,referenceActivity] at hm hh ⊢ <;> linarith
  have hrival (t : ℝ) (ht : t ∈ Icc (4 : ℝ) U) :
      G.reads.scores false (G.realPath t) rival < 1 / 10 := by
    have hs : G.x 4 rival ≤ cap := by cases arm <;> norm_num [cap] <;> linarith [hstart rival]
    have hh := (omission_activity_read_bounds G rival (by norm_num : (0 : ℝ) ≤ 4) ht.1
      (fun u hu ↦ hnoise u ⟨hu.1,hu.2.trans ht.2⟩ rival)
      (fun u hu ↦ ⟨(G.target_bounds rival u).1,htarget.1 u ⟨hu.1,hu.2.trans ht.2⟩⟩)).2
    have hm := referenceActivity_start_mono (ν := G.data.activity.ν) (c := cap)
      (t := t-4) hs
    have hbv := (abs_le.mp (hv t ⟨by linarith [ht.1],ht.2.trans hU5⟩ rival)).2
    change G.x t rival ≤ referenceActivity G.data.activity.ν cap (G.x 4 rival) (t-4)+4*b at hh
    simp only [referenceActivity,sub_self,zero_mul,add_zero] at hm
    cases arm <;> norm_num [cap,referenceActivity] at hm hh ⊢ <;> linarith
  have hrelease := (G.native 5 false).initial_release
  apply native_first_certificate ((G.native 5 false).search 0) winner (L := 4)
    (by rw [hrelease]; linarith) hU5
  · intro t hrt ht i
    rw [hrelease] at hrt
    rw [query_output_guard hν hlam noise G hreads]
    split_ifs with hi
    · have hx := hearly t ⟨hrt,ht.le⟩ i hi
      have hh := (abs_le.mp (hvalue t ⟨hrt,ht.le.trans (by norm_num)⟩ i)).2
      linarith
    · norm_num
  · rw [query_output_guard hν hlam noise G hreads]
    have hi : winner.val < 2 := by cases arm <;> norm_num [winner]
    rw [ite_eq_left hi]
    rw [query_output_score hν hlam noise G hreads] at hwin
    linarith
  · intro t ht i hi hqual
    rw [query_output_guard hν hlam noise G hreads] at hqual
    split_ifs at hqual with hout
    · have hir : i = rival := by
        cases arm
        · change i = 1
          have hi0 : i ≠ (0 : Fin 6) := hi
          apply Fin.ext
          have hval : i.val ≠ 0 := by
            intro he
            exact hi0 (Fin.ext he)
          norm_num
          omega
        · change i = 0
          have hi1 : i ≠ (1 : Fin 6) := hi
          apply Fin.ext
          have hval : i.val ≠ 1 := by
            intro he
            exact hi1 (Fin.ext he)
          norm_num
          omega
      subst i
      have hh := hrival t ht
      rw [query_output_score hν hlam noise G hreads] at hh
      exact False.elim (by linarith)
    · norm_num at hqual

end
end MindFormal.OmissionTests.L84
