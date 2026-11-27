import MindFormal.Example.Overlap.TeachingEvent
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Continued live writing during a source availability test. No writer
is frozen in the actual mind; the held matrix is only a comparison object. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set
attribute [local instance] Classical.propDecidable

theorem test_error_given_box (X : PhysicalGlobalData 18 1 Unit Unit)
    (hd : X.data = (mind noise).drift) (B : Bank) (hbank : ∀ l,
      |mindRelation (X.state (trainEnd B)) (receiver l) (sender l)-B.weight l| ≤ gamma/4)
    {T t : ℝ} (hξ : DriverBound X T) (hT : trainEnd B+H ≤ T)
    (ht : t ∈ Icc (trainEnd B) (trainEnd B+H))
    (hbox : ∀ u ∈ Ioo (trainEnd B) t, teachingBox (X.state u))
    (hin : ∀ u ∈ Ioo (trainEnd B) t, ∀ i, X.input u i ∈ Icc (0 : ℝ) 1)
    (l : Fin 324) :
    |mindRelation (X.state t) (receiver l) (sender l)-B.weight l| ≤ testWriterError := by
  have ha := (training_duration_bounds B).1.le
  have hdft := X.coord_bound_from (.inl (receiver l,sender l)) rfl ha ht.1 (fun u hu ↦ by
    rw [hd]
    exact test_writer_bound _ (hbox u hu) (hin u hu) (pulse_interval X u) _ _)
  have hinc := driver_increment hξ ha (ha.trans ht.1)
    ((by norm_num [H] : trainEnd B ≤ trainEnd B+H).trans hT) (ht.2.trans hT)
    (.inl (receiver l,sender l))
  have h1 : |mindRelation (X.state t) (receiver l) (sender l)-
      mindRelation (X.state (trainEnd B)) (receiver l) (sender l)| ≤ m*Ftest*(t-trainEnd B)+2*bN :=
    hdft.trans (add_le_add le_rfl hinc)
  have h2 := hbank l
  have htri := (abs_sub_le (mindRelation (X.state t) (receiver l) (sender l))
    (mindRelation (X.state (trainEnd B)) (receiver l) (sender l)) (B.weight l)).trans (add_le_add h1 h2)
  have htime : t-trainEnd B ≤ H := by linarith [ht.2]
  have hmf : 0 ≤ m*Ftest := mul_nonneg m_pos.le (by norm_num [Ftest])
  have hh := mul_le_mul_of_nonneg_left htime hmf
  dsimp [testWriterError]
  linarith

/-- The actual continued test stays within gamma of every taught row,
with all D4 and value coordinates live. The artificial W=4 exit closes. -/
theorem test_rows_control (X : PhysicalGlobalData 18 1 Unit Unit)
    (hd : X.data = (mind noise).drift) (B : Bank) (htaught : Taught B X)
    {T : ℝ} (hξ : DriverBound X T) (hT : trainEnd B+H ≤ T)
    (hin : ∀ u ∈ Ioo (trainEnd B) (trainEnd B+H), ∀ i, X.input u i ∈ Icc (0 : ℝ) 1) :
    ∀ t ∈ Icc (trainEnd B) (trainEnd B+H), ∀ l,
      |mindRelation (X.state t) (receiver l) (sender l)-B.weight l| < gamma := by
  have ha := (training_duration_bounds B).1.le
  have hH : 0 ≤ H := by norm_num [H]
  let W : C(HorizonTime H, Fin 324 → ℝ) :=
    ⟨fun t l ↦ mindRelation (X.state (trainEnd B+t)) (receiver l) (sender l),by
      apply continuous_pi
      intro l
      exact (continuous_apply _).comp (X.state.continuous.comp
        (continuous_const.add continuous_subtype_val))⟩
  have hE : 0 ≤ testWriterError := by
    have := gamma_pos; have := m_pos; have := bN_pos
    dsimp [testWriterError,Ftest,H]
    positivity
  have hsmall : 2+testWriterError < K := by
    have hh := test_writer_error_small
    have hg := gamma_bounds.2.1
    norm_num [K] at *
    linarith
  have hW0 : ‖W ⟨0,le_rfl,hH⟩‖ < K := by
    have hh : ‖W ⟨0,le_rfl,hH⟩‖ ≤ 2+gamma/4 := by
      apply (pi_norm_le_iff_of_nonneg (by have := gamma_pos; positivity)).mpr
      intro l
      have hb := (htaught.bank_error l).le
      have ht := abs_sub_le (mindRelation (X.state (trainEnd B)) (receiver l) (sender l)) (B.weight l) 0
      simp only [sub_zero,abs_of_nonneg (B.nonnegative l)] at ht
      change |mindRelation (X.state (trainEnd B+0)) (receiver l) (sender l)| ≤ 2+gamma/4
      rw [add_zero]
      linarith [B.capped l]
    have hg := gamma_bounds.2.1
    norm_num [K] at *
    linarith
  have hmake (t : HorizonTime H)
      (hp : ∀ u : HorizonTime H, u ≤ t → ‖W u‖ ≤ K) :
      ∀ u ∈ Ioo (trainEnd B) (trainEnd B+t), teachingBox (X.state u) := by
    intro u hu
    have huT : u ≤ T := (by linarith [hu.2,t.property.2] : u ≤ trainEnd B+H).trans hT
    have hu0 : 0 ≤ u := ha.trans hu.1.le
    have hun := activity_trace_unit_box X hd htaught.blank_start hξ ⟨hu0,huT⟩
    refine ⟨(X.realPath u).property,hun.1,hun.2,fun i j ↦ ?_⟩
    let v : HorizonTime H := ⟨u-trainEnd B,by linarith [hu.1],by linarith [hu.2,t.property.2]⟩
    have hb := (norm_le_pi_norm (W v) (edgeIndex i j)).trans (hp v (by change u-trainEnd B ≤ t; linarith [hu.2]))
    have he : trainEnd B+(u-trainEnd B) = u := by ring
    simpa only [W,v,ContinuousMap.coe_mk,he,(edge_decode i j).1,(edge_decode i j).2,
      Real.norm_eq_abs] using hb
  have hstrict : ∀ t : HorizonTime H, ‖W t‖ < K := by
    by_contra hex
    push Not at hex
    obtain ⟨t,_htpos,hcontact,hpre⟩ := continuousPath_first_exit hH W hW0 hex
    have herr := test_error_given_box X hd B (fun l ↦ (htaught.bank_error l).le) hξ hT
      ⟨by linarith [t.property.1],by linarith [t.property.2]⟩ (hmake t hpre)
      (fun u hu ↦ hin u ⟨hu.1,by linarith [hu.2,t.property.2]⟩)
    have hnorm : ‖W t‖ ≤ 2+testWriterError := by
      apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ 2+testWriterError)).mpr
      intro l
      have hb := herr l
      have ht := abs_sub_le (mindRelation (X.state (trainEnd B+t)) (receiver l) (sender l)) (B.weight l) 0
      simp only [sub_zero,abs_of_nonneg (B.nonnegative l)] at ht
      change |mindRelation (X.state (trainEnd B+t)) (receiver l) (sender l)| ≤ 2+testWriterError
      linarith [B.capped l]
    linarith
  intro t ht l
  let v : HorizonTime H := ⟨t-trainEnd B,by linarith [ht.1],by linarith [ht.2]⟩
  have he : trainEnd B+v = t := by dsimp [v]; ring
  have herr := test_error_given_box X hd B (fun l ↦ (htaught.bank_error l).le) hξ hT ht
    (by simpa only [he] using hmake v (fun u _ ↦ (hstrict u).le))
    (fun u hu ↦ hin u ⟨hu.1,hu.2.trans_le ht.2⟩) l
  exact herr.trans_lt test_writer_error_small

end
end MindFormal.OverlapSource
