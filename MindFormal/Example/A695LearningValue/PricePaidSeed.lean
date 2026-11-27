import MindFormal.Example.A695LearningValue.PriceFutureDriver

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The explicit finite row comparison, not its infinite limit, is
selected for the acquired native bank. -/
theorem finite_rows (priced : Bool) {d : ℝ} (hd : 0 < d) :
    ∃ t : ℝ, 0 ≤ t ∧ ‖rows priced t-limitingRow priced‖ < d := by
  have he := (rows_limit priced).eventually (Metric.ball_mem_nhds _ hd)
  obtain ⟨t,ht⟩ := eventually_atTop.mp he
  refine ⟨max t 0,le_max_right _ _,?_⟩
  simpa only [Metric.mem_ball,dist_eq_norm] using ht (max t 0) (le_max_left _ _)

theorem prep_endpoint_row_error (information priced : Bool) (v : Fin 2 → ℝ)
    (W : Fin 7 → Fin 7 → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hW : ‖W - (if information then 0 else limitingRow priced)‖ ≤ d) :
    ‖prepState true priced 0 W v 8-
      pulseState information priced 0 v (trainingTrace priced) 0‖ ≤ d := by
  rw [← commonPrep_endpoint information priced v]
  have hh (t : ℝ) (ht : 1 ≤ t) : Real.smoothTransition t=1 :=
    Real.smoothTransition.one_of_one_le ht
  apply (pi_norm_le_iff_of_nonneg hd).mpr
  intro c
  rcases c with ⟨i,j⟩ | (i | (iba | il))
  · change |(fineSeed i j*Real.smoothTransition 8+
      (W i j-fineSeed i j)*Real.smoothTransition (8-4))-
      (fineSeed i j*Real.smoothTransition 8+
      ((if information then (0:ℝ) else limitingRow priced i j)-fineSeed i j)*
        Real.smoothTransition (8-4))| ≤ d
    rw [hh 8 (by norm_num),hh (8-4) (by norm_num)]
    have hc := (norm_le_pi_norm
      ((W-(if information then 0 else limitingRow priced)) i) j).trans
      ((norm_le_pi_norm (W-(if information then 0 else limitingRow priced)) i).trans hW)
    cases information <;> simp only [Bool.false_eq_true,ite_false,ite_true,Pi.sub_apply,
      Pi.zero_apply,Real.norm_eq_abs,mul_one] at hc ⊢
    all_goals (convert hc using 1; congr 1; ring)
  · simpa [prepState] using hd
  · simpa [prepState] using hd
  · simpa [prepState] using hd

/-- A seed is measured at the training cut and has positive paid
probability. Both later views share its entire native training state.
The hub bank is acquired from zero and strictly positive. -/
theorem paid_seed (information priced : Bool) (P : ReadBudget information)
    {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) :
    ∃ (dose : ℝ) (seed : Set Ω), 0 ≤ dose ∧ MeasurableSet seed ∧
      MeasurableSet[G.filtration 8] seed ∧ 0 < G.μ seed ∧
      ‖rows priced dose-limitingRow priced‖ < P.d/2 ∧
      ∀ ω ∈ seed, ∀ view : Fin 2,
        (nativeExperiment information priced view
          P.s_positive hn G hG).data.toPhysicalNoiseData.Good ω ∧
        ‖(nativeGlobal information priced view P.s_positive hn G hG ω).state 8-
          pulseState information priced view (fun _ ↦ P.v) (trainingTrace priced) 0‖ ≤ P.d ∧
        (∀ b, 0 < mindValue
          ((nativeGlobal information priced view P.s_positive hn G hG ω).state 8) hub b ()) ∧
        (nativeGlobal information priced view P.s_positive hn G hG ω).state 8=
          (nativeGlobal information priced 0 P.s_positive hn G hG ω).state 8 := by
  obtain ⟨dose,hdose,hrows⟩ := finite_rows priced (half_pos P.d_positive)
  let W := if information then 0 else rows priced dose
  have hW : ‖W - (if information then 0 else limitingRow priced)‖ ≤ P.d/2 := by
    cases information
    · exact hrows.le
    · simpa only [W,ite_true,sub_self,norm_zero] using (half_pos P.d_positive).le
  obtain ⟨seed,hm,hpast,hpos,hall⟩ := common_training_positive information priced
    P.s_positive hn G hG W (fun _ ↦ P.v) P.d_positive
  refine ⟨dose,seed,hdose,hm,hpast,hpos,hrows,?_⟩
  intro ω hω view
  obtain ⟨hg,hstate,_⟩ := hall ω hω view
  have he := hstate 8 ⟨by norm_num,le_rfl⟩
  have hnorm := prep_endpoint_row_error information priced (fun _ ↦ P.v) W
    (half_pos P.d_positive).le hW
  have hv (b : Fin 2) : 0 < mindValue
      ((nativeGlobal information priced view P.s_positive hn G hG ω).state 8) hub b () := by
    have hh := (norm_le_pi_norm
      ((nativeGlobal information priced view P.s_positive hn G hG ω).state 8-
        prepState true priced 0 W (fun _ ↦ P.v) 8) (.inr (.inr (.inl (hub,b,()))))).trans he
    have hprep : mindValue (prepState true priced 0 W (fun _ ↦ P.v) 8) hub b ()=P.v := by
      simp [prepState,mindValue,Real.smoothTransition.one_of_one_le (by norm_num : (1:ℝ)≤8-1)]
    change |mindValue ((nativeGlobal information priced view P.s_positive hn G hG ω).state 8)
      hub b ()-mindValue (prepState true priced 0 W (fun _ ↦ P.v) 8) hub b ()| ≤ P.d/2 at hh
    rw [hprep] at hh
    linarith [(abs_le.mp hh).1,P.entering_value,P.v_positive]
  refine ⟨hg,?_,hv,native_training_same information priced view P.s_positive hn G hG ω
    (hall ω hω 0).1 8 ⟨by norm_num,le_rfl⟩⟩
  have hview : pulseState information priced view (fun _ ↦ P.v) (trainingTrace priced) 0=
      pulseState information priced 0 (fun _ ↦ P.v) (trainingTrace priced) 0 := by
    ext c
    rcases c with ij | (i | (iba | il))
    · rfl
    · simp [pulseState,pulseLevel]
    · rfl
    · simp [pulseState,expConv_zero]
  rw [hview]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (prepState true priced 0 W (fun _ ↦ P.v) 8) _).trans
    (by linarith)

end
end MindFormal.A695LearningValue.Price
