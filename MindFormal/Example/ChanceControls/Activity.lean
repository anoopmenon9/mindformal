import MindFormal.Example.ChanceControls.DisplayAlgebra
import MindFormal.Run.ChanceControls.Decay
set_option linter.style.header false

/-! Bounds for carried activity and output reads, on the derived common
event. Neither contrast, native pulse nor vector-value read is frozen. -/
namespace MindFormal.ChanceControls.Native
noncomputable section
open Set MeasureTheory Protocol
open scoped NNReal BigOperators

theorem ideal_contrast_upper (z : Preparation) (p : Plan) (t : ℝ)
    (s : MindState Content 2 Unit Unit) (hs : PhysicalMindState s) (b : Bool) :
    normalizedTarget (3/5) (1/10) (idealInputs z (displayed p t) s)
      (contrastContent b) ≤ 1/10 := by
  by_cases h : ∃ j, t ∈ stageWindow j
  · obtain ⟨j,hj⟩ := h
    rw [displayed_at p hj]
    by_cases hb : b = side p j
    · subst b
      rw [ideal_contrast_target]
      have hP := (table_bounds (pair p j)).2.2.2.2.1
      have hd := (table_bounds (pair p j)).2.1
      have hx := add_nonneg (hs.1 2) (hs.1 3)
      have hc := mul_nonneg (chi_bounds z).1 hx
      have hp : 0 < Protocol.pool (pair p j)+chi z*(mindActivity s 2+mindActivity s 3) := by
        linarith
      unfold Arithmetic.contrastTarget
      apply max_le
      · rw [sub_le_iff_le_add, div_le_iff₀ hp]
        nlinarith
      · norm_num
    · have he : contrastContent b = oppositeContrast (side p j) := by
        cases b <;> cases hside : side p j <;>
          simp_all [contrastContent, oppositeContrast]
      rw [he, inactive_target]
      norm_num
  · rw [displayed_off p (by simpa only [not_exists] using h), zero_contrast_target]
    norm_num

theorem output_read (s : PhysicalState 8 2 Unit Unit) (i : Content) :
    mind.reads.scores false s i = mindActivity s.val i +
      small*mindValue s.val i 0 () - small*mindValue s.val i 1 () := by
  simp [mind, data, RationalMind.toInstance, RationalMind.readMap, linearRead_apply,
    PhysicalNativeReads.scores, physicalReadState, mindActivity, mindValue,
    Fin.sum_univ_succ, small, sub_eq_add_neg, add_assoc]

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
  (z : Preparation) (p : Plan) (ω : Ω)
local notation "R" => StateExperiment.supportHistory (experiment G hG z p) ω

theorem nu_eq : (R).data.activity.ν = 1 := by
  change mind.activity.ν = 1
  norm_num [mind, data, RationalMind.toInstance]

theorem noise_increment (hω : GoodRun G hG z p ω) {a t : ℝ}
    (ha : a ∈ Icc (0 : ℝ) horizon) (ht : t ∈ Icc (0 : ℝ) horizon) (i : Content) :
    |(R).driver t.toNNReal (.inr (.inl i))-
      (R).driver a.toNNReal (.inr (.inl i))| ≤ 2*allowance :=
  (abs_sub _ _).trans (by
    have h1 := (hω.2 t ht).2 (.inr (.inl i))
    have h2 := (hω.2 a ha).2 (.inr (.inl i))
    linarith)

theorem contrast_activity (hω : GoodRun G hG z p ω) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) horizon) (b : Bool) :
    mindActivity ((R).state t) (contrastContent b) ≤ 101/1000 := by
  have hT (s : ℝ) (hs : s ∈ Ioc 0 t) :
      (R).target (contrastContent b) s ≤ 1/10+1/10^12 := by
    have he := (abs_le.mp (target_error G hG z p ω hω ⟨hs.1.le, hs.2.trans ht.2⟩
      (contrastContent b))).2
    have hu := ideal_contrast_upper z p s ((R).state s) ((R).realPath s).property b
    linarith
  have hu := ((R).activity_from_bounds (contrastContent b) (by norm_num) ht.1
    (lo := 0) (hi := 1/10+1/10^12) (by norm_num) (by norm_num) (by norm_num)
    (b := 2*allowance) (by norm_num [allowance])
    (fun s hs ↦ ⟨((R).target_bounds _ s).1, hT s hs⟩)
    (fun s hs ↦ noise_increment G hG z p ω hω ⟨le_rfl, ht.1.trans ht.2⟩
      ⟨hs.1, hs.2.trans ht.2⟩ (contrastContent b))).2
  have hz : mindActivity ((R).state 0) (contrastContent b) = 0 := by
    rw [physicalGlobal_state_zero]
    rfl
  rw [nu_eq, hz] at hu
  dsimp only [referenceActivity] at hu
  norm_num only [zero_sub, one_mul, neg_one_mul, sub_zero] at hu
  have he := (Real.exp_pos (-t)).le
  norm_num [allowance] at hu
  nlinarith

theorem read_error (hω : GoodRun G hG z p ω) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) horizon) (i : Content) :
    |(R).reads.scores false ((R).realPath t) i-mindActivity ((R).state t) i| ≤ 1/10^12 := by
  have hv := (box_arrays (hω.2 t ht).1).2.2.2.2
  change |mind.reads.scores false ((R).realPath t) i-mindActivity ((R).state t) i| ≤ _
  rw [output_read]
  change |mindActivity ((R).state t) i+small*mindValue ((R).state t) i 0 ()-
    small*mindValue ((R).state t) i 1 ()-mindActivity ((R).state t) i| ≤ _
  have heq : mindActivity ((R).state t) i+small*mindValue ((R).state t) i 0 ()-
      small*mindValue ((R).state t) i 1 ()-mindActivity ((R).state t) i =
      small*mindValue ((R).state t) i 0 ()-small*mindValue ((R).state t) i 1 () := by ring
  rw [heq]
  calc
    _ ≤ |small*mindValue ((R).state t) i 0 ()|+|small*mindValue ((R).state t) i 1 ()| :=
      abs_sub _ _
    _ ≤ small*radiusW+small*radiusW := by
      simp only [abs_mul, abs_of_nonneg small_pos.le]
      exact add_le_add (mul_le_mul_of_nonneg_left (hv i 0) small_pos.le)
        (mul_le_mul_of_nonneg_left (hv i 1) small_pos.le)
    _ ≤ _ := by norm_num [small, smallQ, radiusW]

end
end MindFormal.ChanceControls.Native
