import MindFormal.Example.A695LearningValue.LearningLeading
import MindFormal.Example.A595Carried.OmissionRestart

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried A595Carried.Omission
open scoped NNReal BigOperators

variable {N : ℕ}

theorem blank_field_bound (P : Parameters) (D : Display N)
    {t K E : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hu : D.input t = 0)
    (hx : ∀ l, mindActivity ((reference P D).state t) l ≤ E)
    (hw : ∀ i j, |mindRelation ((reference P D).state t) i j| ≤ K)
    (i j : Fin N) :
    |assembledDrift (reference P D).data ((reference P D).input t)
      ((reference P D).pulse t) ((reference P D).state t) (.inl (i,j))| ≤
        P.m*(1+(N+1)*K)*E := by
  let x := mindActivity ((reference P D).state t)
  let r := fun l ↦ mindTrace ((reference P D).state t) l ()
  let w := mindRelation ((reference P D).state t)
  let pred := ∑ l,w i l*x l
  have hc := reference_caps P D t ht
  have hp : |pred| ≤ N*K*E := neutral_prediction_bound _ hK hE
    (fun l ↦ by rw [abs_of_nonneg (hc.1 l).1]; exact hx l) hw i
  have hr : |r j| ≤ 1 := by
    rw [abs_of_nonneg (hc.2 j).1]
    exact (hc.2 j).2
  have hxr : |x i| ≤ E := by
    rw [abs_of_nonneg (hc.1 i).1]
    exact hx i
  have hrw : |r j-w i j| ≤ 1+K := (abs_sub _ _).trans (add_le_add hr (hw i j))
  have hb0 : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  have hfirst : |(1-P.β)*r j*(-pred)| ≤ N*K*E := by
    rw [abs_mul,abs_mul,abs_of_nonneg hb0,abs_neg]
    have hb : (1-P.β)*|r j| ≤ 1 := by nlinarith [P.β_pos,abs_nonneg (r j)]
    exact (mul_le_mul_of_nonneg_left hp (mul_nonneg hb0 (abs_nonneg _))).trans
      (mul_le_of_le_one_left (by positivity) hb)
  have hsecond : |P.β*x i*(r j-w i j)| ≤ E*(1+K) := by
    rw [abs_mul,abs_mul,abs_of_pos P.β_pos]
    have hb : P.β*|x i| ≤ E := by nlinarith [P.β_lt_one,abs_nonneg (x i)]
    exact mul_le_mul hb hrw (abs_nonneg _) hE
  rw [reference_relation_field P D t ht,hu]
  change |P.m*((1-P.β)*r j*(0-pred)+P.β*x i*(r j-w i j))| ≤ _
  rw [abs_mul,abs_of_pos P.m_pos,zero_sub]
  have hh := mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add hfirst hsecond)) P.m_pos.le
  nlinarith

/-- Every blank interval has a gain-sized total write, independently of
its duration. The envelope uses the full coupled activity decay. -/
theorem blank_increment_bound (P : Parameters) (D : Display N)
    {a t K : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (hK : 0 ≤ K)
    (hsmall : (N + 1) * K ≤ 1) (hhalf : N * K ≤ 1 / 2)
    (hu : ∀ s ∈ Ioc a t, D.input s = 0)
    (hw : ∀ s ∈ Icc a t, ∀ i j,
      |mindRelation ((reference P D).state s) i j| ≤ K) (i j : Fin N) :
    |mindRelation ((reference P D).state t) i j-
      mindRelation ((reference P D).state a) i j| ≤ 4*P.m := by
  have ht := ha.trans hat
  let f := fun s ↦ assembledDrift (reference P D).data ((reference P D).input s)
    ((reference P D).pulse s) ((reference P D).state s) (.inl (i,j))
  have hi : IntervalIntegrable f volume a t :=
    physicalGlobal_drift_coordinate_integrable (reference P D) (.inl (i,j)) ha hat
  have heq : mindRelation ((reference P D).state t) i j-
      mindRelation ((reference P D).state a) i j=∫ s in a..t,f s := by
    have hb := reference_restart P D ha (sub_nonneg.mpr hat)
    rw [add_sub_cancel] at hb
    have hh := congrFun hb (.inl (i,j))
    simp only [Pi.add_apply] at hh
    have hif := reference_field_integrable P D ha hat
    let π : State N →L[ℝ] ℝ := ContinuousLinearMap.proj (.inl (i,j))
    have hproj := π.intervalIntegral_comp_comm hif
    change (∫ s in a..t,assembledDrift (neutralData N P) (D.input s) 0
      ((reference P D).state s) (.inl (i,j))) =
        (∫ s in a..t,assembledDrift (neutralData N P) (D.input s) 0
          ((reference P D).state s)) (.inl (i,j)) at hproj
    rw [← hproj] at hh
    have hi' : (∫ s in a..t,assembledDrift (neutralData N P) (D.input s) 0
      ((reference P D).state s) (.inl (i,j)))=∫ s in a..t,f s := by
      apply intervalIntegral.integral_congr_Ioo_of_le hat
      intro s hs
      dsimp [f]
      rw [reference_input P D (ha.trans hs.1.le),reference_pulse P D s (ha.trans hs.1.le)]
      rfl
    change mindRelation ((reference P D).state t) i j =
      mindRelation ((reference P D).state a) i j+_ at hh
    rw [hi'] at hh
    linarith
  have hpoint : ∀ s ∈ Ioo a t,|f s| ≤ 2*P.m*Real.exp (-(s-a)/2) := by
    intro s hs
    have hc := reference_blank_decay P D ha hs.1.le hK (by linarith)
      (fun u hu' ↦ hu u ⟨hu'.1,hu'.2.trans hs.2.le⟩)
      (fun u hu' ↦ hw u ⟨hu'.1.le,hu'.2.trans hs.2.le⟩)
    have hdec : ∀ l,mindActivity ((reference P D).state s) l ≤
        Real.exp (-(s-a)/2) := by
      intro l
      apply (hc l).trans
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hhalf) (sub_nonneg.mpr hs.1.le)]
    have hb := blank_field_bound P D (ha.trans hs.1.le) hK
      (Real.exp_pos _).le (hu s ⟨hs.1,hs.2.le⟩) hdec
      (hw s ⟨hs.1.le,hs.2.le⟩) i j
    dsimp only [f]
    exact hb.trans (by
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add_left hsmall 1) P.m_pos.le)
        (Real.exp_pos (-(s-a)/2)).le
      nlinarith)
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hat hi.abs
    ((by fun_prop : Continuous (fun s : ℝ ↦ 2*P.m*Real.exp (-(s-a)/2))).intervalIntegrable
      a t) hpoint
  rw [heq]
  have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := f) hat
  have hder (s : ℝ) : HasDerivAt (fun u : ℝ ↦ -4*P.m*Real.exp (-(u-a)/2))
      (2*P.m*Real.exp (-(s-a)/2)) s := by
    convert ((((hasDerivAt_id s).sub_const a).neg.div_const 2).exp).const_mul
      (-4*P.m) using 1
    · rfl
    · simp only [id_eq,Pi.neg_apply]
      ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hder s)
    ((by fun_prop : Continuous (fun s : ℝ ↦ 2*P.m*Real.exp (-(s-a)/2))).intervalIntegrable
      a t)
  rw [hint] at hmono
  have hm0 := P.m_pos
  norm_num at hmono
  apply habs.trans
  nlinarith [Real.exp_pos ((a-t)/2)]

/-- A fixed training history followed by an arbitrary finite blank has
a uniform gain-sized bank. The preliminary horizon cap is eliminated
from the resulting bound. -/
theorem trained_blank_cap (P : Parameters) (D : Display N)
    (H : ℝ≥0) {a : ℝ} (ha : 0 < a) (haH : a ≤ H)
    (hsmall : (N + 1) * (4 * P.m * H) ≤ 1) (hhalf : N * (4 * P.m * H) ≤ 1 / 2)
    (hu : ∀ s ∈ Ioc a (H : ℝ), D.input s = 0) :
    ∀ t ∈ Icc a (H : ℝ),∀ i j,
      |mindRelation ((reference P D).state t) i j| ≤ P.m*(4*a+4) := by
  have hm0 := P.m_pos
  have hH : 0 < (H : ℝ) := ha.trans_le haH
  have hcap := reference_relation_cap P D H hH hsmall
  let A : ℝ≥0 := ⟨a,ha.le⟩
  have hsa : (N+1)*(4*P.m*A) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left haH
      (by positivity : 0 ≤ (N+1)*(4*P.m))
    change (N+1)*(4*P.m*a) ≤ 1
    nlinarith
  have hca := reference_relation_cap P D A ha hsa a ⟨ha.le,le_rfl⟩
  intro t ht i j
  have hb := blank_increment_bound P D ha.le ht.1 (by positivity : 0 ≤ 4*P.m*H)
    hsmall hhalf (fun s hs ↦ hu s ⟨hs.1,hs.2.trans ht.2⟩)
    (fun s hs u v ↦ (hcap s ⟨ha.le.trans hs.1,hs.2.trans ht.2⟩ u v).le) i j
  have hh := (abs_add_le
    (mindRelation ((reference P D).state t) i j-mindRelation ((reference P D).state a) i j)
    (mindRelation ((reference P D).state a) i j)).trans (add_le_add hb (hca i j).le)
  simp only [sub_add_cancel] at hh
  change |mindRelation ((reference P D).state t) i j| ≤ 4*P.m+4*P.m*a at hh
  nlinarith

end
end MindFormal.A695LearningValue.LearningLeading
