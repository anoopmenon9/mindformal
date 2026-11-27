import MindFormal.Example.A595Carried.OmissionAcquisition
import MindFormal.Tools.A695LearningValue.IntervalError

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried.Omission A595Carried.OmissionLeading
open scoped BigOperators NNReal

variable {N : ℕ}

def baseTarget (D : Display N) (i : Fin N) (t : ℝ) : ℝ :=
  normalizedTarget 1 0 (D.input t) i

def baseX (D : Display N) (i : Fin N) : ℝ → ℝ := expConv 1 0 (baseTarget D i)
def baseR (D : Display N) (i : Fin N) : ℝ → ℝ := expConv 1 0 (baseX D i)

theorem baseTarget_bounds (D : Display N) (i : Fin N) (t : ℝ) :
    0 ≤ baseTarget D i t ∧ baseTarget D i t ≤ 1 := by
  have hp : 1 ≤ pool 1 (D.input t) := by
    unfold pool
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ ↦ (D.bounds t j).1)]
  have hq := div_le_self (D.bounds t i).1 hp
  constructor
  · exact le_max_right _ _
  · apply max_le
    · simpa only [sub_zero] using hq.trans (D.bounds t i).2
    · norm_num

theorem baseTarget_measurable (D : Display N) (i : Fin N) :
    Measurable (baseTarget D i) := by
  unfold baseTarget normalizedTarget pool
  exact ((((measurable_pi_apply i).comp D.measurable).div
    (measurable_const.add (Finset.measurable_sum _ (fun j _ ↦
      (measurable_pi_apply j).comp D.measurable)))).sub
      measurable_const).max measurable_const

theorem baseTarget_integrable (D : Display N) (i : Fin N) (a b : ℝ) :
    IntervalIntegrable (baseTarget D i) volume a b := by
  apply intervalIntegrable_iff.mpr
  apply Measure.integrableOn_of_bounded (M := 1) (by simp)
    (baseTarget_measurable D i).aestronglyMeasurable
  exact .of_forall fun t ↦ by
    rw [Real.norm_eq_abs,abs_of_nonneg (baseTarget_bounds D i t).1]
    exact (baseTarget_bounds D i t).2

theorem baseX_continuousOn (D : Display N) (i : Fin N) {H : ℝ} (hH : 0 ≤ H) :
    ContinuousOn (baseX D i) (Icc 0 H) := by
  simpa only [baseX,uIcc_of_le hH] using
    (expConv_integral (ν := 1) (x₀ := 0) hH
      (baseTarget_integrable D i 0 H)).1.continuousOn

theorem baseX_integrable (D : Display N) (i : Fin N) {H : ℝ} (hH : 0 ≤ H) :
    IntervalIntegrable (baseX D i) volume 0 H :=
  (baseX_continuousOn D i hH).intervalIntegrable_of_Icc hH

theorem base_bounds (D : Display N) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    (0 ≤ baseX D i t ∧ baseX D i t ≤ 1) ∧
    (0 ≤ baseR D i t ∧ baseR D i t ≤ 1) := by
  have hx (s : ℝ) (hs : 0 ≤ s) : 0 ≤ baseX D i s ∧ baseX D i s ≤ 1 := by
    simpa only [baseX,max_eq_right (by norm_num : (0 : ℝ) ≤ 1)] using
      expConv_bounds (by norm_num : (0 : ℝ) < 1) hs (by norm_num : (0 : ℝ) ≤ 0)
        (baseTarget_integrable D i 0 s) (fun u _ ↦ (baseTarget_bounds D i u).1)
        (fun u _ ↦ (baseTarget_bounds D i u).2)
  exact ⟨hx t ht,by
    simpa only [baseR,max_eq_right (by norm_num : (0 : ℝ) ≤ 1)] using
      expConv_bounds (by norm_num : (0 : ℝ) < 1) ht (by norm_num : (0 : ℝ) ≤ 0)
        (baseX_integrable D i ht) (fun u hu ↦ (hx u hu.1).1)
        (fun u hu ↦ (hx u hu.1).2)⟩

theorem baseR_continuousOn (D : Display N) (i : Fin N) {H : ℝ} (hH : 0 ≤ H) :
    ContinuousOn (baseR D i) (Icc 0 H) := by
  simpa only [baseR,uIcc_of_le hH] using
    (expConv_integral (ν := 1) (x₀ := 0) hH (baseX_integrable D i hH)).1.continuousOn

/-- The first coefficient retains the correction and binding contributions
through every gap and the eventual tail. It is derived from filtered inputs. -/
def coefficient (P : Parameters) (D : Display N) (i j : Fin N) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, baseR D j u*((1-P.β)*D.input u i+P.β*baseX D i u)

theorem coefficient_integrable (P : Parameters) (D : Display N) (i j : Fin N)
    {H : ℝ} (hH : 0 ≤ H) :
    IntervalIntegrable
      (fun u ↦ baseR D j u*((1-P.β)*D.input u i+P.β*baseX D i u)) volume 0 H := by
  have hi : IntervalIntegrable (fun u ↦ D.input u i) volume 0 H := by
    apply intervalIntegrable_iff.mpr
    apply Measure.integrableOn_of_bounded (M := 1) (by simp)
      ((measurable_pi_apply i).comp D.measurable).aestronglyMeasurable
    exact .of_forall fun t ↦ by
      change ‖D.input t i‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (D.bounds t i).1]
      exact (D.bounds t i).2
  exact ((hi.const_mul (1-P.β)).add ((baseX_integrable D i hH).const_mul P.β)).continuousOn_mul
    (by simpa only [uIcc_of_le hH] using baseR_continuousOn D j hH)

theorem activity_error (P : Parameters) (D : Display N) {K t : ℝ}
    (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hw : ∀ s ∈ Icc 0 t, ∀ i j,
      |mindRelation ((reference P D).state s) i j| ≤ K) (i : Fin N) :
    |mindActivity ((reference P D).state t) i-baseX D i t| ≤ N^2*K+P.m^2 := by
  rw [reference_activity_conv P D ht]
  simpa only [baseX,zero_add] using
    conv_uniform_error (d := 0) (e := N^2*K+P.m^2) ht (by positivity)
    ((reference P D).target_integrable i ht)
    (baseTarget_integrable D i 0 t) (by norm_num : |(0 : ℝ)-0| ≤ 0)
    (fun s hs ↦ reference_target_perturb P D hs.1 hK (hw s hs) i)

theorem trace_error (P : Parameters) (D : Display N) {K t : ℝ}
    (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hw : ∀ s ∈ Icc 0 t, ∀ i j,
      |mindRelation ((reference P D).state s) i j| ≤ K) (i : Fin N) :
    |mindTrace ((reference P D).state t) i ()-baseR D i t| ≤ N^2*K+P.m^2 := by
  rw [reference_trace_conv P D ht]
  have hx : Continuous (fun s ↦ mindActivity ((reference P D).state s) i) := by
    exact (continuous_apply _).comp (reference P D).state.continuous
  simpa only [baseR,zero_add] using conv_uniform_error (d := 0) (e := N^2*K+P.m^2)
    ht (by positivity) (hx.intervalIntegrable 0 t)
    (baseX_integrable D i ht) (by norm_num : |(0 : ℝ)-0| ≤ 0)
    (fun s hs ↦ activity_error P D hs.1 hK
      (fun u hu ↦ hw u ⟨hu.1,hu.2.trans hs.2⟩) i)

/-- A uniform finite-horizon first-order expansion of the native relation.
No activity or trace is clamped; both complete loss terms remain in the bill. -/
theorem relation_error (P : Parameters) (D : Display N) {K t : ℝ}
    (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hw : ∀ s ∈ Icc 0 t, ∀ i j,
      |mindRelation ((reference P D).state s) i j| ≤ K) (i j : Fin N) :
    |mindRelation ((reference P D).state t) i j-P.m*coefficient P D i j t| ≤
      P.m*((N+1)*K+2*(N^2*K+P.m^2))*t := by
  let E := (N : ℝ)^2*K+P.m^2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hd := dose_integrable P D i j le_rfl ht
  have hc := (coefficient_integrable P D i j ht).const_mul P.m
  have hdiff : ∀ s ∈ Icc 0 t,
      |dose P D i j s-P.m*(baseR D j s*((1-P.β)*D.input s i+P.β*baseX D i s))| ≤
        P.m*(2*E) := by
    intro s hs
    let x := mindActivity ((reference P D).state s) i
    let r := mindTrace ((reference P D).state s) j ()
    let xb := baseX D i s
    let rb := baseR D j s
    let u := D.input s i
    have hr := trace_error P D hs.1 hK (fun v hv ↦ hw v ⟨hv.1,hv.2.trans hs.2⟩) j
    have hx := activity_error P D hs.1 hK (fun v hv ↦ hw v ⟨hv.1,hv.2.trans hs.2⟩) i
    have hcaps := reference_caps P D s hs.1
    have hcoef : |(1-P.β)*u+P.β*x| ≤ 1 := by
      rw [abs_of_nonneg (by
        dsimp [u,x]
        exact add_nonneg (mul_nonneg (by linarith [P.β_lt_one]) (D.bounds s i).1)
          (mul_nonneg P.β_pos.le (hcaps.1 i).1))]
      dsimp [u,x]
      nlinarith [P.β_pos,P.β_lt_one,(D.bounds s i).2,(hcaps.1 i).2,sq_nonneg P.m]
    have h1 : |(r-rb)*((1-P.β)*u+P.β*x)| ≤ E := by
      rw [abs_mul]
      exact (mul_le_mul hr hcoef (abs_nonneg _) hE).trans (by simp only [mul_one]; rfl)
    have h2 : |rb*P.β*(x-xb)| ≤ E := by
      have hbr := (base_bounds D j hs.1).2
      have hb : |rb*P.β| ≤ 1 := by
        rw [abs_mul,abs_of_nonneg hbr.1,abs_of_pos P.β_pos]
        nlinarith [hbr.2,P.β_lt_one]
      rw [abs_mul]
      exact (mul_le_mul hb hx (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).trans
        (by simp only [one_mul]; rfl)
    have he : r*((1-P.β)*u+P.β*x)-rb*((1-P.β)*u+P.β*xb) =
        (r-rb)*((1-P.β)*u+P.β*x)+rb*P.β*(x-xb) := by ring
    have hsum := (abs_add_le ((r-rb)*((1-P.β)*u+P.β*x)) (rb*P.β*(x-xb))).trans
      (add_le_add h1 h2)
    change |P.m*r*((1-P.β)*u+P.β*x)-P.m*(rb*((1-P.β)*u+P.β*xb))| ≤ _
    rw [show P.m*r*((1-P.β)*u+P.β*x)-P.m*(rb*((1-P.β)*u+P.β*xb)) =
      P.m*(r*((1-P.β)*u+P.β*x)-rb*((1-P.β)*u+P.β*xb)) by ring,
      abs_mul,abs_of_pos P.m_pos,he]
    exact mul_le_mul_of_nonneg_left (hsum.trans (by linarith)) P.m_pos.le
  have herr := constant_integral_error_Ioo ht (hd.sub hc) (c := 0) (E := P.m*(2*E))
    (fun s hs ↦ by simpa only [sub_zero] using hdiff s ⟨hs.1.le,hs.2.le⟩)
  rw [intervalIntegral.integral_sub hd hc,intervalIntegral.integral_const_mul] at herr
  simp only [sub_zero,mul_zero] at herr
  have hh := (abs_sub_le (mindRelation ((reference P D).state t) i j)
    (∫ s in (0 : ℝ)..t,dose P D i j s) (P.m*coefficient P D i j t)).trans
      (add_le_add (dose_error P D ht hK hw i j) herr)
  dsimp [E] at hh
  nlinarith

/-- The cap used here is proved for the original zero-start reference. On
each fixed horizon the full relation remainder is quadratic in the gain. -/
theorem fixed_horizon_error (P : Parameters) (D : Display N)
    (H : ℝ≥0) (hH : 0 < (H : ℝ))
    (hsmall : ((N : ℝ) + 1) * (4 * P.m * H) ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) (i j : Fin N) :
    |mindRelation ((reference P D).state t) i j-P.m*coefficient P D i j t| ≤
      P.m^2*(4*((N+1)+2*N^2)*(H : ℝ)^2+2*H) := by
  have hm0 := P.m_pos.le
  have hcap := reference_relation_cap P D H hH hsmall
  have he := relation_error P D ht.1 (by positivity : 0 ≤ 4*P.m*H)
    (fun s hs a b ↦ (hcap s ⟨hs.1,hs.2.trans ht.2⟩ a b).le) i j
  have hct : P.m*((N+1)*(4*P.m*H)+2*(N^2*(4*P.m*H)+P.m^2))*t ≤
      P.m*((N+1)*(4*P.m*H)+2*(N^2*(4*P.m*H)+P.m^2))*H :=
    mul_le_mul_of_nonneg_left ht.2 (by positivity)
  have hm : P.m^2 ≤ P.m := by nlinarith [P.m_pos,P.m_lt_one]
  have hrem := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*P.m*(H : ℝ))
  exact he.trans (hct.trans (by nlinarith))

end
end MindFormal.A695LearningValue.LearningLeading
