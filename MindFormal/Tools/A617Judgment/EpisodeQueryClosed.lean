import MindFormal.Tools.A617Judgment.EpisodeQueryKernels
set_option linter.style.header false

/-! N4's scalar rational share, its clipping time and its logarithmic
primitive. B may have either sign; only the actual denominator is restricted. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Set MeasureTheory

def queryShare (ν P0 B C t : ℝ) : ℝ :=
  C*(Real.exp (ν*t)-1)/((P0 + B)*Real.exp (ν*t)-B)

def queryCutTime (ν g P0 B C : ℝ) : ℝ :=
  Real.log ((C - g * B)/(C - g * (P0 + B)))/ν

def queryPrimitive (ν g P0 B C t : ℝ) : ℝ :=
  (C / (P0 + B)-g)*Real.exp (ν*t)-C*P0/(P0 + B)^2*
    Real.log ((P0 + B)*Real.exp (ν*t)-B)

def closedQuery (ν g P0 B C H : ℝ) : ℝ :=
  if C / (P0 + B) ≤ g then 0 else
  if H ≤ queryCutTime ν g P0 B C then 0 else
  Real.exp (-ν*H)*((C / (P0 + B)-g)*
    (Real.exp (ν*H)-Real.exp (ν*queryCutTime ν g P0 B C))-
    C*P0/(P0 + B)^2*Real.log
      (((P0 + B)*Real.exp (ν*H)-B)/
        ((P0 + B)*Real.exp (ν*queryCutTime ν g P0 B C)-B)))

theorem queryShare_filter_form (ν P0 B C t : ℝ) :
    queryShare ν P0 B C t = C*firstTail ν t/(P0+B*firstTail ν t) := by
  have he : Real.exp (ν*t)*Real.exp (-ν*t) = 1 := by
    rw [← Real.exp_add, show ν*t + -ν*t = 0 by ring, Real.exp_zero]
  have hn : C*(Real.exp (ν*t)-1) = Real.exp (ν*t)*(C*(1-Real.exp (-ν*t))) := by
    linear_combination C*he
  have hd : (P0+B)*Real.exp (ν*t)-B =
      Real.exp (ν*t)*(P0+B*(1-Real.exp (-ν*t))) := by
    linear_combination B*he
  unfold queryShare firstTail
  rw [hn,hd,mul_div_mul_left _ _ (Real.exp_ne_zero _)]

theorem query_den_pos {ν P0 B t : ℝ} (hν : 0 ≤ ν) (hP : 0 < P0)
    (hD : 0 < P0 + B) (ht : 0 ≤ t) : 0 < (P0 + B)*Real.exp (ν*t)-B := by
  have he : 1 ≤ Real.exp (ν*t) := Real.one_le_exp_iff.mpr (mul_nonneg hν ht)
  have hh := mul_le_mul_of_nonneg_left he hD.le
  nlinarith

theorem queryShare_continuousOn {ν P0 B C : ℝ} (hν : 0 ≤ ν) (hP : 0 < P0)
    (hD : 0 < P0 + B) : ContinuousOn (queryShare ν P0 B C) (Ici 0) := by
  unfold queryShare
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  exact fun t ht ↦ (query_den_pos hν hP hD ht).ne'

theorem queryShare_le_limit {ν P0 B C t : ℝ} (hν : 0 ≤ ν) (hP : 0 < P0)
    (hD : 0 < P0 + B) (hC : 0 ≤ C) (ht : 0 ≤ t) :
    queryShare ν P0 B C t ≤ C / (P0 + B) := by
  unfold queryShare
  rw [div_le_div_iff₀ (query_den_pos hν hP hD ht) hD]
  nlinarith [mul_nonneg hC hP.le]

theorem queryShare_sub {ν g P0 B C t : ℝ} (hν : 0 ≤ ν) (hP : 0 < P0)
    (hD : 0 < P0 + B) (ht : 0 ≤ t) :
    queryShare ν P0 B C t-g =
      ((C - g * (P0 + B))*Real.exp (ν*t)-(C - g * B))/((P0 + B)*Real.exp (ν*t)-B) := by
  unfold queryShare
  apply (eq_div_iff (query_den_pos hν hP hD ht).ne').mpr
  rw [sub_mul,div_mul_cancel₀ _ (query_den_pos hν hP hD ht).ne']
  ring

theorem queryCutTime_properties {ν g P0 B C : ℝ} (hν : 0 < ν) (hg : 0 < g)
    (hP : 0 < P0) (hD : 0 < P0 + B) (hactive : g < C / (P0 + B)) :
    0 < queryCutTime ν g P0 B C ∧
      Real.exp (ν*queryCutTime ν g P0 B C) = (C - g * B)/(C - g * (P0 + B)) := by
  have hδ : 0 < C - g * (P0 + B) := sub_pos.mpr ((lt_div_iff₀ hD).mp hactive)
  have hb : 0 < C - g * B := by nlinarith [mul_pos hg hP]
  have hr : 1 < (C - g * B)/(C - g * (P0 + B)) := by
    rw [lt_div_iff₀ hδ]
    nlinarith [mul_pos hg hP]
  refine ⟨div_pos (Real.log_pos hr) hν,?_⟩
  unfold queryCutTime
  rw [mul_div_cancel₀ _ hν.ne',Real.exp_log (div_pos hb hδ)]

theorem queryShare_clipping {ν g P0 B C : ℝ} (hν : 0 < ν) (hg : 0 < g)
    (hP : 0 < P0) (hD : 0 < P0 + B) (hactive : g < C / (P0 + B))
    {t : ℝ} (ht : 0 ≤ t) :
    (t ≤ queryCutTime ν g P0 B C → queryShare ν P0 B C t-g ≤ 0) ∧
      (queryCutTime ν g P0 B C ≤ t → 0 ≤ queryShare ν P0 B C t-g) := by
  have hδ : 0 < C - g * (P0 + B) := sub_pos.mpr ((lt_div_iff₀ hD).mp hactive)
  have he := (queryCutTime_properties hν hg hP hD hactive).2
  rw [queryShare_sub hν.le hP hD ht]
  constructor
  · intro htc
    apply div_nonpos_of_nonpos_of_nonneg _ (query_den_pos hν.le hP hD ht).le
    have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htc hν.le)
    rw [he] at hh
    have hh' := (le_div_iff₀ hδ).mp hh
    nlinarith
  · intro htc
    apply div_nonneg _ (query_den_pos hν.le hP hD ht).le
    have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htc hν.le)
    rw [he] at hh
    have hh' := (div_le_iff₀ hδ).mp hh
    nlinarith

theorem queryPrimitive_deriv {ν g P0 B C t : ℝ} (hν : 0 ≤ ν) (hP : 0 < P0)
    (hD : 0 < P0 + B) (ht : 0 ≤ t) :
    HasDerivAt (queryPrimitive ν g P0 B C)
      (ν*Real.exp (ν*t)*(queryShare ν P0 B C t-g)) t := by
  have he := ((hasDerivAt_id t).const_mul ν).exp
  have hd := (he.const_mul (C / (P0 + B)-g)).sub
    ((((he.const_mul (P0 + B)).sub_const B).log (query_den_pos hν hP hD ht).ne').const_mul
      (C*P0/(P0 + B)^2))
  apply hd.congr_deriv
  unfold queryShare
  simp only [id_eq,mul_one]
  field_simp [hD.ne',(query_den_pos hν hP hD ht).ne']
  ring

end
end MindFormal.A617Judgment.Episodes
