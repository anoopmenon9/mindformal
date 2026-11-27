import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.RowBounds
import MindFormal.Run.RetellingSeparation.AbsentProjection
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem initialRelation_nonnegative (i j : Contents) : 0 ≤ initialRelation i j := by
  unfold initialRelation
  split_ifs <;> norm_num

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

def receiverClock (i : Contents) (t : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..t, ProjectedHistory.loss (ℛ) i u

theorem receiver_loss (i : Contents) (t : ℝ) :
    ProjectedHistory.loss (ℛ) i t = (1/2)*actualGain (ℛ) t*(ℛ).x t i := by
  have hβ : (ℛ).data.β=(1/2:ℝ) := by
    change ((1/2:ℚ):ℝ)=(1/2:ℝ)
    norm_num
  unfold ProjectedHistory.loss PhysicalGlobalData.gain
  rw [hβ]
  unfold actualGain
  ring

theorem receiverClock_nonnegative (i : Contents) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ receiverClock s hs G hG use sourceQuery high ω i t :=
  intervalIntegral.integral_nonneg ht (fun u _ ↦ ProjectedHistory.own_loss_nonneg (ℰ) ω i u)

theorem inactive_retention
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i k : Contents) (hk : preparedPresence k = 0) :
    |(ℛ).W t i k-Real.exp (-receiverClock s hs G hG use sourceQuery high ω i t)*
      initialRelation i k| ≤ 2*innovationAllowance := by
  let b : Contents → ℝ := fun j ↦ if j=k then 1 else 0
  have hr (u : ℝ) : ProjectedHistory.row (ℛ) i b u=(ℛ).W u i k := by
    simp [ProjectedHistory.row,b]
  have hn (u : ℝ) : ProjectedHistory.noise (ℛ) i b u=(ℛ).driver u.toNNReal (.inl (i,k)) := by
    simp [ProjectedHistory.noise,b]
  have hp : ∀ u ∈ Icc (0:ℝ) t, ∑ j, b j*(ℛ).p u j=0 := by
    intro u hu
    simp only [b,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [trace_plateaus s hs G hG use sourceQuery high ω hb u ⟨hu.1,hu.2.trans ht.2⟩ k,hk]
  have hnoise : ∀ u ∈ Icc (0:ℝ) t,
      |ProjectedHistory.noise (ℛ) i b u| ≤ innovationAllowance := by
    intro u hu
    rw [hn]
    exact hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans ht.2)) _
  have he := absent_projection_retention (ℛ) i b (B:=innovationAllowance) ht.1
    (fun u _ ↦ ProjectedHistory.own_loss_nonneg (ℰ) ω i u) hp hnoise
  rw [hr,hr,relation_initial] at he
  exact he

theorem inactive_lower
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i k : Contents) (hk : preparedPresence k = 0) :
    -2*innovationAllowance ≤ (ℛ).W t i k := by
  have he := abs_le.mp (inactive_retention s hs G hG use sourceQuery high ω hb t ht i k hk)
  have hn := mul_nonneg (Real.exp_pos
    (-receiverClock s hs G hG use sourceQuery high ω i t)).le (initialRelation_nonnegative i k)
  linarith [he.1]

theorem source_contrast_retention
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) :
    |((ℛ).W t original source-(ℛ).W t original otherSource)-
      7*Real.exp (-receiverClock s hs G hG use sourceQuery high ω original t)| ≤
      4*innovationAllowance := by
  have hj := inactive_retention s hs G hG use sourceQuery high ω hb t ht original source
    (by norm_num [preparedPresence,source,cue,original,replacement])
  have hl := inactive_retention s hs G hG use sourceQuery high ω hb t ht original otherSource
    (by norm_num [preparedPresence,otherSource,cue,original,replacement])
  have hj0 : initialRelation original source=7 := by norm_num [initialRelation,original,source,cue]
  have hl0 : initialRelation original otherSource=0 := by
    norm_num [initialRelation,original,otherSource,source,cue,replacement,highOne,highTwo,
      lowOne,lowTwo,promptOne,promptTwo,event,rival]
  rw [hj0] at hj
  rw [hl0,mul_zero,sub_zero] at hl
  calc
    _ = |((ℛ).W t original source-Real.exp
        (-receiverClock s hs G hG use sourceQuery high ω original t)*7)-
        (ℛ).W t original otherSource| := by congr 1; ring
    _ ≤ |(ℛ).W t original source-Real.exp
        (-receiverClock s hs G hG use sourceQuery high ω original t)*7|+
        |(ℛ).W t original otherSource| := abs_sub _ _
    _ ≤ _ := by linarith

end
end MindFormal.RetellingSeparation.Symmetric
