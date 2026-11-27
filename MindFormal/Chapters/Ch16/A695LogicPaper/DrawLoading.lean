import MindFormal.Chapters.Ch16.A695LogicPaper.DrawEnvelope

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory A595Paper Logic.L82.Paper
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def inputSum (n : ℕ) : (Fin (n+4) → ℝ) →L[ℝ] ℝ :=
  ∑ i, ContinuousLinearMap.proj i

def loadingInput (n : ℕ) : (Fin (n+4) → ℝ) →L[ℝ] ℝ :=
  (sensoryGain (n+4)/(4*(n+4))) • inputSum n

def drawWeight (n : ℕ) (u : Fin (n+4) → ℝ) : ℝ :=
  max (min (loadingInput n u-5/4) 1) 0

theorem weight_lipschitz (n : ℕ) :
    LipschitzWith ‖loadingInput n‖₊ (drawWeight n) := by
  have hh : LipschitzWith ‖loadingInput n‖₊
      (fun u ↦ loadingInput n u-5/4) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    simpa only [dist_sub_right] using (loadingInput n).lipschitzWith.dist_le_mul u v
  exact (hh.min_const 1).max_const 0

theorem weight_bounds (n : ℕ) (u : Fin (n+4) → ℝ) : drawWeight n u ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩

theorem code_weight (n : ℕ) (fg : Finset (Fin (n+4))) :
    loadingInput n (sensoryCode n fg) = 1/4+(fg.card : ℝ) := by
  have hsum := bare_signal_sum fg
  have he : sensoryGain (n+4)*(∑ i, sensoryCode n fg i) =
      (n+4 : ℝ)+4*(n+4)*(fg.card : ℝ) := by
    rw [Finset.mul_sum]
    simp_rw [code_bare_signal]
    simpa only [Nat.cast_add,Nat.cast_ofNat] using hsum
  have hd : (4*(n+4) : ℝ) ≠ 0 := by positivity
  simp only [loadingInput,inputSum,smul_apply,sum_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul]
  calc
    _ = (sensoryGain (n+4)*(∑ i, sensoryCode n fg i))/(4*(n+4)) := by ring
    _ = ((n+4)+4*(n+4)*(fg.card : ℝ))/(4*(n+4)) := by rw [he]
    _ = _ := by field_simp

theorem weight_ordinary (n : ℕ) (fg : Finset (Fin (n+4))) (hfg : fg.card=1) :
    drawWeight n (sensoryCode n fg) = 0 := by
  norm_num [drawWeight,code_weight,hfg]

theorem weight_draw (n : ℕ) (fg : Finset (Fin (n+4))) (hfg : fg.card=2) :
    drawWeight n (sensoryCode n fg) = 1 := by
  norm_num [drawWeight,code_weight,hfg]

/-- The two private competing rows, with all other original scalar sources
retained. The mode depends only on the present raw sensory vector. -/
def drawScale (n : ℕ) (σ₀ σs : ℝ) (u : Fin (n+4) → ℝ)
    (c : PageFamily.Coord (n+4)) : ℝ :=
  match c with
  | .inr (.inl i) => if i=1 ∨ i=2 then σ₀+(σs-σ₀)*drawWeight n u else σ₀
  | _ => σ₀

def drawMatrix (n : ℕ) (σ₀ σs : ℝ) (u : Fin (n+4) → ℝ)
    (c j : PageFamily.Coord (n+4)) : ℝ :=
  match c with
  | .inr (.inr (.inr _)) => 0
  | _ => if j=c then drawScale n σ₀ σs u c else 0

theorem scale_bounds (n : ℕ) {σ₀ σs : ℝ} (hσ₀ : 0 < σ₀) (hs : σ₀ ≤ σs)
    (u : Fin (n+4) → ℝ) (c : PageFamily.Coord (n+4)) :
    0 < drawScale n σ₀ σs u c ∧ drawScale n σ₀ σs u c ≤ σs := by
  have hw := weight_bounds n u
  have hdiff : 0 ≤ σs-σ₀ := sub_nonneg.mpr hs
  cases c with
  | inl ij => exact ⟨hσ₀,hs⟩
  | inr c =>
    cases c with
    | inl i =>
      dsimp [drawScale]
      split_ifs
      · constructor
        · exact hσ₀.trans_le (le_add_of_nonneg_right (mul_nonneg hdiff hw.1))
        · nlinarith [mul_le_mul_of_nonneg_left hw.2 hdiff]
      · exact ⟨hσ₀,hs⟩
    | inr c => cases c <;> exact ⟨hσ₀,hs⟩

def drawMind {n : ℕ} (P : EnvelopeParameters n) (σs : ℝ) :
    EquationInstance (n+4) 2 Unit Unit (PageFamily.Coord (n+4)) :=
  {P.parameters.mind with amplitude := fun z ↦ drawMatrix n P.parameters.σ σs z.2.1}

theorem matrix_lipschitz (n : ℕ) (σ₀ σs : ℝ) :
    LipschitzWith (‖σs-σ₀‖₊*‖loadingInput n‖₊) (drawMatrix n σ₀ σs) := by
  let K := ‖σs-σ₀‖₊*‖loadingInput n‖₊
  have hw (u v : Fin (n+4) → ℝ) :
      |σ₀+(σs-σ₀)*drawWeight n u-(σ₀+(σs-σ₀)*drawWeight n v)| ≤
        (K : ℝ)*dist u v := by
    have hh := (weight_lipschitz n).dist_le_mul u v
    rw [Real.dist_eq] at hh
    rw [show σ₀+(σs-σ₀)*drawWeight n u-(σ₀+(σs-σ₀)*drawWeight n v) =
      (σs-σ₀)*(drawWeight n u-drawWeight n v) by ring, abs_mul]
    simpa only [K,NNReal.coe_mul,coe_nnnorm,Real.norm_eq_abs,mul_assoc] using
      mul_le_mul_of_nonneg_left hh (abs_nonneg (σs-σ₀))
  apply LipschitzWith.of_dist_le_mul
  intro u v
  have hnon : (0 : ℝ) ≤ (K : ℝ)*dist u v := mul_nonneg K.coe_nonneg dist_nonneg
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro c
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  change ‖drawMatrix n σ₀ σs u c j-drawMatrix n σ₀ σs v c j‖ ≤ _
  cases c with
  | inl ij => simpa only [drawMatrix,drawScale,sub_self,norm_zero] using hnon
  | inr c =>
    cases c with
    | inl i =>
      by_cases hi : i=1 ∨ i=2
      · by_cases hj : j=Sum.inr (Sum.inl i)
        · simpa [K,drawMatrix,drawScale,hi,hj,Real.norm_eq_abs] using hw u v
        · simpa only [drawMatrix,ite_eq_right hj,sub_self,norm_zero] using hnon
      · simpa only [drawMatrix,drawScale,ite_eq_right hi,sub_self,norm_zero] using hnon
    | inr c => cases c <;> simpa only [drawMatrix,drawScale,sub_self,norm_zero] using hnon

theorem mind_admitted {n : ℕ} (P : EnvelopeParameters n) {σs : ℝ}
    (hs : P.parameters.σ ≤ σs) : InstanceAdmission (drawMind P σs) := by
  have h := computational_admission P.parameters
  have hu : LipschitzWith 1 (fun z : InstanceArguments (n+4) 2 Unit Unit ↦ z.2.1) := by
    simpa only [Function.comp_def,one_mul] using
      (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd :
      LipschitzWith (1*1) (fun z : InstanceArguments (n+4) 2 Unit Unit ↦ z.2.1))
  have hl := (matrix_lipschitz n P.parameters.σ σs).comp hu
  refine {h with
    amplitude_lipschitz := lipschitzOnBalls_of_locallyLipschitz hl.locallyLipschitz _
    amplitude_growth := primitiveGrowth_of_lipschitz hl _
    activity_amplitude_bounded := ?_
    activity_noise_present := ?_
    relation_noise_present := ?_
    value_noise_present := ?_
    trace_noise_zero := fun _ _ _ _ ↦ rfl}
  · refine ⟨σs,fun z _ i ↦ (pi_norm_le_iff_of_nonneg
      (P.parameters.σ_pos.le.trans hs)).mpr fun j ↦ ?_⟩
    change ‖if j=Sum.inr (Sum.inl i) then
      drawScale n P.parameters.σ σs z.2.1 (Sum.inr (Sum.inl i)) else 0‖ ≤ σs
    split_ifs
    · rw [Real.norm_eq_abs,abs_of_pos (scale_bounds n P.parameters.σ_pos hs _ _).1]
      exact (scale_bounds n P.parameters.σ_pos hs _ _).2
    · simpa using P.parameters.σ_pos.le.trans hs
  · intro z _ i he
    have hh := congrFun he (.inr (.inl i))
    exact (scale_bounds n P.parameters.σ_pos hs _ _).1.ne'
      (by simpa [drawMind,drawMatrix] using hh)
  · intro z _ i j he
    have hh := congrFun he (.inl (i,j))
    exact P.parameters.σ_pos.ne' (by simpa [drawMind,drawMatrix,drawScale] using hh)
  · intro z _ i t he
    have hh := congrFun (congrFun he 0) (.inr (.inr (.inl (i,0,t))))
    exact P.parameters.σ_pos.ne' (by simpa [drawMind,drawMatrix,drawScale] using hh)

end
end MindFormal.A695LogicPaper.PrivatePaper
