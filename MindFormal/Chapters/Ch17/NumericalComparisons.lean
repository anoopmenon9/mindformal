import MindFormal.Chapters.Ch17.NumericalTiming
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.NumericalCode
noncomputable section
open Set MeasureTheory

/-- G6 includes the integrated profile, complete intercept, shift and exact
nearest-coordinate criterion. Only this explicitly named comparison is held. -/
theorem quadratic_comparison {ν H a₀ b₀ old goal χ common : ℝ}
    (hν : 0 < ν) (hH : 0 ≤ H) (h₀ : 0 < b₀) (hχ : 0 < χ)
    (a b : ℝ → ℝ) (ha : IntervalIntegrable a volume 0 H)
    (hb : IntervalIntegrable b volume 0 H) (positive : ∀ t ∈ Icc 0 H, 0 ≤ b t) :
    let q₀ := Real.exp (-ν*H)*b₀
    let q₁ := ν*∫ t in (0 : ℝ)..H, Real.exp (-ν*(H-t))*b t
    let c := center q₀ q₁ old goal
    let intercept := χ*(expConv ν a₀ a H-q₀*q₁/(q₀+q₁)*(old-goal)^2)+common
    0 ≤ weight q₀ q₁ ∧ weight q₀ q₁ < 1 ∧ c-old = weight q₀ q₁*(goal-old) ∧
    |c-old| ≤ |goal-old| ∧ 0 < χ*(q₀+q₁) ∧
    (∀ z, χ*expConv ν (a₀-b₀*(z-old)^2) (fun t ↦ a t-b t*(z-goal)^2) H+common =
      intercept-χ*(q₀+q₁)*(z-c)^2) ∧
    ∀ z w, (intercept-χ*(q₀+q₁)*(z-c)^2 ≤ intercept-χ*(q₀+q₁)*(w-c)^2) ↔
      (w-c)^2 ≤ (z-c)^2 := by
  dsimp only
  let q₀ := Real.exp (-ν*H)*b₀
  let q₁ := ν*∫ t in (0 : ℝ)..H, Real.exp (-ν*(H-t))*b t
  have hq₀ : 0 < q₀ := mul_pos (Real.exp_pos _) h₀
  have hq₁ : 0 ≤ q₁ := mul_nonneg hν.le
    (intervalIntegral.integral_nonneg hH (fun t ht ↦ mul_nonneg (Real.exp_pos _).le (positive t ht)))
  have hq := add_pos_of_pos_of_nonneg hq₀ hq₁
  have hs := weighted_shift hq₀ hq₁ old goal
  refine ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2,mul_pos hχ hq,?_,?_⟩
  · intro z
    rw [integrated_quadratic ν H a₀ b₀ old goal z a b ha hb]
    have he := complete_square hq.ne' old goal z
    change q₀*(z-old)^2+q₁*(z-goal)^2 = _ at he
    change χ*(expConv ν a₀ a H-(q₀*(z-old)^2+q₁*(z-goal)^2))+common = _
    rw [he]
    ring
  · intro z w
    have hp := mul_pos hχ hq
    constructor <;> intro h <;> nlinarith

/-- G8 includes the rectangular integral, both derivatives, the finite later
weight comparison and the disjoint-band test for actual selected coordinates. -/
theorem timing_comparison {ν H h cue q₀ d old goal : ℝ}
    (hν : 0 < ν) (hh : 0 < h) (hc : 0 < cue) (h₀ : 0 < q₀)
    (hd : 0 ≤ d) (hwindow : d+h ≤ H) (b : ℝ → ℝ)
    (display : ∀ t ∈ Ioc 0 H, b t = (Ioc d (d+h)).indicator (fun _ ↦ cue) t) :
    (ν*(∫ t in (0 : ℝ)..H, Real.exp (-ν*(H-t))*b t) = delayedCurvature ν H h cue d) ∧
    (let γ := weight q₀ (delayedCurvature ν H h cue d);
      HasDerivAt (fun d ↦ weight q₀ (delayedCurvature ν H h cue d)) (ν*γ*(1-γ)) d ∧
      0 < ν*γ*(1-γ) ∧ HasDerivAt (fun d ↦ center q₀ (delayedCurvature ν H h cue d) old goal)
        (ν*γ*(1-γ)*(goal-old)) d) ∧
    (∀ d₀ d₁, d₀ < d₁ →
      delayedCurvature ν H h cue d₀ < delayedCurvature ν H h cue d₁ ∧
      weight q₀ (delayedCurvature ν H h cue d₀) < weight q₀ (delayedCurvature ν H h cue d₁)) ∧
    ∀ (early late c₀ c₁ r₀ r₁ : ℝ), |early-c₀| ≤ r₀ → |late-c₁| ≤ r₁ →
      c₀+r₀ < c₁-r₁ → early < late := by
  exact ⟨display_integral hν hh hd hwindow b display,
    delayed_derivative hν hh hc h₀,fun _ _ h ↦ later_weight hν hh hc h₀ h,
    fun _ _ _ _ _ _ h₀ h₁ h ↦ separated_responses h₀ h₁ h⟩

end
end MindFormal.NumericalCode
