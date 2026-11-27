import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
set_option linter.style.header false

/-! Peano's theorem on mixed partial derivatives, for a real function of two real variables.

If `f` has partial derivatives `f₁ = ∂ₓf` and `f₂ = ∂ᵧf` near `(a, b)`, and `∂ᵧf₁` exists near
`(a, b)` and is continuous at it, then `∂ₓf₂` exists at `(a, b)` and equals `∂ᵧf₁` there
(`peano_mixed`). Along a direction moving several coordinates together, a function whose
coordinate derivatives exist near a point and are continuous at it has derivative their sum
(`shared_chain`). -/

namespace MindFormal.A784CutWellPosed.Spacing
noncomputable section
open Set Filter Topology

/-- **Peano's mixed partials.** -/
theorem peano_mixed {f f₁ f₂ f₁₂ : ℝ → ℝ → ℝ} {a b δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∀ x y, |x - a| < δ → |y - b| < δ → HasDerivAt (fun x' ↦ f x' y) (f₁ x y) x)
    (h₂ : ∀ x y, |x - a| < δ → |y - b| < δ → HasDerivAt (fun y' ↦ f x y') (f₂ x y) y)
    (h₁₂ : ∀ x y, |x - a| < δ → |y - b| < δ → HasDerivAt (fun y' ↦ f₁ x y') (f₁₂ x y) y)
    (hc : ∀ ε > 0, ∃ η > 0, ∀ x y, |x - a| < η → |y - b| < η → |f₁₂ x y - f₁₂ a b| ≤ ε) :
    HasDerivAt (fun x ↦ f₂ x b) (f₁₂ a b) a := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨η, hη, hcη⟩ := hc ε hε
  have hρ : 0 < min δ η := lt_min hδ hη
  filter_upwards [Metric.ball_mem_nhds a hρ] with x hx
  have hxa : |x - a| < min δ η := by simpa [Metric.mem_ball, Real.dist_eq] using hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  set h := x - a with hh
  -- the double difference along `k`
  have hΔ : ∀ k, 0 < |k| → |k| < min δ η →
      |(f x (b + k) - f x b - (f a (b + k) - f a b)) - h * k * f₁₂ a b| ≤ ε * |h| * |k| := by
    intro k hk0 hkm
    have hkδ : |k| < δ := hkm.trans_le (min_le_left _ _)
    have hkη : |k| < η := hkm.trans_le (min_le_right _ _)
    have hxδ : |x - a| < δ := hxa.trans_le (min_le_left _ _)
    have hxη : |x - a| < η := hxa.trans_le (min_le_right _ _)
    -- the mean value theorem in `x`, between `a` and `x`
    have hseg : ∀ z ∈ uIcc a x, |z - a| < δ ∧ |z - a| < η := by
      intro z hz
      have : |z - a| ≤ |x - a| := by
        rcases le_total a x with hax | hxa'
        · rw [uIcc_of_le hax] at hz
          rw [abs_of_nonneg (by linarith [hz.1]), abs_of_nonneg (by linarith)]
          linarith [hz.2]
        · rw [uIcc_of_ge hxa'] at hz
          rw [abs_of_nonpos (by linarith [hz.2]), abs_of_nonpos (by linarith)]
          linarith [hz.1]
      exact ⟨this.trans_lt hxδ, this.trans_lt hxη⟩
    have hyb : |(b + k) - b| < δ := by simpa using hkδ
    have hb0 : |b - b| < δ := by simpa using hδ
    obtain ⟨ξ, hξ, hmv⟩ : ∃ ξ ∈ uIcc a x, (f x (b + k) - f x b) - (f a (b + k) - f a b) =
        h * (f₁ ξ (b + k) - f₁ ξ b) := by
      rcases eq_or_ne x a with hxa' | hxa'
      · refine ⟨a, left_mem_uIcc, ?_⟩
        rw [hh, hxa']
        ring
      · have hφ : ∀ z ∈ uIcc a x, HasDerivAt (fun x' ↦ f x' (b + k) - f x' b)
            (f₁ z (b + k) - f₁ z b) z := fun z hz ↦
          (h₁ z (b + k) (hseg z hz).1 hyb).sub (h₁ z b (hseg z hz).1 hb0)
        rcases lt_or_gt_of_ne hxa' with hlt | hgt
        · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope (fun x' ↦ f x' (b + k) - f x' b)
            (fun z ↦ f₁ z (b + k) - f₁ z b) hlt
            (HasDerivAt.continuousOn fun z hz ↦ hφ z (by rw [uIcc_of_ge hlt.le]; exact hz))
            (fun z hz ↦ hφ z (by rw [uIcc_of_ge hlt.le]; exact Ioo_subset_Icc_self hz))
          refine ⟨ξ, by rw [uIcc_of_ge hlt.le]; exact Ioo_subset_Icc_self hξ, ?_⟩
          rw [he, hh]
          field_simp [sub_ne_zero.mpr hlt.ne]
          ring
        · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope (fun x' ↦ f x' (b + k) - f x' b)
            (fun z ↦ f₁ z (b + k) - f₁ z b) hgt
            (HasDerivAt.continuousOn fun z hz ↦ hφ z (by rw [uIcc_of_le hgt.le]; exact hz))
            (fun z hz ↦ hφ z (by rw [uIcc_of_le hgt.le]; exact Ioo_subset_Icc_self hz))
          refine ⟨ξ, by rw [uIcc_of_le hgt.le]; exact Ioo_subset_Icc_self hξ, ?_⟩
          rw [he, hh]
          field_simp [sub_ne_zero.mpr hgt.ne']
    -- the mean value theorem in `y`, between `b` and `b + k`
    have hξδ := (hseg ξ hξ).1
    have hξη := (hseg ξ hξ).2
    have hsegy : ∀ w ∈ uIcc b (b + k), |w - b| < δ ∧ |w - b| < η := by
      intro w hw
      have : |w - b| ≤ |k| := by
        rcases le_total b (b + k) with hbk | hkb
        · rw [uIcc_of_le hbk] at hw
          rw [abs_of_nonneg (by linarith [hw.1]), abs_of_nonneg (by linarith)]
          linarith [hw.2]
        · rw [uIcc_of_ge hkb] at hw
          rw [abs_of_nonpos (by linarith [hw.2]), abs_of_nonpos (by linarith)]
          linarith [hw.1]
      exact ⟨this.trans_lt hkδ, this.trans_lt hkη⟩
    obtain ⟨θ, hθ, hmv2⟩ : ∃ θ ∈ uIcc b (b + k), f₁ ξ (b + k) - f₁ ξ b = k * f₁₂ ξ θ := by
      have hψ : ∀ w ∈ uIcc b (b + k), HasDerivAt (fun y' ↦ f₁ ξ y') (f₁₂ ξ w) w :=
        fun w hw ↦ h₁₂ ξ w hξδ (hsegy w hw).1
      have hk0' : k ≠ 0 := abs_pos.mp hk0
      rcases lt_or_gt_of_ne hk0' with hlt | hgt
      · have hlt' : b + k < b := by linarith
        obtain ⟨θ, hθ, he⟩ := exists_hasDerivAt_eq_slope (fun y' ↦ f₁ ξ y') (f₁₂ ξ) hlt'
          (HasDerivAt.continuousOn fun w hw ↦ hψ w (by rw [uIcc_of_ge hlt'.le]; exact hw))
          (fun w hw ↦ hψ w (by rw [uIcc_of_ge hlt'.le]; exact Ioo_subset_Icc_self hw))
        refine ⟨θ, by rw [uIcc_of_ge hlt'.le]; exact Ioo_subset_Icc_self hθ, ?_⟩
        rw [he, show b - (b + k) = -k by ring]
        field_simp
        ring
      · have hgt' : b < b + k := by linarith
        obtain ⟨θ, hθ, he⟩ := exists_hasDerivAt_eq_slope (fun y' ↦ f₁ ξ y') (f₁₂ ξ) hgt'
          (HasDerivAt.continuousOn fun w hw ↦ hψ w (by rw [uIcc_of_le hgt'.le]; exact hw))
          (fun w hw ↦ hψ w (by rw [uIcc_of_le hgt'.le]; exact Ioo_subset_Icc_self hw))
        refine ⟨θ, by rw [uIcc_of_le hgt'.le]; exact Ioo_subset_Icc_self hθ, ?_⟩
        rw [he, show b + k - b = k by ring]
        field_simp
    rw [hmv, hmv2]
    have hcl := hcη ξ θ hξη (hsegy θ hθ).2
    calc |h * (k * f₁₂ ξ θ) - h * k * f₁₂ a b| = |h| * |k| * |f₁₂ ξ θ - f₁₂ a b| := by
          rw [← abs_mul, ← abs_mul]; ring_nf
      _ ≤ |h| * |k| * ε := by gcongr
      _ = ε * |h| * |k| := by ring
  -- pass to the limit in `k`
  have hlim : Tendsto (fun k ↦ k⁻¹ * ((f x (b + k) - f x b) - (f a (b + k) - f a b)))
      (𝓝[≠] 0) (𝓝 (f₂ x b - f₂ a b)) := by
    have hxδ : |x - a| < δ := hxa.trans_le (min_le_left _ _)
    have e1 := (hasDerivAt_iff_tendsto_slope_zero.mp (h₂ x b hxδ (by simpa using hδ)))
    have e2 := (hasDerivAt_iff_tendsto_slope_zero.mp (h₂ a b (by simpa using hδ)
      (by simpa using hδ)))
    refine (e1.sub e2).congr fun k ↦ ?_
    simp only [smul_eq_mul]
    ring
  have hbound : ∀ᶠ k in 𝓝[≠] (0 : ℝ),
      |k⁻¹ * ((f x (b + k) - f x b) - (f a (b + k) - f a b)) - h * f₁₂ a b| ≤ ε * |h| := by
    have hm : ∀ᶠ k in 𝓝 (0 : ℝ), |k| < min δ η := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with k hk
      simpa [Metric.mem_ball, dist_zero_right] using hk
    filter_upwards [nhdsWithin_le_nhds hm, self_mem_nhdsWithin] with k hkm hk0
    have hk0' : 0 < |k| := abs_pos.mpr hk0
    have := hΔ k hk0' hkm
    have hid : k⁻¹ * ((f x (b + k) - f x b) - (f a (b + k) - f a b)) - h * f₁₂ a b =
        k⁻¹ * ((f x (b + k) - f x b - (f a (b + k) - f a b)) - h * k * f₁₂ a b) := by
      have hkne : k ≠ 0 := hk0
      field_simp
    rw [hid, abs_mul, abs_inv]
    calc |k|⁻¹ * |(f x (b + k) - f x b - (f a (b + k) - f a b)) - h * k * f₁₂ a b|
        ≤ |k|⁻¹ * (ε * |h| * |k|) := by gcongr
      _ = ε * |h| := by field_simp
  have := le_of_tendsto ((hlim.sub tendsto_const_nhds).abs) hbound
  simpa [hh] using this

/-- The coordinates of `W` set to `ℓ`, the others kept. -/
def shift (t : ℕ → ℝ) (W : Finset ℕ) (ℓ : ℝ) : ℕ → ℝ := fun j ↦ if j ∈ W then ℓ else t j

/-- A point near `shift t W ℓ₀`: the coordinates of `W` within `δ` of `ℓ₀`, the others kept. -/
def NearShift (t : ℕ → ℝ) (W : Finset ℕ) (ℓ₀ δ : ℝ) (y : ℕ → ℝ) : Prop :=
  (∀ j ∈ W, |y j - ℓ₀| < δ) ∧ ∀ j ∉ W, y j = t j

theorem NearShift.mono {t : ℕ → ℝ} {W : Finset ℕ} {ℓ₀ δ δ' : ℝ} {y : ℕ → ℝ}
    (h : NearShift t W ℓ₀ δ y) (hδ : δ ≤ δ') : NearShift t W ℓ₀ δ' y :=
  ⟨fun j hj ↦ (h.1 j hj).trans_le hδ, h.2⟩

/-- **The chain rule along a shared direction.** -/
theorem shared_chain {f : (ℕ → ℝ) → ℝ} {D : ℕ → (ℕ → ℝ) → ℝ} {t : ℕ → ℝ} {W : Finset ℕ}
    {ℓ₀ δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ i ∈ W, ∀ y, NearShift t W ℓ₀ δ y →
      HasDerivAt (fun r ↦ f (Function.update y i r)) (D i y) (y i))
    (hc : ∀ i ∈ W, ∀ ε > 0, ∃ η > 0, ∀ y, NearShift t W ℓ₀ η y →
      |D i y - D i (shift t W ℓ₀)| ≤ ε) :
    HasDerivAt (fun ℓ ↦ f (shift t W ℓ)) (∑ i ∈ W, D i (shift t W ℓ₀)) ℓ₀ := by
  classical
  -- move the coordinates of `W'` and hold the rest of `W` at `ℓ₀`
  let mix (W' : Finset ℕ) (ℓ : ℝ) : ℕ → ℝ :=
    fun j ↦ if j ∈ W' then ℓ else if j ∈ W then ℓ₀ else t j
  have hmix0 : ∀ W' ⊆ W, mix W' ℓ₀ = shift t W ℓ₀ := fun W' hW' ↦ by
    funext j; simp only [mix, shift]
    split_ifs with h1 h2 <;> first | rfl | exact absurd (hW' h1) h2
  have hnear : ∀ W' ⊆ W, ∀ ℓ η, |ℓ - ℓ₀| < η → 0 < η → NearShift t W ℓ₀ η (mix W' ℓ) := by
    intro W' hW' ℓ η hℓ hη
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · simp only [mix]; split_ifs
      · exact hℓ
      · simpa using hη
    · simp only [mix, hj, ite_false, ite_eq_right (fun h ↦ hj (hW' h))]
  have key : ∀ W' ⊆ W, HasDerivAt (fun ℓ ↦ f (mix W' ℓ)) (∑ i ∈ W', D i (shift t W ℓ₀)) ℓ₀ := by
    intro W'
    induction W' using Finset.induction_on with
    | empty =>
      intro _
      have : (fun ℓ ↦ f (mix ∅ ℓ)) = fun _ ↦ f (shift t W ℓ₀) := by
        funext ℓ; exact congrArg f (funext fun j ↦ by simp [mix, shift])
      rw [this, Finset.sum_empty]
      exact hasDerivAt_const _ _
    | insert i W' hi ih =>
      intro hW
      have hiW : i ∈ W := hW (Finset.mem_insert_self i W')
      have hW' : W' ⊆ W := fun j hj ↦ hW (Finset.mem_insert_of_mem hj)
      have hup : ∀ ℓ, mix (insert i W') ℓ = Function.update (mix W' ℓ) i ℓ := fun ℓ ↦ by
        funext j
        by_cases hji : j = i
        · subst hji; simp [mix]
        · simp only [mix, Finset.mem_insert, hji, false_or, Function.update_of_ne hji]
      rw [Finset.sum_insert hi]
      have hIH := ih hW'
      rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hIH ⊢
      intro ε hε
      obtain ⟨η, hη, hcη⟩ := hc i hiW (ε / 2) (half_pos hε)
      have hρ : 0 < min δ η := lt_min hδ hη
      filter_upwards [hIH (half_pos hε), Metric.ball_mem_nhds ℓ₀ hρ] with ℓ hℓ hball
      have hℓ' : |ℓ - ℓ₀| < min δ η := by simpa [Metric.mem_ball, Real.dist_eq] using hball
      -- the mean value theorem along coordinate `i`
      have hy := hnear W' hW' ℓ (min δ η) hℓ' hρ
      have hyi : mix W' ℓ i = ℓ₀ := by simp [mix, hi, hiW]
      have hseg : ∀ r ∈ uIcc ℓ₀ ℓ,
          NearShift t W ℓ₀ (min δ η) (Function.update (mix W' ℓ) i r) := by
        intro r hr
        have hrℓ : |r - ℓ₀| ≤ |ℓ - ℓ₀| := by
          rcases le_total ℓ₀ ℓ with h0 | h0
          · rw [uIcc_of_le h0] at hr
            rw [abs_of_nonneg (by linarith [hr.1]), abs_of_nonneg (by linarith)]; linarith [hr.2]
          · rw [uIcc_of_ge h0] at hr
            rw [abs_of_nonpos (by linarith [hr.2]), abs_of_nonpos (by linarith)]; linarith [hr.1]
        refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
        · by_cases hji : j = i
          · subst hji; rw [Function.update_self]; exact hrℓ.trans_lt hℓ'
          · rw [Function.update_of_ne hji]; exact hy.1 j hj
        · rw [Function.update_of_ne (by rintro rfl; exact hj hiW)]; exact hy.2 j hj
      have hdi : ∀ r ∈ uIcc ℓ₀ ℓ, HasDerivAt (fun r' ↦ f (Function.update (mix W' ℓ) i r'))
          (D i (Function.update (mix W' ℓ) i r)) r := by
        intro r hr
        have h := hd i hiW _ (NearShift.mono (hseg r hr) (min_le_left _ _))
        simp only [Function.update_idem, Function.update_self] at h
        exact h
      obtain ⟨ξ, hξ, hmv⟩ : ∃ ξ ∈ uIcc ℓ₀ ℓ, f (Function.update (mix W' ℓ) i ℓ) -
          f (Function.update (mix W' ℓ) i ℓ₀) =
          (ℓ - ℓ₀) * D i (Function.update (mix W' ℓ) i ξ) := by
        rcases lt_trichotomy ℓ₀ ℓ with hlt | heq | hgt
        · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope _ _ hlt
            (HasDerivAt.continuousOn fun r hr ↦ hdi r (by rw [uIcc_of_le hlt.le]; exact hr))
            (fun r hr ↦ hdi r (by rw [uIcc_of_le hlt.le]; exact Ioo_subset_Icc_self hr))
          refine ⟨ξ, by rw [uIcc_of_le hlt.le]; exact Ioo_subset_Icc_self hξ, ?_⟩
          rw [he]; field_simp [sub_ne_zero.mpr hlt.ne']
        · subst heq; exact ⟨ℓ₀, left_mem_uIcc, by simp⟩
        · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope _ _ hgt
            (HasDerivAt.continuousOn fun r hr ↦ hdi r (by rw [uIcc_of_ge hgt.le]; exact hr))
            (fun r hr ↦ hdi r (by rw [uIcc_of_ge hgt.le]; exact Ioo_subset_Icc_self hr))
          refine ⟨ξ, by rw [uIcc_of_ge hgt.le]; exact Ioo_subset_Icc_self hξ, ?_⟩
          rw [he]; field_simp [sub_ne_zero.mpr hgt.ne]; ring
      have hupd0 : Function.update (mix W' ℓ) i ℓ₀ = mix W' ℓ := by
        rw [← hyi, Function.update_eq_self]
      have hcl := hcη _ (NearShift.mono (hseg ξ hξ) (min_le_right _ _))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at hℓ ⊢
      have hp0 : mix (insert i W') ℓ₀ = shift t W ℓ₀ := hmix0 _ hW
      rw [hup ℓ, hp0]
      have hsplit : f (Function.update (mix W' ℓ) i ℓ) - f (shift t W ℓ₀) -
          (ℓ - ℓ₀) * (D i (shift t W ℓ₀) + ∑ j ∈ W', D j (shift t W ℓ₀)) =
          (ℓ - ℓ₀) * (D i (Function.update (mix W' ℓ) i ξ) - D i (shift t W ℓ₀)) +
          (f (mix W' ℓ) - f (mix W' ℓ₀) - (ℓ - ℓ₀) * ∑ j ∈ W', D j (shift t W ℓ₀)) := by
        have hmv' := hmv
        rw [hupd0] at hmv'
        rw [hmix0 W' hW']
        linear_combination hmv'
      rw [hsplit]
      calc _ ≤ |(ℓ - ℓ₀) * (D i (Function.update (mix W' ℓ) i ξ) - D i (shift t W ℓ₀))| +
            |f (mix W' ℓ) - f (mix W' ℓ₀) - (ℓ - ℓ₀) * ∑ j ∈ W', D j (shift t W ℓ₀)| :=
            abs_add_le _ _
        _ ≤ |ℓ - ℓ₀| * (ε / 2) + ε / 2 * |ℓ - ℓ₀| := by
            rw [abs_mul]; gcongr
        _ = ε * |ℓ - ℓ₀| := by ring
  have h := key W le_rfl
  have hm : (fun ℓ ↦ f (mix W ℓ)) = fun ℓ ↦ f (shift t W ℓ) := by
    funext ℓ; congr 1; funext j; simp only [mix, shift]; split_ifs <;> rfl
  rwa [hm] at h

end
end MindFormal.A784CutWellPosed.Spacing
