import MindFormal.Tools.A617Judgment.EpisodeQueryClosed
set_option linter.style.header false

/-! Exact integration of N4's clipped scalar share, including inactive
and pre-crossing branches and either sign of the recurrent pool coefficient. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Set MeasureTheory

theorem queryPrimitive_integral {ν g P0 B C a H : ℝ} (hν : 0 ≤ ν)
    (hP : 0 < P0) (hD : 0 < P0 + B) (ha : 0 ≤ a) (haH : a ≤ H) :
    (∫ s in a..H, ν*Real.exp (ν*s)*(queryShare ν P0 B C s-g)) =
      queryPrimitive ν g P0 B C H-queryPrimitive ν g P0 B C a := by
  have hs : uIcc a H ⊆ Ici 0 := by
    rw [uIcc_of_le haH]
    exact fun t ht ↦ ha.trans ht.1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ queryPrimitive_deriv hν hP hD (hs ht))
  exact ((by fun_prop : ContinuousOn (fun s ↦ ν*Real.exp (ν*s)) (uIcc a H)).mul
    (((queryShare_continuousOn hν hP hD).mono hs).sub continuousOn_const)).intervalIntegrable

theorem clipped_query_integral {ν g P0 B C H : ℝ} (hν : 0 < ν) (hg : 0 < g)
    (hP : 0 < P0) (hD : 0 < P0 + B) (hC : 0 ≤ C) (hH : 0 ≤ H) :
    expConv ν 0 (fun s ↦ max (queryShare ν P0 B C s-g) 0) H =
      closedQuery ν g P0 B C H := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (ν*s)*max (queryShare ν P0 B C s-g) 0
  have hf : ContinuousOn f (Ici 0) :=
    (by fun_prop : ContinuousOn (fun s ↦ Real.exp (ν*s)) (Ici 0)).mul
      (((queryShare_continuousOn hν.le hP hD).sub continuousOn_const).sup continuousOn_const)
  have hi {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b := by
    apply ContinuousOn.intervalIntegrable (hf.mono _)
    rw [uIcc_of_le hab]
    exact fun s hs ↦ ha.trans hs.1
  by_cases hno : C / (P0 + B) ≤ g
  · have hz : (∫ s in 0..H, f s) = 0 := by
      calc
        _ = ∫ _s in 0..H, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le hH] at hs
          dsimp only [f]
          rw [max_eq_right (sub_nonpos.mpr ((queryShare_le_limit hν.le hP hD hC hs.1).trans
            hno)),mul_zero]
        _ = 0 := by simp
    simp only [closedQuery,ite_eq_left hno]
    change Real.exp (-ν*H)*(0+ν*(∫ s in 0..H, f s)) = 0
    rw [hz]
    ring
  · have hactive : g < C / (P0 + B) := lt_of_not_ge hno
    let τ := queryCutTime ν g P0 B C
    have hτ : 0 < τ := (queryCutTime_properties hν hg hP hD hactive).1
    have hclip (s : ℝ) (hs : 0 ≤ s) := queryShare_clipping hν hg hP hD hactive hs
    have hz {b : ℝ} (hb : 0 ≤ b) (hbτ : b ≤ τ) : (∫ s in 0..b, f s) = 0 := by
      calc
        _ = ∫ _s in 0..b, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le hb] at hs
          dsimp only [f]
          rw [max_eq_right ((hclip s hs.1).1 (hs.2.trans hbτ)),mul_zero]
        _ = 0 := by simp
    by_cases hHτ : H ≤ queryCutTime ν g P0 B C
    · simp only [closedQuery,ite_eq_right hno,ite_eq_left hHτ]
      change Real.exp (-ν*H)*(0+ν*(∫ s in 0..H, f s)) = 0
      rw [hz hH hHτ]
      ring
    · have hτH : τ ≤ H := (lt_of_not_ge hHτ).le
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hi le_rfl hτ.le) (hi hτ.le hτH)
      rw [hz hτ.le le_rfl,zero_add] at hsplit
      have hraw : ν*(∫ s in τ..H, f s) =
          queryPrimitive ν g P0 B C H-queryPrimitive ν g P0 B C τ := by
        rw [← intervalIntegral.integral_const_mul]
        calc
          _ = ∫ s in τ..H, ν*Real.exp (ν*s)*(queryShare ν P0 B C s-g) := by
            apply intervalIntegral.integral_congr
            intro s hs
            rw [uIcc_of_le hτH] at hs
            dsimp only [f]
            rw [max_eq_left ((hclip s (hτ.le.trans hs.1)).2 hs.1)]
            ring
          _ = _ := queryPrimitive_integral hν.le hP hD hτ.le hτH
      simp only [closedQuery,ite_eq_right hno,ite_eq_right hHτ]
      change Real.exp (-ν*H)*(0+ν*(∫ s in 0..H, f s)) = _
      rw [zero_add,← hsplit,hraw]
      rw [Real.log_div (query_den_pos hν.le hP hD hH).ne'
        (query_den_pos hν.le hP hD hτ.le).ne']
      unfold queryPrimitive
      dsimp only [τ]
      ring

end
end MindFormal.A617Judgment.Episodes
