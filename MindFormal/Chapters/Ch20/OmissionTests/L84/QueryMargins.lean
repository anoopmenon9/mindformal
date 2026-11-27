import MindFormal.Chapters.Ch20.OmissionTests.L84.QueryLoads

set_option linter.style.header false

/-! Quantitative full - pool margins for the particular common query.
Every field of the algebraic enclosure is derived from the actual carried
bank; none asserts an action or a desired activity band. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

structure QueryLoadBounds (J : Fin 6 → ℝ) (D a d : ℝ) : Prop where
  a_nonneg : 0 ≤ a
  d_nonneg : 0 ≤ d
  a_le_two : a ≤ 2
  D_nonneg : 0 ≤ D
  pool_lower : 1590 + D * a + 4000 * d ≤ pool 100 J
  pool_upper : pool 100 J ≤ 1614 + (D + 4) * a + 4000 * d
  correct_lower : D * a - 1 ≤ J 0
  correct_upper : J 0 ≤ D * a + 2
  wrong_lower : 4000 * d - 1 ≤ J 1
  wrong_upper : J 1 ≤ 4000 * d + 2
  cue_lower : 499 ≤ J 2
  cue_upper : J 2 ≤ 502 + 4 * a
  alternative_lower : 499 ≤ J 3
  alternative_upper : J 3 ≤ 502

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (noise : ℝ)

theorem actual_query_load_bounds (s : MindState (Fin 6) 1 Unit Unit) (b : Bool)
    (hW : ∀ i j, |mindRelation s i j - pairedBank b i j| ≤ 3 / 100)
    (hx : ∀ i, 0 ≤ mindActivity s i ∧ mindActivity s i ≤ 2)
    (hr : ∀ i, 0 ≤ mindTrace s i () ∧ mindTrace s i () ≤ 2)
    (q : Fin 6 → ℝ) (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) :
    QueryLoadBounds (assembledInputs (exposureInstance hν hlam noise).drift omissionQuery q s)
      (queryRoute b) (mindActivity s 2) (mindActivity s 3) := by
  have hp := query_pool_enclosure hν hlam noise s b hW hx hr q hq
  have he := query_load_enclosure hν hlam noise s b hW hx hr q hq
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  have h3 := he 3
  norm_num [queryIdeal] at h0 h1 h2 h3
  have hd := query_coefficients b
  have hs := mul_nonneg hd.2.2.1 (hx 2).1
  have hs' := mul_le_mul_of_nonneg_right hd.2.2.2.1 (hx 2).1
  exact ⟨(hx 2).1,(hx 3).1,(hx 2).2,hd.1.le,hp.1,hp.2,
    by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,h3.1,h3.2⟩

theorem query_pool_floor {J : Fin 6 → ℝ} {D a d : ℝ} (h : QueryLoadBounds J D a d) :
    1590 ≤ pool 100 J := by
  have hd := mul_nonneg h.D_nonneg h.a_nonneg
  linarith [h.pool_lower,h.d_nonneg]

theorem query_share_cap {J P c : ℝ} (hP : 0 < P) (hc : 0 ≤ c)
    (hJ : J ≤ (1 / 10 + c) * P) : max (J / P - 1 / 10) 0 ≤ c := by
  have hh := (div_le_iff₀ hP).mpr hJ
  exact max_le (by linarith) hc

theorem query_share_floor {J P c : ℝ} (hP : 0 < P)
    (hJ : (1 / 10 + c) * P ≤ J) : c ≤ max (J / P - 1 / 10) 0 := by
  have hh := (le_div_iff₀ hP).mpr hJ
  exact (by linarith : c ≤ J / P - 1 / 10).trans (le_max_left _ _)

theorem query_target_cue_gap {J : Fin 6 → ℝ} {D a d : ℝ}
    (h : QueryLoadBounds J D a d) :
    |normalizedTarget 100 (1 / 10) J 2 - normalizedTarget 100 (1 / 10) J 3| ≤ 1 / 125 := by
  have hP := query_pool_floor h
  have hp : 0 < pool 100 J := by linarith
  have hgap : |J 2 - J 3| ≤ 12 := abs_le.mpr ⟨by
    linarith [h.cue_lower,h.alternative_upper],by
    linarith [h.cue_upper,h.alternative_lower,h.a_le_two]⟩
  have bound (r s : ℝ) (hh : r - s ≤ 12) :
      max (r / pool 100 J - 1 / 10) 0 - max (s / pool 100 J - 1 / 10) 0 ≤ 1 / 125 := by
    have hd : (r - s) / pool 100 J ≤ 1 / 125 := (div_le_iff₀ hp).mpr (by linarith)
    rw [sub_div] at hd
    have hm := le_max_left (s / pool 100 J - 1 / 10) 0
    have hz := le_max_right (s / pool 100 J - 1 / 10) 0
    have hc : max (r / pool 100 J - 1 / 10) 0 ≤ max (s / pool 100 J - 1 / 10) 0 + 1 / 125 :=
      max_le (by linarith) (by linarith)
    linarith
  exact abs_le.mpr ⟨by
    have hb := bound (J 3) (J 2) (by linarith [(abs_le.mp hgap).1])
    simpa only [normalizedTarget] using (by linarith :
      -(1 / 125 : ℝ) ≤ max (J 2 / pool 100 J - 1 / 10) 0 - max (J 3 / pool 100 J - 1 / 10) 0),
    bound (J 2) (J 3) (abs_le.mp hgap).2⟩

theorem query_alternative_cap {J : Fin 6 → ℝ} {D a d : ℝ}
    (h : QueryLoadBounds J D a d) (hd : 7 / 50 ≤ d) :
    normalizedTarget 100 (1 / 10) J 3 ≤ 7 / 50 := by
  have hp := query_pool_floor h
  have hm := mul_nonneg h.D_nonneg h.a_nonneg
  apply query_share_cap (by linarith : 0 < pool 100 J) (by norm_num)
  linarith [h.pool_lower,h.alternative_upper]

theorem query_stop_cue_floor {J : Fin 6 → ℝ} {a d : ℝ}
    (h : QueryLoadBounds J 10000 a d) (ha : a ≤ 3 / 40) (hd : d ≤ a + 1 / 100) :
    3 / 40 ≤ normalizedTarget 100 (1 / 10) J 2 := by
  have hp := query_pool_floor h
  apply query_share_floor (by linarith : 0 < pool 100 J)
  linarith [h.pool_upper,h.cue_lower]

theorem query_continue_cue_floor {J : Fin 6 → ℝ} {D a d : ℝ}
    (h : QueryLoadBounds J D a d) (hD : D ≤ 1150)
    (hd : d ≤ 3 / 25) (ha : a ≤ d + 1 / 100) :
    3 / 25 ≤ normalizedTarget 100 (1 / 10) J 3 := by
  have hp := query_pool_floor h
  have hm := mul_le_mul_of_nonneg_right hD h.a_nonneg
  apply query_share_floor (by linarith : 0 < pool 100 J)
  nlinarith [h.pool_upper,h.alternative_lower]

theorem query_stop_rival_cap {J : Fin 6 → ℝ} {a d : ℝ}
    (h : QueryLoadBounds J 10000 a d) (ha : a ≤ 151 / 1000) (hd : d ≤ a + 1 / 100) :
    normalizedTarget 100 (1 / 10) J 1 ≤ 9 / 100 := by
  have hp := query_pool_floor h
  apply query_share_cap (by linarith : 0 < pool 100 J) (by norm_num)
  linarith [h.pool_lower,h.wrong_upper]

theorem query_stop_winner_floor {J : Fin 6 → ℝ} {a d : ℝ}
    (h : QueryLoadBounds J 10000 a d) (ha : 37 / 500 ≤ a) (hd : d ≤ a + 1 / 100) :
    7 / 50 ≤ normalizedTarget 100 (1 / 10) J 0 := by
  have hp := query_pool_floor h
  apply query_share_floor (by linarith : 0 < pool 100 J)
  linarith [h.pool_upper,h.correct_lower]

theorem query_continue_rival_cap {J : Fin 6 → ℝ} {D a d : ℝ}
    (h : QueryLoadBounds J D a d) (hD : D ≤ 1150) (ha : a ≤ 151 / 1000) :
    normalizedTarget 100 (1 / 10) J 0 ≤ 1 / 50 := by
  have hp := query_pool_floor h
  have hm := mul_le_mul_of_nonneg_right hD h.a_nonneg
  apply query_share_cap (by linarith : 0 < pool 100 J) (by norm_num)
  nlinarith [h.correct_upper]

theorem query_continue_winner_floor {J : Fin 6 → ℝ} {D a d : ℝ}
    (h : QueryLoadBounds J D a d) (hD : D ≤ 1150)
    (hd : 119 / 1000 ≤ d) (ha : a ≤ d + 1 / 100) :
    11 / 100 ≤ normalizedTarget 100 (1 / 10) J 1 := by
  have hp := query_pool_floor h
  have hm := mul_le_mul_of_nonneg_right hD h.a_nonneg
  apply query_share_floor (by linarith : 0 < pool 100 J)
  nlinarith [h.pool_upper,h.wrong_lower]

end
end MindFormal.OmissionTests.L84
