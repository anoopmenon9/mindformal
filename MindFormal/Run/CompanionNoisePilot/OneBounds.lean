import MindFormal.Equations.CompanionNoisePilot.Completion
import MindFormal.Tools.CompanionNoisePilot.Bootstrap
import MindFormal.Run.ScoreCorridor
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- A coarse II estimate before establishing the zero target. The full
prediction-error and binding terms are both retained. -/
theorem one_writer_coarse {a m x r w q : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 100) (hm : 0 ≤ m) (hm' : m ≤ 1 / 100)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hw : |w| ≤ 1 / 50) (hq : q ∈ ({0, 1} : Set ℝ)) :
    |m / 2 * (r * a * q + x * r - x * (r + 1) * w)| ≤ 3 / 500 := by
  have hq0 : 0 ≤ q := by rcases hq with h | h <;> simp_all
  have hq1 : q ≤ 1 := by rcases hq with h | h <;> simp_all
  have hra : 0 ≤ r * a ∧ r * a ≤ 1 / 100 :=
    ⟨mul_nonneg hr ha, (mul_le_mul hr' ha' ha (by norm_num)).trans (by norm_num)⟩
  have hraq : 0 ≤ r * a * q ∧ r * a * q ≤ 1 / 100 :=
    ⟨mul_nonneg hra.1 hq0, (mul_le_mul hra.2 hq1 hq0 (by norm_num)).trans (by norm_num)⟩
  have hxr : 0 ≤ x * r ∧ x * r ≤ 1 :=
    ⟨mul_nonneg hx hr, (mul_le_mul hx' hr' hr (by norm_num)).trans (by norm_num)⟩
  have hxr1 : 0 ≤ x * (r + 1) ∧ x * (r + 1) ≤ 2 :=
    ⟨mul_nonneg hx (by linarith), by nlinarith⟩
  have hlast : |x * (r + 1) * w| ≤ 1 / 25 := by
    rw [abs_mul, abs_of_nonneg hxr1.1]
    nlinarith [mul_le_mul hxr1.2 hw (abs_nonneg w) (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum : |r * a * q + x * r - x * (r + 1) * w| ≤ 21 / 20 := by
    calc
      _ ≤ |r * a * q + x * r| + |x * (r + 1) * w| := abs_sub _ _
      _ ≤ 21 / 20 := by rw [abs_of_nonneg (add_nonneg hraq.1 hxr.1)]; linarith
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ m / 2)]
  nlinarith [mul_le_mul_of_nonneg_left hsum (show 0 ≤ m / 2 by positivity)]

/-- On a native one-content run with the declared coefficients and zero
world, the original activity/relation tube forces a zero target through
time two. No focus record or target is supplied to this bootstrap. -/
theorem one_native_zero_target (G : PhysicalGlobalData 1 2 Unit Unit)
    {a m γ : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 100)
    (hm : 0 < m) (hm' : m ≤ 1 / 100) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 1000)
    (hd : G.data = pilotData 0 a m γ (1 / 5) (by norm_num) (by norm_num))
    (hu : ∀ t, G.input t = 0)
    (hx0 : mindActivity (G.state 0) 0 = 3 / 5)
    (hr0 : mindTrace (G.state 0) 0 () = 3 / 5)
    (hw0 : mindRelation (G.state 0) 0 0 = 0)
    (hξx : ∀ t ∈ Icc (0 : ℝ) 2, |G.driver t.toNNReal (.inr (.inl 0))| ≤ 1 / 1000)
    (hξw : ∀ t ∈ Icc (0 : ℝ) 2, |G.driver t.toNNReal (.inl (0, 0))| ≤ 1 / 1000) :
    (∀ t ∈ Icc (0 : ℝ) 2, |mindRelation (G.state t) 0 0| < 1 / 50) ∧
    (∀ t ∈ Icc (0 : ℝ) 2, G.target 0 t = 0) := by
  have hx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
      0 ≤ mindActivity (G.state t) 0 ∧ mindActivity (G.state t) 0 ≤ 1 := by
    have h1 := G.activity_near_targetConv 0 hξx t ht
    have h2 := G.targetConv_le 0 ht.1
    rw [hx0, hd] at h2
    norm_num [pilotData, pilotActivity] at h2
    exact ⟨(G.realPath t).property.1 0, by linarith [(abs_le.mp h1).2]⟩
  have hr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
      0 ≤ mindTrace (G.state t) 0 () ∧ mindTrace (G.state t) 0 () ≤ 1 := by
    refine ⟨(G.realPath t).property.2 0 (), G.trace_le ht.1 le_rfl ?_ ?_ 0 ()⟩
    · intro i l
      have hi : i = 0 := Subsingleton.elim _ _
      have hl : l = () := Subsingleton.elim _ _
      rw [hi, hl, hr0]; norm_num
    · intro s hs i
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi]; exact (hx s ⟨hs.1, hs.2.trans ht.2⟩).2
  have hW : ∀ t ∈ Icc (0 : ℝ) 2, |mindRelation (G.state t) 0 0| < 1 / 50 := by
    apply strict_bootstrap (fun t ↦ |mindRelation (G.state t) 0 0|)
    · exact (((continuous_apply _).comp G.state.continuous).abs).continuousOn
    · rw [hw0]; norm_num
    · intro t ht hb
      have hc := G.coord_bound (.inl (0, 0)) rfl ht.1 (K := 3 / 500) (by
        intro s hs
        rw [hd, hu, pilot_one_relation]
        exact one_writer_coarse ha.le ha' hm.le hm' (hx s ⟨hs.1.le, hs.2.le.trans ht.2⟩).1
          (hx s ⟨hs.1.le, hs.2.le.trans ht.2⟩).2 (hr s ⟨hs.1.le, hs.2.le.trans ht.2⟩).1
          (hr s ⟨hs.1.le, hs.2.le.trans ht.2⟩).2 (hb s ⟨hs.1.le, hs.2.le⟩)
          (G.pulse_mem s 0))
      change |mindRelation (G.state t) 0 0 - mindRelation (G.state 0) 0 0| ≤ _ at hc
      rw [hw0, sub_zero] at hc
      have := hξw t ht
      linarith [ht.2]
  refine ⟨hW, ?_⟩
  intro t ht
  have hq : G.pulse t 0 ≤ 1 := by
    have := G.pulse_mem t 0
    rcases this with h | h <;> simp_all
  have hx' := hx t ht
  have hr' := hr t ht
  have hw' := abs_lt.mp (hW t ht)
  have hp : a * G.pulse t 0 ≤ 1 / 100 := by nlinarith
  have hγr : γ * mindTrace (G.state t) 0 () ≤ 1 / 1000 := by
    nlinarith [mul_le_mul_of_nonneg_left hr'.2 hγ.le]
  have hwx : mindRelation (G.state t) 0 0 * mindActivity (G.state t) 0 ≤ 1 / 50 := by
    nlinarith [mul_le_mul_of_nonneg_right hw'.2.le hx'.1]
  have hraw : a * G.pulse t 0 + γ * mindTrace (G.state t) 0 () +
      mindRelation (G.state t) 0 0 * mindActivity (G.state t) 0 ≤ 31 / 1000 := by linarith
  change normalizedTarget _ _ _ _ = 0
  rw [hd, hu]
  simp only [normalizedTarget, pool, Fin.sum_univ_one]
  rw [pilot_raw_zero]
  simp only [pilotData, pilotActivity, Fin.sum_univ_one]
  apply max_eq_right
  have hj : 0 ≤ max (a * G.pulse t 0 + γ * mindTrace (G.state t) 0 () +
      mindRelation (G.state t) 0 0 * mindActivity (G.state t) 0) 0 := le_max_right _ _
  have hj' : max (a * G.pulse t 0 + γ * mindTrace (G.state t) 0 () +
      mindRelation (G.state t) 0 0 * mindActivity (G.state t) 0) 0 ≤ 31 / 1000 :=
    max_le hraw (by norm_num)
  apply sub_nonpos.mpr
  apply (div_le_iff₀ (by linarith : 0 < 1 + max (a * G.pulse t 0 +
    γ * mindTrace (G.state t) 0 () + mindRelation (G.state t) 0 0 *
      mindActivity (G.state t) 0) 0)).2
  linarith

end
end MindFormal.CompanionNoisePilot
