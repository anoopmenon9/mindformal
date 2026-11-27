import MindFormal.Chapters.Ch20.OmissionTests.L84.QueryMargins
import MindFormal.Chapters.Ch20.OmissionTests.L84.QueryScalar

set_option linter.style.header false

/-! The actual cue ramp on the original full native run. The bounds
below derive the cue bands from carried small activity and paid noise;
the bands are not imposed by an input or a reference field. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (noise : ℝ)

theorem query_actual_target (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift)
    {t : ℝ} (hinput : G.input t = omissionQuery) (i : Fin 6) :
    G.target i t = normalizedTarget 100 (1 / 10)
      (assembledInputs (exposureInstance hν hlam noise).drift omissionQuery (G.pulse t)
        (G.state t)) i := by
  unfold PhysicalGlobalData.target
  rw [hdata,hinput]
  change normalizedTarget (↑(100 : ℚ) : ℝ) (↑(1 / 10 : ℚ) : ℝ) _ i = _
  norm_num only [Rat.cast_div,Rat.cast_ofNat]

theorem query_cue_bands (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift) (arm : Bool)
    {H b : ℝ} (hb : b ≤ 1 / 10 ^ 60)
    (hstart : ∀ i, G.x 4 i ≤ 1 / 10 ^ 10)
    (hinput : ∀ u ∈ Icc (4 : ℝ) H, G.input u = omissionQuery)
    (hloads : ∀ u ∈ Icc (4 : ℝ) H,
      QueryLoadBounds (assembledInputs (exposureInstance hν hlam noise).drift
        omissionQuery (G.pulse u) (G.state u)) (queryRoute arm) (G.x u 2) (G.x u 3))
    (hnoise : ∀ u ∈ Icc (4 : ℝ) H, ∀ k : Fin 6,
      |G.driver u.toNNReal (.inr (.inl k))| ≤ b) :
    ∀ t ∈ Icc (4 : ℝ) H,
      |G.x t 2-G.x t 3| ≤ 1 / 100 ∧ G.x t 3 ≤ 141 / 1000 ∧ G.x t 2 ≤ 151 / 1000 := by
  have htarget (u : ℝ) (hu : u ∈ Icc (4 : ℝ) H) (i : Fin 6) :=
    query_actual_target hν hlam noise G hdata (hinput u hu) i
  have hgap (u : ℝ) (hu : u ∈ Icc (4 : ℝ) H) :
      |G.target 2 u-G.target 3 u| ≤ 1 / 125 := by
    rw [htarget u hu 2,htarget u hu 3]
    exact query_target_cue_gap (hloads u hu)
  have hd (t : ℝ) (ht : t ∈ Icc (4 : ℝ) H) : |G.x t 2-G.x t 3| ≤ 1 / 100 := by
    have h02 : 0 ≤ G.x 4 2 := (G.realPath 4).property.1 2
    have h03 : 0 ≤ G.x 4 3 := (G.realPath 4).property.1 3
    have h23 := query_activity_difference G 2 3 ht.1 (by norm_num : (0 : ℝ) ≤ 1 / 125)
      (by linarith [hstart 2]) (fun u hu k ↦ hnoise u ⟨hu.1,hu.2.trans ht.2⟩ k)
      (fun u hu ↦ (abs_le.mp (hgap u ⟨hu.1,hu.2.trans ht.2⟩)).2)
    have h32 := query_activity_difference G 3 2 ht.1 (by norm_num : (0 : ℝ) ≤ 1 / 125)
      (by linarith [hstart 3]) (fun u hu k ↦ hnoise u ⟨hu.1,hu.2.trans ht.2⟩ k)
      (fun u hu ↦ by linarith [(abs_le.mp (hgap u ⟨hu.1,hu.2.trans ht.2⟩)).1])
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  intro t ht
  have hc := query_activity_cap G 3 ht.1 (by norm_num : (0 : ℝ) ≤ 7 / 50)
    (by linarith [hstart 3]) (fun u hu ↦ hnoise u ⟨hu.1,hu.2.trans ht.2⟩ 3)
    (fun u hu hx ↦ by
      rw [htarget u ⟨hu.1,hu.2.trans ht.2⟩ 3]
      exact query_alternative_cap (hloads u ⟨hu.1,hu.2.trans ht.2⟩) hx)
  exact ⟨hd t ht,by linarith,by linarith [(abs_le.mp (hd t ht)).2]⟩

theorem query_cue_floor (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift) (arm : Bool)
    {H b : ℝ} (hb : b ≤ 1 / 10 ^ 60)
    (hstart : ∀ i, G.x 4 i ≤ 1 / 10 ^ 10)
    (hinput : ∀ u ∈ Icc (4 : ℝ) H, G.input u = omissionQuery)
    (hloads : ∀ u ∈ Icc (4 : ℝ) H,
      QueryLoadBounds (assembledInputs (exposureInstance hν hlam noise).drift
        omissionQuery (G.pulse u) (G.state u)) (queryRoute arm) (G.x u 2) (G.x u 3))
    (hnoise : ∀ u ∈ Icc (4 : ℝ) H, ∀ k : Fin 6,
      |G.driver u.toNNReal (.inr (.inl k))| ≤ b) :
    ∀ t ∈ Icc (4 : ℝ) H,
      referenceActivity G.data.activity.ν (if arm then 3 / 25 else 3 / 40) 0 (t-4)-2*b ≤
        G.x t (if arm then 3 else 2) := by
  intro t ht
  have hbands := query_cue_bands hν hlam noise G hdata arm hb
    hstart hinput hloads hnoise
  have htarget (u : ℝ) (hu : u ∈ Icc (4 : ℝ) t) (i : Fin 6) :=
    query_actual_target hν hlam noise G hdata (hinput u ⟨hu.1,hu.2.trans ht.2⟩) i
  cases arm
  · simp only [Bool.false_eq_true,ite_false]
    apply query_activity_floor G 2 ht.1 (by norm_num)
      (fun u hu ↦ hnoise u ⟨hu.1,hu.2.trans ht.2⟩ 2)
    intro u hu hx
    rw [htarget u hu 2]
    apply query_stop_cue_floor (by simpa [queryRoute] using hloads u ⟨hu.1,hu.2.trans ht.2⟩) hx
    have hd := (abs_le.mp (hbands u ⟨hu.1,hu.2.trans ht.2⟩).1).1
    linarith
  · simp only [ite_true]
    apply query_activity_floor G 3 ht.1 (by norm_num)
      (fun u hu ↦ hnoise u ⟨hu.1,hu.2.trans ht.2⟩ 3)
    intro u hu hx
    rw [htarget u hu 3]
    apply query_continue_cue_floor (hloads u ⟨hu.1,hu.2.trans ht.2⟩)
      (by simpa [queryRoute] using exam_link_three_sharp.le) hx
    have hd := (abs_le.mp (hbands u ⟨hu.1,hu.2.trans ht.2⟩).1).2
    linarith

end
end MindFormal.OmissionTests.L84
