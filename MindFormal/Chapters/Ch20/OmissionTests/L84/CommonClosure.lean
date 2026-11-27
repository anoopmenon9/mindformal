import MindFormal.Chapters.Ch20.OmissionTests.L84.CommonWrites

set_option linter.style.header false

/-! First-exit closure on the common neutral interval for either
carried member of the paired program. All target and retention bounds
are consequences on the original run, with no rest certificate supplied. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (noise : ℝ)

theorem common_rest_closed (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift)
    (hstart : G.state 0 = omissionStart)
    (B : Fin 6 → Fin 6 → ℝ) (hB : ∀ i j, |B i j| ≤ 10000)
    (hcol : ∀ i, B i 4 = 0)
    (hB3 : ∀ i j, |mindRelation (G.state 3) i j - B i j| ≤ 1 / 100)
    {H b : ℝ} (hTH : 3 + instructionWindow ≤ H) (hH4 : H ≤ 4)
    (hνlarge : (10 ^ 60 : ℝ) ≤ (ν : ℝ)) (hLam : (lam : ℝ) = 10 ^ 15)
    (hb : b ≤ 1 / 10 ^ 60)
    (hinput : ∀ u ∈ Icc (3 : ℝ) H, G.input u = instructionOnly (u - 3))
    (hnoise : ∀ u ∈ Icc (0 : ℝ) H, ∀ j, |G.driver u.toNNReal j| ≤ b) :
    ∀ t ∈ Icc (3 + instructionWindow) H,
      (∀ i j, |mindRelation (G.state t) i j - B i j| < 1 / 50) ∧
      (∀ i : Fin 6, i ≠ 4 → G.x t i < 1 / 100000) := by
  classical
  have hb0 : b ≤ 1 / 1000000 := by norm_num at hb ⊢; linarith
  have hphys := omission_activity_trace_box hν hlam noise G hdata hstart
    (fun u hu i ↦ (hnoise u hu _).trans hb0)
  have h3H : 3 ≤ H := by linarith [instruction_window_positive]
  have hx3 (i : Fin 6) : G.x 3 i ≤ 2 := (hphys 3 ⟨by norm_num,h3H⟩).1 i |>.2
  have hinit := common_window_closed hν hlam noise G hdata B hB hB3 hb
    (fun u hu ↦ hphys u ⟨by linarith [hu.1],hu.2.trans hTH⟩)
    (fun u hu ↦ hinput u ⟨hu.1,hu.2.trans hTH⟩)
    (fun u hu j ↦ hnoise u ⟨hu.1,hu.2.trans hTH⟩ j)
  have hquiet0 := common_window_targets hν hlam noise G hdata B hB hB3 hb
    (fun u hu ↦ hphys u ⟨by linarith [hu.1],hu.2.trans hTH⟩)
    (fun u hu ↦ hinput u ⟨hu.1,hu.2.trans hTH⟩)
    (fun u hu j ↦ hnoise u ⟨hu.1,hu.2.trans hTH⟩ j)
  have hx0 := common_quiet_activity hν hlam noise G hdata le_rfl hνlarge hx3
    (fun u hu j ↦ hnoise u ⟨hu.1,hu.2.trans hTH⟩ j) hquiet0
  let I := (Fin 6 × Fin 6) ⊕ {i : Fin 6 // i ≠ 4}
  let y : C(HorizonTime (H-(3 + instructionWindow)), I → ℝ) :=
    ⟨fun s c ↦ match c with
      | .inl ij => mindRelation (G.state (s+(3 + instructionWindow))) ij.1 ij.2-B ij.1 ij.2
      | .inr i => 100000*G.x (s+(3 + instructionWindow)) i,by
        have hc := G.state.continuous
        apply continuous_pi
        intro c
        rcases c with ij | i
        · dsimp only
          unfold mindRelation
          fun_prop
        · dsimp only
          unfold PhysicalGlobalData.x mindActivity
          fun_prop⟩
  have hzero : ‖y ⟨0,le_rfl,sub_nonneg.mpr hTH⟩‖ < 1 := by
    apply (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).mpr
    intro c
    rcases c with ⟨i,j⟩ | i
    · change |mindRelation (G.state (0+(3 + instructionWindow))) i j - B i j| < 1
      rw [zero_add]
      exact (hinit _ ⟨by linarith [instruction_window_positive],le_rfl⟩ i j).trans_lt
        (by norm_num)
    · change |100000*G.x (0+(3 + instructionWindow)) i| < 1
      rw [zero_add,abs_of_nonneg (show 0 ≤ 100000*G.x (3 + instructionWindow) i by
        exact mul_nonneg (by norm_num) ((G.realPath (3 + instructionWindow)).property.1 i))]
      have he := hx0 i i.property
      norm_num at he hb ⊢
      linarith
  have decode (r : HorizonTime (H-(3 + instructionWindow)))
      (hr : ∀ s, s ≤ r → ‖y s‖ ≤ 1) :
      (∀ u ∈ Icc (3 + instructionWindow) (r+(3 + instructionWindow)), ∀ i j,
        |mindRelation (G.state u) i j - B i j| ≤ 1) ∧
      (∀ u ∈ Icc (3 + instructionWindow) (r+(3 + instructionWindow)), ∀ i : Fin 6,
        i ≠ 4 → G.x u i ≤ 1 / 100000) := by
    constructor
    · intro u hu i j
      let s : HorizonTime (H-(3 + instructionWindow)) :=
        ⟨u-(3 + instructionWindow),sub_nonneg.mpr hu.1,
          by have := r.property.2; linarith [hu.2]⟩
      have hs : s ≤ r := by change u-(3 + instructionWindow) ≤ (r : ℝ); linarith [hu.2]
      have hd := (norm_le_pi_norm (y s) (.inl (i,j))).trans (hr s hs)
      simpa [y,s,Real.norm_eq_abs] using hd
    · intro u hu i hi
      let s : HorizonTime (H-(3 + instructionWindow)) :=
        ⟨u-(3 + instructionWindow),sub_nonneg.mpr hu.1,
          by have := r.property.2; linarith [hu.2]⟩
      have hs : s ≤ r := by change u-(3 + instructionWindow) ≤ (r : ℝ); linarith [hu.2]
      have hd := (norm_le_pi_norm (y s) (.inr ⟨i,hi⟩)).trans (hr s hs)
      have hd' : |100000*G.x u i| ≤ 1 := by simpa [y,s,Real.norm_eq_abs] using hd
      linarith [(abs_le.mp hd').2]
  have hall (r : HorizonTime (H-(3 + instructionWindow))) : ‖y r‖ < 1 := by
    by_contra hn
    obtain ⟨r0,_,he,hbefore⟩ := continuousPath_first_exit (sub_nonneg.mpr hTH) y hzero
      ⟨r,not_lt.mp hn⟩
    obtain ⟨hW,hsmall⟩ := decode r0 hbefore
    have hr0 : 3 + instructionWindow ≤ (r0 : ℝ)+(3 + instructionWindow) :=
      by linarith [r0.property.1]
    have hrH : (r0 : ℝ)+(3 + instructionWindow) ≤ H := by linarith [r0.property.2]
    have hinput0 (u : ℝ) (hu : u ∈ Icc (3 : ℝ) ((r0 : ℝ)+(3 + instructionWindow))) :
        G.input u = instructionOnly (u - 3) := hinput u ⟨hu.1,hu.2.trans hrH⟩
    have hnoise0 (u : ℝ) (hu : u ∈ Icc (0 : ℝ) ((r0 : ℝ)+(3 + instructionWindow))) (j) :
        |G.driver u.toNNReal j| ≤ b := hnoise u ⟨hu.1,hu.2.trans hrH⟩ j
    have hw := common_write_improvement hν hlam noise G hdata hstart B hB hcol hB3 hr0
      (hrH.trans hH4) hνlarge hLam hb hinput0 hnoise0 hW hsmall
    have hquiet := (common_tail_targets hν hlam noise G hdata hstart B hB hcol hB3 hr0 hb
      hinput0 hnoise0 hW hsmall).1
    have hx := common_quiet_activity hν hlam noise G hdata hr0 hνlarge hx3 hnoise0 hquiet
    have hs : ‖y r0‖ < 1 := by
      apply (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).mpr
      intro c
      rcases c with ⟨i,j⟩ | i
      · change |mindRelation (G.state (r0+(3 + instructionWindow))) i j - B i j| < 1
        exact (hw i j).trans (by norm_num)
      · change |100000*G.x (r0+(3 + instructionWindow)) i| < 1
        rw [abs_of_nonneg (show 0 ≤ 100000*G.x (r0+(3 + instructionWindow)) i by
          exact mul_nonneg (by norm_num) ((G.realPath (r0+(3 + instructionWindow))).property.1 i))]
        have ha := hx i i.property
        norm_num at ha hb ⊢
        linarith
    linarith
  intro t ht
  let r : HorizonTime (H-(3 + instructionWindow)) :=
    ⟨t-(3 + instructionWindow),sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
  have hr : (r : ℝ)+(3 + instructionWindow) = t := by dsimp [r]; ring
  obtain ⟨hW,hsmall⟩ := decode r (fun s _ ↦ (hall s).le)
  rw [hr] at hW hsmall
  have hinput0 (u : ℝ) (hu : u ∈ Icc (3 : ℝ) t) :
      G.input u = instructionOnly (u - 3) := hinput u ⟨hu.1,hu.2.trans ht.2⟩
  have hnoise0 (u : ℝ) (hu : u ∈ Icc (0 : ℝ) t) (j) :
      |G.driver u.toNNReal j| ≤ b := hnoise u ⟨hu.1,hu.2.trans ht.2⟩ j
  refine ⟨common_write_improvement hν hlam noise G hdata hstart B hB hcol hB3 ht.1
    (ht.2.trans hH4) hνlarge hLam hb hinput0 hnoise0 hW hsmall,?_⟩
  have hq := (common_tail_targets hν hlam noise G hdata hstart B hB hcol hB3 ht.1 hb
    hinput0 hnoise0 hW hsmall).1
  intro i hi
  have hx := common_quiet_activity hν hlam noise G hdata ht.1 hνlarge hx3 hnoise0 hq i hi
  norm_num at hx hb ⊢
  linarith

end
end MindFormal.OmissionTests.L84
