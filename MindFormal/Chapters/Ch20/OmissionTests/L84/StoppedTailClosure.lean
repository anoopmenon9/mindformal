import MindFormal.Chapters.Ch20.OmissionTests.L84.StoppedTailWrites

set_option linter.style.header false

/-! First-exit closure of the particular stopped omission branch.
No quiet path, link retention or native focus schedule is a hypothesis.
The value coordinates keep their original dynamics; this theorem controls
the activities and relations needed for the subsequent native read. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (noise : ℝ)

theorem stopped_quiet_activity (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift)
    (hstart : G.state 0 = omissionStart) {t b : ℝ} (hTt : instructionWindow ≤ t)
    (hνlarge : (10 ^ 60 : ℝ) ≤ (ν : ℝ))
    (hnoise : ∀ u ∈ Icc 0 t, ∀ j, |G.driver u.toNNReal j| ≤ b)
    (hquiet : ∀ u ∈ Icc 0 t, ∀ i : Fin 6, i ≠ 4 → G.target i u = 0) :
    ∀ i : Fin 6, i ≠ 4 → G.x t i ≤ 1 / 10 ^ 20 + 4*b := by
  have ht : 0 ≤ t := instruction_window_positive.le.trans hTt
  have hνeq : G.data.activity.ν = (ν:ℝ) := by
    rw [hdata]
    simp [exposureInstance,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]
  intro i hi
  have hx0 : G.x 0 i ≤ 1 := by
    change mindActivity (G.state 0) i ≤ 1
    rw [hstart]
    fin_cases i <;> norm_num [omissionStart,exposureState,mindActivity,exposureLevel]
  have hr := (omission_activity_read_bounds G i le_rfl ht
    (fun u hu ↦ hnoise u hu _) (fun u hu ↦ by
      rw [hquiet u hu i hi]; exact ⟨le_rfl,le_rfl⟩)).2
  rw [hνeq] at hr
  have hm := referenceActivity_start_mono (ν := (ν:ℝ)) (c := 0) (t := t) hx0
  have he : Real.exp (-(ν:ℝ)*t) ≤ 1 / 10 ^ 20 := by
    apply (Real.exp_le_exp.mpr (show -(ν:ℝ)*t ≤ -(ν:ℝ)*instructionWindow by
      have hνr : 0 < (ν:ℝ) := by exact_mod_cast hν
      nlinarith)).trans
    exact instruction_window_exp_bound hνlarge
  simp only [referenceActivity,sub_zero,zero_add,one_mul,neg_mul] at hm hr
  rw [neg_mul] at he
  linarith

/-- The native stopping branch retains every entering link within one
hundredth through any instruction-only horizon up to time three, while
all five other activities remain small after the first short window.
Neither conclusion is supplied as an enclosure or event certificate. -/
theorem stopped_tail_closed (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift)
    (hstart : G.state 0 = omissionStart) {H b : ℝ}
    (hTH : instructionWindow ≤ H) (hH3 : H ≤ 3)
    (hνlarge : (10 ^ 60 : ℝ) ≤ (ν : ℝ)) (hLam : (lam : ℝ) = 10 ^ 15)
    (hb : b ≤ 1 / 10 ^ 60)
    (hinput : ∀ u ∈ Icc 0 H, G.input u = instructionOnly u)
    (hnoise : ∀ u ∈ Icc 0 H, ∀ j, |G.driver u.toNNReal j| ≤ b) :
    ∀ t ∈ Icc instructionWindow H,
      (∀ i j, |mindRelation (G.state t) i j-mindRelation omissionStart i j| < 1/100) ∧
      (∀ i : Fin 6, i ≠ 4 → G.x t i < 1/100000) := by
  classical
  have hb0 : b ≤ 1/1000000 := by norm_num at hb ⊢; linarith
  have hcap : (lam:ℝ) ≤ 10 ^ 15 := hLam.le
  have hn0 := fun u hu j ↦ (hnoise u hu j).trans hb0
  let I := (Fin 6 × Fin 6) ⊕ {i : Fin 6 // i ≠ 4}
  let y : C(HorizonTime (H-instructionWindow), I → ℝ) :=
    ⟨fun s c ↦ match c with
      | .inl ij => mindRelation (G.state (s+instructionWindow)) ij.1 ij.2-
          mindRelation omissionStart ij.1 ij.2
      | .inr i => 100000 * G.x (s+instructionWindow) i,
      by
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
    apply (pi_norm_lt_iff (by norm_num : (0:ℝ) < 1)).mpr
    intro c
    rcases c with ⟨i,j⟩ | i
    · have he := native_instruction_relation_end hν hlam noise G hdata hstart hcap hb0
        (fun u hu ↦ hinput u ⟨hu.1,hu.2.trans hTH⟩)
        (fun u hu j ↦ hnoise u ⟨hu.1,hu.2.trans hTH⟩ j) i j
      change |mindRelation (G.state (0+instructionWindow)) i j-
        mindRelation omissionStart i j| < 1
      simp only [zero_add]
      norm_num [instructionWindow,maskRate] at he hb ⊢
      linarith
    · have he := native_instruction_end_priced hν hlam noise G hdata hstart hcap hνlarge hb0
        (fun u hu ↦ hinput u ⟨hu.1,hu.2.trans hTH⟩)
        (fun u hu j ↦ hnoise u ⟨hu.1,hu.2.trans hTH⟩ j) i i.property
      change |100000 * G.x (0+instructionWindow) i| < 1
      rw [zero_add,abs_of_nonneg (show 0 ≤ 100000 * G.x instructionWindow i by
        exact mul_nonneg (by norm_num) ((G.realPath instructionWindow).property.1 i))]
      norm_num at he hb ⊢
      linarith
  have decode (r : HorizonTime (H-instructionWindow))
      (hr : ∀ s, s ≤ r → ‖y s‖ ≤ 1) :
      (∀ u ∈ Icc instructionWindow (r+instructionWindow), ∀ i j,
        |mindRelation (G.state u) i j-mindRelation omissionStart i j| ≤ 1) ∧
      (∀ u ∈ Icc instructionWindow (r+instructionWindow), ∀ i : Fin 6,
        i ≠ 4 → G.x u i ≤ 1/100000) := by
    constructor
    · intro u hu i j
      let s : HorizonTime (H-instructionWindow) :=
        ⟨u-instructionWindow,sub_nonneg.mpr hu.1,by have := r.property.2; linarith [hu.2]⟩
      have hs : s ≤ r := by change u-instructionWindow ≤ (r:ℝ); linarith [hu.2]
      have hd := (norm_le_pi_norm (y s) (.inl (i,j))).trans (hr s hs)
      simpa [y,s,Real.norm_eq_abs] using hd
    · intro u hu i hi
      let s : HorizonTime (H-instructionWindow) :=
        ⟨u-instructionWindow,sub_nonneg.mpr hu.1,by have := r.property.2; linarith [hu.2]⟩
      have hs : s ≤ r := by change u-instructionWindow ≤ (r:ℝ); linarith [hu.2]
      have hd := (norm_le_pi_norm (y s) (.inr ⟨i,hi⟩)).trans (hr s hs)
      have hd' : |100000 * G.x u i| ≤ 1 := by simpa [y,s,Real.norm_eq_abs] using hd
      linarith [(abs_le.mp hd').2]
  have hall (r : HorizonTime (H-instructionWindow)) : ‖y r‖ < 1 := by
    by_contra hn
    obtain ⟨r0,_,he,hbefore⟩ := continuousPath_first_exit (sub_nonneg.mpr hTH) y hzero
      ⟨r,not_lt.mp hn⟩
    obtain ⟨hW,hsmall⟩ := decode r0 hbefore
    have hr0 : instructionWindow ≤ (r0:ℝ)+instructionWindow := by linarith [r0.property.1]
    have hrH : (r0:ℝ)+instructionWindow ≤ H := by linarith [r0.property.2]
    have hinput0 (u : ℝ) (hu : u ∈ Icc 0 ((r0:ℝ)+instructionWindow)) :
        G.input u = instructionOnly u := hinput u ⟨hu.1,hu.2.trans hrH⟩
    have hnoise0 (u : ℝ) (hu : u ∈ Icc 0 ((r0:ℝ)+instructionWindow)) (j) :
        |G.driver u.toNNReal j| ≤ b := hnoise u ⟨hu.1,hu.2.trans hrH⟩ j
    have hw := stopped_write_improvement hν hlam noise G hdata hstart hr0
      (hrH.trans hH3) hνlarge hLam hb hinput0 hnoise0 hW hsmall
    have hquiet := (stopped_tail_quiet hν hlam noise G hdata hstart hr0 hcap hinput0
      (fun u hu j ↦ (hnoise0 u hu j).trans hb0) hW hsmall).1
    have hx := stopped_quiet_activity hν hlam noise G hdata hstart hr0 hνlarge hnoise0 hquiet
    have hstrict : ‖y r0‖ < 1 := by
      apply (pi_norm_lt_iff (by norm_num : (0:ℝ) < 1)).mpr
      intro c
      rcases c with ⟨i,j⟩ | i
      · change |mindRelation (G.state (r0+instructionWindow)) i j-
          mindRelation omissionStart i j| < 1
        exact (hw i j).trans (by norm_num)
      · change |100000 * G.x (r0+instructionWindow) i| < 1
        rw [abs_of_nonneg (show 0 ≤ 100000 * G.x (r0+instructionWindow) i by
          exact mul_nonneg (by norm_num) ((G.realPath (r0+instructionWindow)).property.1 i))]
        have ha := hx i i.property
        norm_num at ha hb ⊢
        linarith
    linarith
  intro t ht
  let r : HorizonTime (H-instructionWindow) :=
    ⟨t-instructionWindow,sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
  have hr : (r:ℝ)+instructionWindow = t := by dsimp [r]; ring
  obtain ⟨hW,hsmall⟩ := decode r (fun s _ ↦ (hall s).le)
  rw [hr] at hW hsmall
  have hinput0 (u : ℝ) (hu : u ∈ Icc 0 t) :
      G.input u = instructionOnly u := hinput u ⟨hu.1,hu.2.trans ht.2⟩
  have hnoise0 (u : ℝ) (hu : u ∈ Icc 0 t) (j) :
      |G.driver u.toNNReal j| ≤ b := hnoise u ⟨hu.1,hu.2.trans ht.2⟩ j
  refine ⟨stopped_write_improvement hν hlam noise G hdata hstart ht.1 (ht.2.trans hH3)
    hνlarge hLam hb hinput0 hnoise0 hW hsmall,?_⟩
  have hq := (stopped_tail_quiet hν hlam noise G hdata hstart ht.1 hcap hinput0
    (fun u hu j ↦ (hnoise0 u hu j).trans hb0) hW hsmall).1
  intro i hi
  have hx := stopped_quiet_activity hν hlam noise G hdata hstart ht.1 hνlarge hnoise0 hq i hi
  norm_num at hx hb ⊢
  linarith

end
end MindFormal.OmissionTests.L84
