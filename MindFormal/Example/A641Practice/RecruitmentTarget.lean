import MindFormal.Example.A641Practice.RecruitmentEnclosure

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Recruitment
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
open Preparation (Coord State mind relationBank)

theorem prediction_error (s : State)
    (hx : ∀ i,mindActivity s i∈Icc (0:ℝ) (1001/1000))
    (hW : ∀ i j,|mindRelation s i j-(if i=3 ∧ j=3 then 10 else 0)| ≤ 1/8000)
    (i : Fin 6) :
    |(∑ j,mindRelation s i j*mindActivity s j)-
      (if i=3 then 10*mindActivity s 3 else 0)| ≤ 1/1000 := by
  have hbase : (∑ j : Fin 6,(if i=3 ∧ j=3 then (10:ℝ) else 0)*mindActivity s j)=
      if i=3 then 10*mindActivity s 3 else 0 := by
    by_cases hi : i=3 <;> simp [hi]
  have hs := TaskPreparations.sum_bound
    (fun j ↦ (mindRelation s i j-(if i=3 ∧ j=3 then 10 else 0))*mindActivity s j)
    (fun j ↦ by
      rw [abs_mul,abs_of_nonneg (hx j).1]
      exact mul_le_mul (hW i j) (hx j).2 (hx j).1 (by norm_num))
  have he : (∑ j,(mindRelation s i j-(if i=3 ∧ j=3 then 10 else 0))*mindActivity s j)=
      (∑ j,mindRelation s i j*mindActivity s j)-
        (if i=3 then 10*mindActivity s 3 else 0) := by
    simp only [sub_mul,Finset.sum_sub_distrib,hbase]
  rw [he] at hs
  norm_num at hs
  linarith

theorem target_lower (noise : ℝ) (s : State) (q : Fin 6 → ℝ)
    (hx : ∀ i,mindActivity s i∈Icc (0:ℝ) (1001/1000))
    (hW : ∀ i j,|mindRelation s i j-(if i=3 ∧ j=3 then 10 else 0)| ≤ 1/8000)
    (hxm : (1999/10000:ℝ) < mindActivity s 3) (hq : ∀ i,q i∈({0,1}:Set ℝ)) :
    (1/2:ℝ) < normalizedTarget (mind scale noise).drift.activity.σ
      (mind scale noise).drift.activity.g
      (assembledInputs (mind scale noise).drift background q s) 3 := by
  let J := assembledInputs (mind scale noise).drift background q s
  have hraw (i : Fin 6) : Preparation.raw scale noise s background q i=
      PageFamily.drive scale (background i) (q i) (mindValue s i)+
        ∑ j,mindRelation s i j*mindActivity s j := Preparation.raw_eq _ _ _ _ _ _
  have hdrive (i : Fin 6) := PageFamily.drive_bounds (by norm_num [scale] : 0 ≤ scale)
    (by fin_cases i <;> norm_num [background] : 0 ≤ background i) (hq i) (mindValue s i)
  have hmraw : (19/10:ℝ) ≤ Preparation.raw scale noise s background q 3 := by
    rw [hraw]
    have hp := (abs_le.mp (prediction_error s hx hW 3)).1
    norm_num [background] at hp ⊢
    have hd := (hdrive 3).1
    norm_num [background] at hd
    linarith
  have hm : (19/10:ℝ) ≤ J 3 := by
    change (19/10:ℝ) ≤ (mind scale noise).drift.transform.ψ (Preparation.raw scale noise s background q 3)
    rw [Preparation.transform_eq]
    exact hmraw.trans (le_max_left _ _)
  have ho (i : Fin 6) (hi : i≠3) : J i ≤ background i+1/500 := by
    have hp := (abs_le.mp (prediction_error s hx hW i)).2
    simp only [hi,ite_false,sub_zero] at hp
    change (mind scale noise).drift.transform.ψ (Preparation.raw scale noise s background q i) ≤ _
    rw [Preparation.transform_eq,max_le_iff]
    constructor
    · rw [hraw]
      have hb := (hdrive i).2
      norm_num [scale] at hb ⊢
      linarith
    · have hb : 0 ≤ background i := by fin_cases i <;> norm_num [background]
      linarith
  have hJ : ∀ i,0 ≤ J i := fun i ↦ (mind scale noise).drift.transform.nonneg _
  have hpool : pool 1 J=1+J 0+J 1+J 2+J 3+J 4+J 5 := by
    norm_num [pool,Fin.sum_univ_succ]
    ring
  have hp : 0 < pool 1 J := by rw [hpool];linarith [hJ 0,hJ 1,hJ 2,hJ 3,hJ 4,hJ 5]
  have h0 := ho 0 (by decide)
  have h1 := ho 1 (by decide)
  have h2 := ho 2 (by decide)
  have h4 := ho 4 (by decide)
  have h5 := ho 5 (by decide)
  norm_num [background] at h0 h1 h2 h4 h5
  rw [Preparation.sigma_eq,Preparation.g_eq]
  apply lt_of_lt_of_le _ (le_max_left _ _)
  rw [lt_sub_iff_add_lt,lt_div_iff₀ hp,hpool]
  linarith

/-- The retained diagonal support recruits a candidate which was below
awareness, before any new diagnostic or primary pulse can arrive. -/
theorem recruitment (G : PhysicalGlobalData 6 2 Unit Unit) {noise : ℝ}
    (hd : G.data=(mind scale noise).drift) (hi : G.state 0=initial.val)
    (hu : ∀ t∈Icc (0:ℝ) duration,∀ i,G.input t i∈Icc (0:ℝ) 10)
    (hinput : ∀ t∈Ioc (0:ℝ) duration,G.input t=background)
    (hnoise : ∀ t∈Icc (0:ℝ) (3/2),∀ c,|G.driver t.toNNReal c| ≤ allowance) :
    mindActivity (G.state 0) 3 < 1/5 ∧ (1/5:ℝ) < mindActivity (G.state duration) 3 := by
  have henc := state_enclosure G hd hi hu hnoise
  have htgt (t : ℝ) (ht : t∈Ioc (0:ℝ) duration) : (1/2:ℝ) < G.target 3 t := by
    unfold PhysicalGlobalData.target
    rw [hd,hinput t ht]
    exact target_lower noise (G.state t) (G.pulse t)
      (henc.1 t ⟨ht.1.le,by norm_num [duration] at ht;linarith [ht.2]⟩)
      (henc.2 t ⟨ht.1.le,ht.2⟩) (lower_activity G hd hi hnoise ⟨ht.1.le,ht.2⟩)
      (G.pulse_mem t)
  have hnu : G.data.activity.ν=10 := by
    rw [hd]
    norm_num [Preparation.mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
      A595Carried.Source.withGain,Preparation.scaledPresence,Preparation.pageDrive,
      EquationInstance.drift,RationalMind.toInstance,Preparation.data]
  have hg : G.data.activity.g=1/100 := by rw [hd];exact Preparation.g_eq scale noise
  have hh := G.activity_from_bounds 3 (a:=0) (t:=duration) (lo:=1/2) (hi:=99/100) (b:=allowance)
    le_rfl (by norm_num [duration]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [allowance])
    (fun t ht ↦ ⟨(htgt t ht).le,by have h:=(G.target_bounds 3 t).2.le;rw [hg] at h;linarith⟩)
    (fun t ht ↦ by
      simp only [Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,sub_zero]
      exact hnoise t ⟨ht.1,by norm_num [duration] at ht;linarith [ht.2]⟩ _)
  have hs : mindActivity (G.state 0) 3=1/5-duration := by rw [hi];rfl
  have hl := hh.1
  rw [hnu,hs] at hl
  norm_num [referenceActivity,duration,allowance] at hl
  have he : Real.exp (-(1/10000:ℝ)) ≤ (10000:ℝ)/10001 := by
    rw [Real.exp_neg]
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<10001/10000)
      (show (10001/10000:ℝ) ≤ Real.exp (1/10000) by linarith [Real.add_one_le_exp (1/10000)])
    simpa using h
  refine ⟨by rw [hs];norm_num [duration],?_⟩
  change (1/5:ℝ) < mindActivity (G.state (1/100000)) 3
  nlinarith

end
end MindFormal.A641Practice.Recruitment
