import MindFormal.Example.A641Practice.JointEnclosure

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Joint
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
open Preparation (Coord State mind relationBank)

theorem cue_presence (noise : ℝ) (s : State) (j : Fin 6)
    (hr : (2/5:ℝ) ≤ mindTrace s j ()) :
    scale/4 ≤ (mind scale noise).drift.presence (mindTrace s j) := by
  rw [Preparation.presence_eq]
  change scale/4 ≤ scale*(mindTrace s j ()/(1+mindTrace s j ()))
  rw [← mul_div_assoc,le_div_iff₀ (by linarith : 0 < 1+mindTrace s j ())]
  norm_num [scale]
  linarith

theorem field_bounds (noise : ℝ) (s : State) (u q : Fin 6 → ℝ)
    (hx : ∀ i,mindActivity s i∈Icc (0:ℝ) (1001/1000))
    (hr : ∀ i,mindTrace s i ()∈Icc (0:ℝ) (1001/1000))
    (hW : ‖relationBank s‖ < 1/1000000000)
    (hx₀ : mindActivity s 0 ≤ 1/1000) (hq : q 0=0)
    (j : Fin 6) (hrj : (2/5:ℝ) ≤ mindTrace s j ()) :
    (u 0=0 → |assembledDrift (mind scale noise).drift u q s (.inl (0,j))| ≤ scale/100) ∧
    (u 0=1 → scale/10 ≤ assembledDrift (mind scale noise).drift u q s (.inl (0,j))) := by
  let d := (mind scale noise).drift
  let C := d.presence (mindTrace s j)
  let P := ∑ k,mindRelation s 0 k*mindActivity s k
  let e := d.drive (u 0) (q 0) (mindValue s 0)
  let x := mindActivity s 0
  let w := mindRelation s 0 j
  let M := d.gain (fun a b ↦ |assembledResidual d u s a b|)
  have hc : C∈Icc (0:ℝ) scale := Preparation.presence_bounds (by norm_num [scale]) noise _
    (fun l ↦ by cases l;exact (hr j).1)
  have hcl : scale/4 ≤ C := cue_presence noise s j hrj
  have hp : |P| ≤ 1/100000000 := by
    have hb := Preparation.prediction_bound s hx 0
    change |P| ≤ _ at hb
    linarith
  have hw : |w| ≤ 1/1000000000 := by
    have hh : |w| ≤ ‖relationBank s‖ := by
      simpa only [relationBank,Real.norm_eq_abs] using norm_le_pi_norm (relationBank s) (0,j)
    exact hh.trans hW.le
  have hm : M∈Ico (1:ℝ) 2 := Preparation.gain_bounds scale noise s u
  have hfield : assembledDrift d u q s (.inl (0,j))=
      ((1/2)*C*(e-P)+(1/2)*x*(C-w))*M := by
    change ((1-d.β)*C*(e-P)+d.β*x*(C-w))*M=_
    rw [Preparation.beta_eq]
    norm_num
  constructor
  · intro hu
    have he : e=0 := by
      change PageFamily.drive scale (u 0) (q 0) (mindValue s 0)=0
      rw [hu,hq]
      simp [PageFamily.drive,Saturation.ratio]
    have h1 : |(1/2)*C*(e-P)| ≤ (1/2)*scale*(1/100000000) := by
      rw [he,zero_sub,abs_mul,abs_mul,abs_neg,abs_of_nonneg hc.1]
      norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hc.2 (by norm_num : (0:ℝ) ≤ 1/2)) hp
        (abs_nonneg _) (by norm_num [scale])
    have h2 : |(1/2)*x*(C-w)| ≤ (1/2)*(1/1000)*(scale+1/1000000000) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (hx 0).1]
      norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      have hxb : (1/2)*mindActivity s 0 ≤ 1/2000 := by linarith
      exact mul_le_mul hxb
        ((abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg hc.1];exact hc.2) hw))
        (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2000)
    have hs := (abs_add_le _ _).trans (add_le_add h1 h2)
    rw [hfield,abs_mul,abs_of_nonneg (by linarith [hm.1] : 0 ≤ M)]
    have hh := mul_le_mul hs hm.2.le (by linarith [hm.1] : 0 ≤ M) (by norm_num [scale])
    norm_num [scale] at hh ⊢
    linarith
  · intro hu
    have he : 1 ≤ e := by
      change 1 ≤ PageFamily.drive scale (u 0) (q 0) (mindValue s 0)
      rw [hu,hq]
      exact (PageFamily.drive_bounds (by norm_num [scale]) (by norm_num) (by simp) _).1
    have hcorr : (scale/4)*(1-1/100000000) ≤ C*(e-P) := by
      apply mul_le_mul hcl
      · linarith [(abs_le.mp hp).2]
      · norm_num
      · exact hc.1
    have hbind : -(1/1000000000:ℝ) ≤ x*(C-w) := by
      have hww := (abs_le.mp hw).2
      have hxc := mul_nonneg (hx 0).1 hc.1
      have hxw := mul_le_mul_of_nonneg_left hww (hx 0).1
      have hxcap := mul_le_mul_of_nonneg_right hx₀ (by norm_num : (0:ℝ) ≤ 1/1000000000)
      nlinarith
    have hB : scale/10 ≤ (1/2)*C*(e-P)+(1/2)*x*(C-w) := by
      norm_num [scale] at hcorr ⊢
      nlinarith
    rw [hfield]
    have hpB : 0 ≤ (1/2)*C*(e-P)+(1/2)*x*(C-w) :=
      (by norm_num [scale] : (0:ℝ) ≤ scale/10).trans hB
    exact hB.trans (by nlinarith [mul_le_mul_of_nonneg_left hm.1 hpB])

end
end MindFormal.A641Practice.Joint
