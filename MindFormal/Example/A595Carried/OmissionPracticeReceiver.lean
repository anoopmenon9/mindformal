import MindFormal.Example.A595Carried.OmissionPracticeLead
import MindFormal.Tools.A595Carried.PracticeAlgebra

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open scoped BigOperators
open OmissionLeading

def receiverPrediction (s : State 2) : ℝ := ∑ j,mindRelation s 1 j*mindActivity s j

variable {P : Parameters} {D : Display 2} {a T K d G : ℝ}
  (B : PracticeBounds P D a T K d G)
include B

theorem PracticeBounds.at_weights {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∀ i j, |mindRelation ((reference P D).state (a+t)) i j| ≤ K :=
  B.weights (a+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem PracticeBounds.initial_link : |mindRelation ((reference P D).state a) 1 0| ≤ K :=
  B.weights a ⟨le_rfl,le_add_of_nonneg_right B.T_nonneg⟩ 1 0

theorem PracticeBounds.error_nonnegative :
    0 ≤ predictionError P K d G T ∧ 0 ≤ receiverTargetError P K d G T ∧
      0 ≤ receiverError P K d G T ∧ 0 ≤ writeError P K d G T := by
  have hm := P.m_pos
  have hK := B.K_bounds.1
  have hd := B.d_nonneg
  have hG := B.G_nonneg
  have hT := B.T_nonneg
  dsimp [predictionError,rowError,cueError,targetError,receiverTargetError,receiverError,
    writeError,traceError]
  constructor
  · positivity
  constructor
  · positivity
  constructor <;> positivity

theorem PracticeBounds.prediction_lead {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (_hw0 : 0 ≤ mindRelation ((reference P D).state a) 1 0) :
    |receiverPrediction ((reference P D).state (a+t))-
      mindRelation ((reference P D).state a) 1 0*Z0 t/2| ≤ predictionError P K d G T := by
  let s := (reference P D).state (a+t)
  let w := mindRelation ((reference P D).state a) 1 0
  have hK := B.K_bounds.1
  have hd := B.d_nonneg
  have hG := B.G_nonneg
  have hm := P.m_pos
  have hT := B.T_nonneg
  have ht0 := add_nonneg B.a_nonneg ht.1
  have hcaps := reference_caps P D (a+t) ht0
  have hx0 : mindActivity s 0 ∈ Icc (0:ℝ) 1 :=
    ⟨(hcaps.1 0).1,(hcaps.1 0).2.trans (by nlinarith [sq_nonneg P.m])⟩
  have hx1 : 0 ≤ mindActivity s 1 := (hcaps.1 1).1
  have hw : |w| ≤ K := B.initial_link
  have hrow : |(mindRelation s 1 0-w)*mindActivity s 0| ≤ rowError P K d T := by
    rw [abs_mul,abs_of_nonneg hx0.1]
    have h := mul_le_mul (B.row_increment ht 0) hx0.2 hx0.1
      (show 0 ≤ rowError P K d T by unfold rowError; positivity)
    simpa only [mul_one] using h
  have hcue : |w*(mindActivity s 0-Z0 t/2)| ≤ K*cueError P K d G := by
    rw [abs_mul]
    exact mul_le_mul hw (B.cue_activity ht) (abs_nonneg _) hK
  have hself : |mindRelation s 1 1*mindActivity s 1| ≤ K*(d+2*K) := by
    rw [abs_mul,abs_of_nonneg hx1]
    exact mul_le_mul (B.at_weights ht 1 1) (B.receiver_activity ht) hx1 hK
  have he : receiverPrediction s-w*Z0 t/2=
      (mindRelation s 1 0-w)*mindActivity s 0+
      w*(mindActivity s 0-Z0 t/2)+mindRelation s 1 1*mindActivity s 1 := by
    simp only [receiverPrediction,Fin.sum_univ_two]
    ring
  change |receiverPrediction s-w*Z0 t/2| ≤ _
  rw [he]
  have h := (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hrow hcue)) hself)
  exact h

theorem PracticeBounds.receiver_target_lead {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (hw0 : 0 ≤ mindRelation ((reference P D).state a) 1 0) :
    |(reference P D).target 1 (a+t)-
      mindRelation ((reference P D).state a) 1 0*Z0 t/4| ≤
      receiverTargetError P K d G T+K*(1-D.input (a+t) 0) := by
  let s := (reference P D).state (a+t)
  let w := mindRelation ((reference P D).state a) 1 0
  let z := w*Z0 t/2
  let J := neutralInputs (D.input (a+t)) s
  have hK := B.K_bounds.1
  have ht0 := add_nonneg B.a_nonneg ht.1
  have hcaps := reference_caps P D (a+t) ht0
  have hgap : 0 ≤ 1-D.input (a+t) 0 := sub_nonneg.mpr (D.bounds (a+t) 0).2
  have hZ := (omission_filter_bounds ht.1).1
  have hwK : w ≤ K := (le_abs_self w).trans B.initial_link
  have hz : 0 ≤ z := div_nonneg (mul_nonneg hw0 hZ.1) (by norm_num)
  have hzK : z ≤ K := by
    have h := mul_le_mul_of_nonneg_left hZ.2 hw0
    dsimp only [z]
    nlinarith
  have hJ : ∀ i, 0 ≤ J i := neutral_inputs_nonnegative _ _
  have hp : 1 ≤ pool 1 J := by
    unfold pool
    linarith [Finset.sum_nonneg (fun j (_ : j∈Finset.univ) ↦ hJ j)]
  have hpred : |J 1-z| ≤ predictionError P K d G T := by
    have he : J 1=max (receiverPrediction s) 0 := by
      dsimp only [J,neutralInputs,receiverPrediction]
      rw [B.unfed t ht,zero_add]
    have hh := abs_max_sub_max_le_abs (receiverPrediction s) z 0
    rw [max_eq_left hz] at hh
    rw [he]
    exact hh.trans (B.prediction_lead ht hw0)
  have hpool : |pool 1 J-2| ≤ 4*K+(1-D.input (a+t) 0) := by
    have hh := neutral_pool_perturb (D.input (a+t)) s hK
      (fun i ↦ (D.bounds (a+t) i).1)
      (fun i ↦ by
        rw [abs_of_nonneg (hcaps.1 i).1]
        exact (hcaps.1 i).2.trans (by nlinarith [sq_nonneg P.m])) (B.at_weights ht)
    norm_num only [Nat.cast_ofNat] at hh
    have hb := (two_cue_baseline (D.input (a+t)) (D.bounds (a+t) 0).1
      (D.bounds (a+t) 0).2 (B.unfed t ht)).2
    have he : |pool 1 (D.input (a+t))-2|=1-D.input (a+t) 0 := by
      rw [hb,show 1+D.input (a+t) 0-2=-(1-D.input (a+t) 0) by ring,
        abs_neg,abs_of_nonneg hgap]
    have h := (abs_sub_le (pool 1 J) (pool 1 (D.input (a+t))) 2).trans (add_le_add hh (le_of_eq he))
    exact h
  have hh := small_numerator_target (J := J 1) (p := pool 1 J) (z := z) hp hz (sq_nonneg P.m)
  have hm := mul_le_mul hzK hpool (abs_nonneg _) hK
  have he : w*Z0 t/4=z/2 := by dsimp only [z]; ring
  rw [reference_target P D (a+t) ht0,he]
  change |max (J 1/pool 1 J-P.m^2) 0-z/2| ≤ _
  dsimp only [receiverTargetError]
  nlinarith [mul_nonneg hK hgap]

theorem PracticeBounds.receiver_lead {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (hw0 : 0 ≤ mindRelation ((reference P D).state a) 1 0) :
    |mindActivity ((reference P D).state (a+t)) 1-
      mindRelation ((reference P D).state a) 1 0*Z1 t/4| ≤ receiverError P K d G T := by
  let w := mindRelation ((reference P D).state a) 1 0
  have hz : Continuous (fun s : ℝ ↦ w*Z0 s/4) := by unfold Z0; fun_prop
  have hs : |mindActivity ((reference P D).state a) 1-0| ≤ d := by
    rw [sub_zero,abs_of_nonneg ((reference_caps P D a B.a_nonneg).1 1).1]
    exact B.initial_activity 1
  have hh := conv_mixed_error ht.1 B.error_nonnegative.2.1 B.K_bounds.1
    (B.shifted_target_integrable ht 1) (hz.intervalIntegrable 0 t) (B.gap_integrable t ht)
    (fun s _ ↦ sub_nonneg.mpr (D.bounds (a+s) 0).2) hs
    (fun s hs ↦ B.receiver_target_lead ⟨hs.1,hs.2.trans ht.2⟩ hw0) (B.gap t ht)
  rw [reference_activity_restart P D B.a_nonneg ht.1 1]
  have he : (fun s : ℝ ↦ w*Z0 s/4)=(fun s ↦ (w/4)*Z0 s) := by funext; ring
  rw [he,conv_Z0] at hh
  simpa [receiverError,w,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hh

end
end MindFormal.A595Carried.Omission
