import MindFormal.Example.A595Carried.OpponentBounds
import MindFormal.Run.A595Carried.PracticeErrors

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open scoped BigOperators
open OmissionLeading

variable {P : Parameters} {D : Display 3} {a K d b : ℝ}
  (B : OpponentBounds P D a K d b)
include B

theorem OpponentBounds.shifted_target_integrable {t : ℝ} (ht : 0 ≤ t) (i : Fin 3) :
    IntervalIntegrable (fun s ↦ (reference P D).target i (a+s)) volume 0 t := by
  have hi := ((reference P D).target_integrable i (add_nonneg B.a_nonneg ht)).mono_set (by
    rw [uIcc_of_le (le_add_of_nonneg_right ht),uIcc_of_le (add_nonneg B.a_nonneg ht)]
    exact Icc_subset_Icc B.a_nonneg le_rfl)
  simpa only [sub_self,add_sub_cancel_left] using hi.comp_add_left a

theorem OpponentBounds.error_nonnegative :
    0 ≤ opponentPredictionError P K d b ∧ 0 ≤ opponentReceiverError P K d b ∧
      0 ≤ opponentWriteError P K d b := by
  have hm := P.m_pos
  have hk := B.K_bounds.1
  have hd := B.d_nonneg
  have hb := B.b_nonneg
  dsimp [opponentPredictionError,opponentReceiverError,opponentWriteError,opponentRowError]
  constructor
  · positivity
  constructor <;> positivity

theorem OpponentBounds.receiver_target {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hw0 : 0 ≤ mindRelation ((reference P D).state a) 1 0) :
    |(reference P D).target 1 (a+t)-mindRelation ((reference P D).state a) 1 0*Z0 t/4| ≤
      opponentPredictionError P K d b+5*K^2+P.m^2 := by
  let s := (reference P D).state (a+t)
  let w := mindRelation ((reference P D).state a) 1 0
  let z := w*Z0 t/2
  let J := neutralInputs (D.input (a+t)) s
  have hk := B.K_bounds.1
  have hc := reference_caps P D (a+t) (add_nonneg B.a_nonneg ht.1)
  have hZ := (omission_filter_bounds ht.1).1
  have hwK : w ≤ K := (le_abs_self _).trans (B.weights a ⟨le_rfl,by linarith⟩ 1 0)
  have hz : 0 ≤ z := div_nonneg (mul_nonneg hw0 hZ.1) (by norm_num)
  have hzK : z ≤ K := by
    have hh := mul_le_mul_of_nonneg_left hZ.2 hw0
    dsimp only [z]
    nlinarith
  have hJ := neutral_inputs_nonnegative (D.input (a+t)) s
  have hp : 1 ≤ pool 1 J := by
    unfold pool
    linarith [Finset.sum_nonneg (fun j (_ : j∈Finset.univ) ↦ hJ j)]
  have hpred : |J 1-z| ≤ opponentPredictionError P K d b := by
    have he : J 1=max (∑ j,mindRelation s 1 j*mindActivity s j) 0 := by
      dsimp only [J,neutralInputs]
      rw [B.unfed (a+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩ 1 (by decide),zero_add]
    have hh := abs_max_sub_max_le_abs (∑ j,mindRelation s 1 j*mindActivity s j) z 0
    rw [max_eq_left hz] at hh
    rw [he]
    exact hh.trans (B.prediction ht)
  have hpool : |pool 1 J-2| ≤ 9*K := by
    have hh := neutral_pool_perturb (D.input (a+t)) s hk
      (fun i ↦ (D.bounds (a+t) i).1)
      (fun i ↦ by
        rw [abs_of_nonneg (hc.1 i).1]
        exact (hc.1 i).2.trans (by nlinarith [sq_nonneg P.m])) (B.at_weights ht)
    have hu : D.input (a+t)=![1,0,0] := by
      funext i
      fin_cases i
      · exact B.cue (a+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩
      · exact B.unfed (a+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩ 1 (by decide)
      · exact B.unfed (a+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩ 2 (by decide)
    have hbase : pool 1 (D.input (a+t))=2 := by rw [hu]; norm_num [pool,Fin.sum_univ_three]
    norm_num only [hbase,Nat.cast_ofNat] at hh
    exact hh
  have hh := small_numerator_target (J := J 1) (p := pool 1 J) (z := z) hp hz (sq_nonneg P.m)
  have hm := mul_le_mul hzK hpool (abs_nonneg _) hk
  have he : w*Z0 t/4=z/2 := by dsimp only [z]; ring
  rw [reference_target P D (a+t) (add_nonneg B.a_nonneg ht.1),he]
  change |max (J 1/pool 1 J-P.m^2) 0-z/2| ≤ _
  nlinarith [sq_nonneg K]

theorem OpponentBounds.receiver_lead {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hw0 : 0 ≤ mindRelation ((reference P D).state a) 1 0) :
    |mindActivity ((reference P D).state (a+t)) 1-
      mindRelation ((reference P D).state a) 1 0*Z1 t/4| ≤ opponentReceiverError P K d b := by
  let w := mindRelation ((reference P D).state a) 1 0
  have hc : Continuous (fun s : ℝ ↦ w*Z0 s/4) := by unfold Z0; fun_prop
  have hk := B.K_bounds.1
  have hh := conv_uniform_error (d := d) ht.1
    (show 0 ≤ opponentPredictionError P K d b+5*K^2+P.m^2 by
      have he := B.error_nonnegative.1
      positivity)
    (B.shifted_target_integrable ht.1 1) (hc.intervalIntegrable 0 t)
    (by rw [sub_zero,abs_of_nonneg ((reference_caps P D a B.a_nonneg).1 1).1]
        exact B.initial_activity 1 (by decide))
    (fun s hs ↦ B.receiver_target ⟨hs.1,hs.2.trans ht.2⟩ hw0)
  rw [reference_activity_restart P D B.a_nonneg ht.1 1]
  have he : (fun s : ℝ ↦ w*Z0 s/4)=fun s ↦ (w/4)*Z0 s := by funext; ring
  rw [he,conv_Z0] at hh
  simpa only [w,opponentReceiverError,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm,add_assoc] using hh

theorem OpponentBounds.third_activity {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |mindActivity ((reference P D).state (a+t)) 2-
      mindActivity ((reference P D).state a) 2*Real.exp (-t)| ≤ 3*K := by
  have hk := B.K_bounds.1
  have htarget (s : ℝ) (hs : s ∈ Icc 0 t) : |(reference P D).target 2 (a+s)-0| ≤ 3*K := by
    rw [sub_zero,abs_of_nonneg (le_max_right _ _)]
    have hst : a+s ∈ Icc a (a+1) := ⟨by linarith [hs.1],by linarith [hs.2,ht.2]⟩
    have hh := reference_unfed_target P D (by linarith [B.a_nonneg,hs.1]) hk
      (B.weights (a+s) hst) 2 (B.unfed (a+s) hst 2 (by decide))
    simpa only [Nat.cast_ofNat] using hh
  have hh := conv_uniform_error (d := 0)
    (x := mindActivity ((reference P D).state a) 2)
    (xb := mindActivity ((reference P D).state a) 2) ht.1 (by positivity : 0 ≤ 3*K)
    (B.shifted_target_integrable ht.1 2) (intervalIntegrable_const :
      IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 t) (by simp) htarget
  rw [reference_activity_restart P D B.a_nonneg ht.1 2]
  simpa only [conv_const,mul_zero,zero_mul,add_zero,zero_add,mul_comm] using hh

theorem OpponentBounds.third_trace {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |mindTrace ((reference P D).state (a+t)) 2 ()-
      carriedPresence (mindActivity ((reference P D).state a) 2)
        (mindTrace ((reference P D).state a) 2 ()) t| ≤ 3*K := by
  have hk := B.K_bounds.1
  have hc : Continuous (fun s ↦ mindActivity ((reference P D).state (a+s)) 2) :=
    (continuous_apply _).comp ((reference P D).state.continuous.comp
      (continuous_const.add continuous_id))
  have hc' : Continuous (fun s : ℝ ↦ mindActivity ((reference P D).state a) 2*Real.exp (-s)) := by
    fun_prop
  have hh := conv_uniform_error (d := 0)
    (x := mindTrace ((reference P D).state a) 2 ())
    (xb := mindTrace ((reference P D).state a) 2 ()) ht.1 (by positivity : 0 ≤ 3*K)
    (hc.intervalIntegrable 0 t) (hc'.intervalIntegrable 0 t) (by simp)
    (fun s hs ↦ B.third_activity ⟨hs.1,hs.2.trans ht.2⟩)
  rw [reference_trace_restart P D B.a_nonneg ht.1 2]
  simpa only [conv_decay,zero_add] using hh

end
end MindFormal.A595Carried.Omission
