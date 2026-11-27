import MindFormal.Example.A595Carried.OmissionPracticeBasic
import MindFormal.Tools.A595Carried.OmissionOpponent

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open scoped BigOperators
open OmissionLeading

def opponentRowError (P : Parameters) (K d : ℝ) : ℝ := P.m*(2*d+9*K)
def opponentPredictionError (P : Parameters) (K d b : ℝ) : ℝ :=
  2*opponentRowError P K d+K*(d+9*K+P.m^2)+K*(d+3*K)+b
def opponentReceiverError (P : Parameters) (K d b : ℝ) : ℝ :=
  d+opponentPredictionError P K d b+5*K^2+P.m^2
def opponentWriteError (P : Parameters) (K d b : ℝ) : ℝ :=
  P.m*(opponentPredictionError P K d b+opponentReceiverError P K d b+6*K^2+K*(d+3*K))

structure OpponentBounds (P : Parameters) (D : Display 3) (a K d b : ℝ) : Prop where
  a_nonneg : 0 ≤ a
  K_bounds : K ∈ Icc (0 : ℝ) 1
  d_nonneg : 0 ≤ d
  b_nonneg : 0 ≤ b
  weights : ∀ t ∈ Icc a (a+1), ∀ i j,
    |mindRelation ((reference P D).state t) i j| ≤ K
  cue : ∀ t ∈ Icc a (a+1), D.input t 0=1
  unfed : ∀ t ∈ Icc a (a+1), ∀ i, i ≠ 0 → D.input t i=0
  initial_activity : ∀ i, i ≠ 2 → mindActivity ((reference P D).state a) i ≤ d
  initial_column : |mindRelation ((reference P D).state a) 1 2| ≤ b

variable {P : Parameters} {D : Display 3} {a K d b : ℝ}
  (B : OpponentBounds P D a K d b)
include B

theorem OpponentBounds.at_weights {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ i j, |mindRelation ((reference P D).state (a+t)) i j| ≤ K :=
  B.weights (a+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem OpponentBounds.cue_activity {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |mindActivity ((reference P D).state (a+t)) 0-Z0 t/2| ≤ d+9*K+P.m^2 := by
  have hk := B.K_bounds.1
  have hi₀ := ((reference P D).target_integrable 0 (add_nonneg B.a_nonneg ht.1)).mono_set (by
    rw [uIcc_of_le (le_add_of_nonneg_right ht.1),uIcc_of_le (add_nonneg B.a_nonneg ht.1)]
    exact Icc_subset_Icc B.a_nonneg le_rfl)
  have hi : IntervalIntegrable (fun s ↦ (reference P D).target 0 (a+s)) volume 0 t := by
    simpa only [sub_self,add_sub_cancel_left] using hi₀.comp_add_left a
  have htarget (s : ℝ) (hs : s ∈ Icc 0 t) :
      |(reference P D).target 0 (a+s)-(1 : ℝ)/2| ≤ 9*K+P.m^2 := by
    have hst : a+s ∈ Icc a (a+1) := ⟨by linarith [hs.1],by linarith [hs.2,ht.2]⟩
    have hh := reference_target_perturb P D (by linarith [B.a_nonneg,hs.1]) B.K_bounds.1
      (B.weights (a+s) hst) 0
    have hu : D.input (a+s)=![1,0,0] := by
      funext i
      fin_cases i
      · exact B.cue (a+s) hst
      · exact B.unfed (a+s) hst 1 (by decide)
      · exact B.unfed (a+s) hst 2 (by decide)
    norm_num [hu,normalizedTarget,pool,Fin.sum_univ_three] at hh
    exact hh
  have hh := conv_uniform_error (d := d) ht.1 (by positivity : 0 ≤ 9*K+P.m^2) hi
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)/2) volume 0 t)
    (by rw [sub_zero,abs_of_nonneg ((reference_caps P D a B.a_nonneg).1 0).1]
        exact B.initial_activity 0 (by decide)) htarget
  rw [reference_activity_restart P D B.a_nonneg ht.1 0]
  simpa only [conv_const,mul_zero,zero_mul,zero_add,one_mul,div_eq_mul_inv,mul_comm,add_assoc] using hh

theorem OpponentBounds.receiver_activity {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mindActivity ((reference P D).state (a+t)) 1 ≤ d+3*K := by
  have h := reference_unfed_activity P D B.a_nonneg ht.1 B.K_bounds.1 B.d_nonneg 1
    (B.initial_activity 1 (by decide))
    (fun s hs ↦ B.unfed s ⟨hs.1,by linarith [hs.2,ht.2]⟩ 1 (by decide))
    (fun s hs ↦ B.weights s ⟨hs.1,by linarith [hs.2,ht.2]⟩)
  simpa only [Nat.cast_ofNat] using h

theorem OpponentBounds.row_increment {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (j : Fin 3) :
    |mindRelation ((reference P D).state (a+t)) 1 j-
      mindRelation ((reference P D).state a) 1 j| ≤ opponentRowError P K d := by
  have h := reference_unfed_increment P D B.a_nonneg ht.1 B.K_bounds B.d_nonneg 1 j
    (B.initial_activity 1 (by decide))
    (fun s hs ↦ B.unfed s ⟨hs.1,by linarith [hs.2,ht.2]⟩ 1 (by decide))
    (fun s hs ↦ B.weights s ⟨hs.1,by linarith [hs.2,ht.2]⟩)
  have hrow : 0 ≤ opponentRowError P K d := by
    unfold opponentRowError
    have hm := P.m_pos
    have hd := B.d_nonneg
    have hk := B.K_bounds.1
    positivity
  norm_num only [Nat.cast_ofNat] at h
  exact h.trans (by change opponentRowError P K d*t ≤ _; nlinarith [ht.2])

theorem OpponentBounds.column {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |mindRelation ((reference P D).state (a+t)) 1 2| ≤ b+opponentRowError P K d := by
  have h := abs_sub_le (mindRelation ((reference P D).state (a+t)) 1 2)
    (mindRelation ((reference P D).state a) 1 2) 0
  simp only [sub_zero] at h
  exact h.trans ((add_le_add (B.row_increment ht 2) B.initial_column).trans_eq (by ring))

theorem OpponentBounds.prediction {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |(∑ j, mindRelation ((reference P D).state (a+t)) 1 j*
      mindActivity ((reference P D).state (a+t)) j)-
      mindRelation ((reference P D).state a) 1 0*Z0 t/2| ≤ opponentPredictionError P K d b := by
  let s := (reference P D).state (a+t)
  let w := mindRelation ((reference P D).state a) 1 0
  have hc := reference_caps P D (a+t) (add_nonneg B.a_nonneg ht.1)
  have hx (i : Fin 3) : mindActivity s i ∈ Icc (0 : ℝ) 1 :=
    ⟨(hc.1 i).1,(hc.1 i).2.trans (by nlinarith [sq_nonneg P.m])⟩
  have hw : |w| ≤ K := B.weights a ⟨le_rfl,by linarith⟩ 1 0
  have hrow0 : 0 ≤ opponentRowError P K d := by
    unfold opponentRowError
    have hm := P.m_pos
    have hd := B.d_nonneg
    have hk := B.K_bounds.1
    positivity
  have hrow : |(mindRelation s 1 0-w)*mindActivity s 0| ≤ opponentRowError P K d := by
    rw [abs_mul,abs_of_nonneg (hx 0).1]
    simpa only [mul_one] using mul_le_mul (B.row_increment ht 0) (hx 0).2 (hx 0).1 hrow0
  have hcue : |w*(mindActivity s 0-Z0 t/2)| ≤ K*(d+9*K+P.m^2) := by
    rw [abs_mul]
    exact mul_le_mul hw (B.cue_activity ht) (abs_nonneg _) B.K_bounds.1
  have hself : |mindRelation s 1 1*mindActivity s 1| ≤ K*(d+3*K) := by
    rw [abs_mul,abs_of_nonneg (hx 1).1]
    exact mul_le_mul (B.at_weights ht 1 1) (B.receiver_activity ht) (hx 1).1 B.K_bounds.1
  have hthird : |mindRelation s 1 2*mindActivity s 2| ≤ b+opponentRowError P K d := by
    rw [abs_mul,abs_of_nonneg (hx 2).1]
    simpa only [mul_one] using mul_le_mul (B.column ht) (hx 2).2 (hx 2).1
      (add_nonneg B.b_nonneg hrow0)
  have he : (∑ j, mindRelation s 1 j*mindActivity s j)-w*Z0 t/2=
      (mindRelation s 1 0-w)*mindActivity s 0+w*(mindActivity s 0-Z0 t/2)+
        mindRelation s 1 1*mindActivity s 1+mindRelation s 1 2*mindActivity s 2 := by
    rw [Fin.sum_univ_three]
    ring
  change |(∑ j, mindRelation s 1 j*mindActivity s j)-w*Z0 t/2| ≤ _
  rw [he]
  have hh := (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hrow hcue)) hself)) hthird)
  exact hh.trans_eq (by dsimp only [opponentPredictionError]; ring)

end
end MindFormal.A595Carried.Omission
