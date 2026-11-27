import MindFormal.Example.A595Carried.OmissionPracticeBasic
import MindFormal.Run.A595Carried.PracticeErrors

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open scoped BigOperators
open OmissionLeading

def targetError (P : Parameters) (K : ℝ) : ℝ := 4*K+P.m^2
def cueError (P : Parameters) (K d G : ℝ) : ℝ := d+targetError P K+G
def traceError (P : Parameters) (K d G : ℝ) : ℝ := d+cueError P K d G
def rowError (P : Parameters) (K d T : ℝ) : ℝ := P.m*(2*d+6*K)*T
def predictionError (P : Parameters) (K d G T : ℝ) : ℝ :=
  rowError P K d T+K*cueError P K d G+K*(d+2*K)
def receiverTargetError (P : Parameters) (K d G T : ℝ) : ℝ :=
  predictionError P K d G T+2*K^2+P.m^2
def receiverError (P : Parameters) (K d G T : ℝ) : ℝ :=
  d+receiverTargetError P K d G T+K*G
def writeError (P : Parameters) (K d G T : ℝ) : ℝ :=
  P.m*(predictionError P K d G T+receiverError P K d G T+
    2*K*traceError P K d G+K*(d+2*K))

/-- Local estimates consumed below. The instance constructs this record
from the zero-start acquisition, blank and finite gap calendar. No success,
signed write, recall event or noisy corridor is a field. -/
structure PracticeBounds (P : Parameters) (D : Display 2) (a T K d G : ℝ) : Prop where
  a_nonneg : 0 ≤ a
  T_nonneg : 0 ≤ T
  K_bounds : K ∈ Icc (0:ℝ) 1
  d_nonneg : 0 ≤ d
  G_nonneg : 0 ≤ G
  weights : ∀ s ∈ Icc a (a+T), ∀ i j,
    |mindRelation ((reference P D).state s) i j| ≤ K
  initial_activity : ∀ i, mindActivity ((reference P D).state a) i ≤ d
  initial_trace : ∀ i, mindTrace ((reference P D).state a) i () ≤ d
  unfed : ∀ s ∈ Icc (0:ℝ) T, D.input (a+s) 1=0
  gap_integrable : ∀ t ∈ Icc (0:ℝ) T,
    IntervalIntegrable (fun s ↦ 1-D.input (a+s) 0) volume 0 t
  gap : ∀ t ∈ Icc (0:ℝ) T, (∫ s in (0:ℝ)..t,1-D.input (a+s) 0) ≤ G

variable {P : Parameters} {D : Display 2} {a T K d G : ℝ}
  (B : PracticeBounds P D a T K d G)
include B

theorem PracticeBounds.shifted_target_integrable {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (i : Fin 2) :
    IntervalIntegrable (fun s ↦ (reference P D).target i (a+s)) volume 0 t := by
  have hi := ((reference P D).target_integrable i (add_nonneg B.a_nonneg ht.1)).mono_set (by
    rw [uIcc_of_le (le_add_of_nonneg_right ht.1),
      uIcc_of_le (add_nonneg B.a_nonneg ht.1)]
    exact Icc_subset_Icc B.a_nonneg le_rfl)
  simpa only [sub_self,add_sub_cancel_left] using hi.comp_add_left a

theorem PracticeBounds.cue_activity {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    |mindActivity ((reference P D).state (a+t)) 0-Z0 t/2| ≤ cueError P K d G := by
  have hK := B.K_bounds.1
  have hE : 0 ≤ targetError P K := by unfold targetError; positivity
  have hstart : |mindActivity ((reference P D).state a) 0-0| ≤ d := by
    rw [sub_zero,abs_of_nonneg ((reference_caps P D a B.a_nonneg).1 0).1]
    exact B.initial_activity 0
  have herr (s : ℝ) (hs : s ∈ Icc 0 t) :
      |(reference P D).target 0 (a+s)-(1/2)| ≤
        targetError P K+1*(1-D.input (a+s) 0) := by
    have hsp : a+s ∈ Icc a (a+T) := ⟨by linarith [hs.1],by linarith [hs.2,ht.2]⟩
    have hh := reference_target_perturb P D (by linarith [B.a_nonneg,hs.1]) hK
      (B.weights (a+s) hsp) 0
    have hb := (two_cue_baseline (D.input (a+s)) (D.bounds (a+s) 0).1
      (D.bounds (a+s) 0).2 (B.unfed s ⟨hs.1,hs.2.trans ht.2⟩)).1
    norm_num only [Nat.cast_ofNat] at hh
    have h := (abs_sub_le ((reference P D).target 0 (a+s))
      (normalizedTarget 1 0 (D.input (a+s)) 0) (1/2)).trans (add_le_add hh hb)
    simpa only [targetError,one_mul] using h
  have hh := conv_mixed_error ht.1 hE (by norm_num : (0:ℝ)≤1)
    (B.shifted_target_integrable ht 0) intervalIntegrable_const (B.gap_integrable t ht)
    (fun s _ ↦ sub_nonneg.mpr (D.bounds (a+s) 0).2) hstart herr (B.gap t ht)
  rw [reference_activity_restart P D B.a_nonneg ht.1 0]
  simpa [conv_const,cueError,div_eq_mul_inv,mul_comm] using hh

theorem PracticeBounds.cue_trace {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    |mindTrace ((reference P D).state (a+t)) 0 ()-Z1 t/2| ≤ traceError P K d G := by
  have hK := B.K_bounds.1
  have hE : 0 ≤ cueError P K d G := by
    unfold cueError targetError
    exact add_nonneg (add_nonneg B.d_nonneg (by positivity)) B.G_nonneg
  have hx : Continuous (fun s ↦ mindActivity ((reference P D).state (a+s)) 0) := by
    exact (continuous_apply _).comp
      ((reference P D).state.continuous.comp (continuous_const.add continuous_id))
  have hz : Continuous (fun s : ℝ ↦ Z0 s/2) := by unfold Z0; fun_prop
  have hs : |mindTrace ((reference P D).state a) 0 ()-0| ≤ d := by
    rw [sub_zero,abs_of_nonneg ((reference_caps P D a B.a_nonneg).2 0).1]
    exact B.initial_trace 0
  have hh := conv_uniform_error ht.1 hE (hx.intervalIntegrable 0 t)
    (hz.intervalIntegrable 0 t) hs (fun s hst ↦ B.cue_activity ⟨hst.1,hst.2.trans ht.2⟩)
  rw [reference_trace_restart P D B.a_nonneg ht.1 0]
  have he : (fun s : ℝ ↦ Z0 s/2)=(fun s ↦ (1/2)*Z0 s) := by funext; ring
  rw [he,conv_Z0] at hh
  simpa [traceError,div_eq_mul_inv,mul_comm] using hh

theorem PracticeBounds.receiver_activity {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    mindActivity ((reference P D).state (a+t)) 1 ≤ d+2*K := by
  have h := reference_unfed_activity P D B.a_nonneg ht.1 B.K_bounds.1 B.d_nonneg 1
    (B.initial_activity 1)
    (fun s hs ↦ by
      have hz : s-a ∈ Icc (0:ℝ) T := ⟨by linarith [hs.1],by linarith [hs.2,ht.2]⟩
      simpa only [add_sub_cancel] using B.unfed (s-a) hz)
    (fun s hs ↦ B.weights s ⟨hs.1,by linarith [hs.2,ht.2]⟩)
  simpa only [Nat.cast_ofNat] using h

theorem PracticeBounds.row_increment {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (j : Fin 2) :
    |mindRelation ((reference P D).state (a+t)) 1 j-
      mindRelation ((reference P D).state a) 1 j| ≤ rowError P K d T := by
  have h := reference_unfed_increment P D B.a_nonneg ht.1 B.K_bounds B.d_nonneg 1 j
    (B.initial_activity 1)
    (fun s hs ↦ by
      have hz : s-a ∈ Icc (0:ℝ) T := ⟨by linarith [hs.1],by linarith [hs.2,ht.2]⟩
      simpa only [add_sub_cancel] using B.unfed (s-a) hz)
    (fun s hs ↦ B.weights s ⟨hs.1,by linarith [hs.2,ht.2]⟩)
  norm_num only [Nat.cast_ofNat] at h
  have hK := B.K_bounds.1
  have hm := P.m_pos
  have hd := B.d_nonneg
  have hh := mul_le_mul_of_nonneg_left ht.2
    (show 0 ≤ P.m*(2*d+6*K) by positivity)
  dsimp only [rowError]
  nlinarith

end
end MindFormal.A595Carried.Omission
