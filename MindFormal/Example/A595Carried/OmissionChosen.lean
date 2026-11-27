import MindFormal.Example.A595Carried.OmissionCalendarBounds
import MindFormal.Tools.A595Carried.OmissionChoice

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open OmissionLeading

def uniformAcquisition : ℝ := (1/10)*(∫ s in (0 : ℝ)..1,Z1 s/4)

theorem uniformAcquisition_pos : 0<uniformAcquisition := by
  unfold uniformAcquisition
  exact mul_pos (by norm_num) integral_Z1_pos

def selectedCalendar (N : ℕ) (hN : 0 < N) (R : ℝ)
    (S : OmissionScale.SmallChoice N uniformAcquisition c R) : Calendar where
  N := N
  R := R
  γ := (OmissionScale.gain R)^2
  N_pos := hN
  R_pos := S.R_pos
  γ_pos := sq_pos_of_pos (OmissionScale.gain_pos R)
  γ_lt_one := by nlinarith [S.m_lt_one,OmissionScale.gain_pos R]

def selectedParameters (R β α : ℝ) (hm : OmissionScale.gain R < 1)
    (hβ : β ∈ Icc (1 / 2 : ℝ) (9 / 10)) (hα : 0 ≤ α) : Parameters where
  m := OmissionScale.gain R
  β := β
  α := α
  m_pos := OmissionScale.gain_pos R
  m_lt_one := hm
  β_pos := by linarith [hβ.1]
  β_lt_one := by linarith [hβ.2]
  α_nonneg := hα

variable {N : ℕ} (hN : 0 < N) {c R β α : ℝ}
  (S : OmissionScale.SmallChoice N uniformAcquisition c R)
  (hβ : β ∈ Icc (1 / 2 : ℝ) (9 / 10)) (hα : 0 ≤ α)

local notation "C" => selectedCalendar N hN R S
local notation "P" => selectedParameters R β α S.m_lt_one hβ hα

theorem selected_tail : (C).d=OmissionScale.tail R := by
  have he : Real.exp (-3*R)=(OmissionScale.gain R)^3 := by
    unfold OmissionScale.gain
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  dsimp only [Calendar.d,selectedCalendar,OmissionScale.tail]
  rw [he]

theorem selected_practice_bounds :
    PracticeBounds P (C).display (C).enter (C).duration ((C).K P) (C).d ((C).N*(C).γ) := by
  apply (C).practice_bounds P
  · change 3*OmissionScale.relation (11*N) R ≤ 1
    linarith [S.K_small]
  · change 2*OmissionScale.relation (11*N) R ≤ 1/4
    linarith [S.K_small]

theorem selected_baseline {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (j : Fin 2) :
    (1 : ℝ)/3 ≤ normalizedTarget 1 0 ((C).display.input s) j := by
  have hi : (C).display.input s=fun _ ↦ 1 := funext ((C).training hs)
  rw [hi]
  norm_num [normalizedTarget,pool,Fin.sum_univ_succ]

theorem selected_positive {t : ℝ} (ht : t ∈ Icc 1 (C).ceiling) (i j : Fin 2) :
    (P).m*uniformAcquisition/2 < mindRelation ((reference P (C).display).state t) i j := by
  have hsmall : 3*(C).K P ≤ 1 := by
    change 3*OmissionScale.relation (11*N) R ≤ 1
    linarith [S.K_small]
  have hK := (C).K_pos P
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have hw := acquisition_relation_lower P (C).display ht.1 hK.le
    (by
      change 2^2*OmissionScale.relation (11*N) R+(OmissionScale.gain R)^2 ≤ 1/12
      norm_num only [Nat.cast_ofNat]
      linarith [S.target_small])
    (fun s hs ↦ (C).weights P hsmall s ⟨hs.1,hs.2.trans ht.2⟩) i j
    (fun _ hs ↦ (C).training hs i) (fun _ hs ↦ selected_baseline hN S hs j)
  have hκ : uniformAcquisition ≤ acquisitionConstant (P).β := by
    have hp := integral_Z1_pos
    dsimp only [uniformAcquisition,acquisitionConstant,selectedParameters]
    nlinarith [hβ.2]
  have hκm := mul_le_mul_of_nonneg_left hκ (P).m_pos.le
  have hl : 3*(C).K P*(C).ceiling < uniformAcquisition/2 := S.loss_small
  have hlt := mul_le_mul_of_nonneg_left ht.2
    (show 0 ≤ 3*(C).K P by positivity)
  have hlm := mul_lt_mul_of_pos_left hl (P).m_pos
  norm_num only [Nat.cast_ofNat] at hw
  have hltm := mul_le_mul_of_nonneg_left hlt (P).m_pos.le
  nlinarith

theorem selected_read_error :
    receiverError P ((C).K P) (C).d ((C).N*(C).γ) (C).duration < (P).m*uniformAcquisition/64 := by
  have B := selected_practice_bounds hN S hβ hα
  have hm := (P).m_pos
  have hd := B.d_nonneg
  have hK := B.K_bounds.1
  have hmono : OmissionScale.readPoly (P).m ((C).K P) (C).d ((C).N*(C).γ) (C).duration ≤
      OmissionScale.readPoly (P).m ((C).K P) (C).d ((C).N*(C).γ) (11*N) := by
    have htime : (C).duration ≤ 11*(N : ℝ) := (C).duration_le
    have hh := mul_le_mul_of_nonneg_left htime
      (show 0 ≤ (P).m*(2*(C).d+6*(C).K P) by positivity)
    dsimp only [OmissionScale.readPoly]
    linarith
  have hs := (div_lt_iff₀ hm).mp S.read_small
  rw [(error_polynomials P ((C).K P) (C).d ((C).N*(C).γ) (C).duration).2]
  apply hmono.trans_lt
  change OmissionScale.readPoly (OmissionScale.gain R) (OmissionScale.relation (11*N) R)
    (C).d (OmissionScale.gap N R) (11*N) < _
  rw [selected_tail hN S]
  simpa only [selectedParameters,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hs

theorem selected_write_error :
    writeError P ((C).K P) (C).d ((C).N*(C).γ) (C).duration <
      (P).m^2*(uniformAcquisition*c/(64*(11*N))) := by
  have B := selected_practice_bounds hN S hβ hα
  have hm := (P).m_pos
  have hd := B.d_nonneg
  have hK := B.K_bounds.1
  have hmono : OmissionScale.writePoly (P).m ((C).K P) (C).d ((C).N*(C).γ) (C).duration ≤
      OmissionScale.writePoly (P).m ((C).K P) (C).d ((C).N*(C).γ) (11*N) := by
    have htime : (C).duration ≤ 11*(N : ℝ) := (C).duration_le
    have hh := mul_le_mul_of_nonneg_left htime
      (show 0 ≤ (P).m*(2*(P).m*(2*(C).d+6*(C).K P)) by positivity)
    dsimp only [OmissionScale.writePoly]
    nlinarith
  have hs := (div_lt_iff₀ (sq_pos_of_pos hm)).mp S.write_small
  rw [(error_polynomials P ((C).K P) (C).d ((C).N*(C).γ) (C).duration).1]
  apply hmono.trans_lt
  change OmissionScale.writePoly (OmissionScale.gain R) (OmissionScale.relation (11*N) R)
    (C).d (OmissionScale.gap N R) (11*N) < _
  rw [selected_tail hN S]
  simpa only [selectedParameters,mul_comm] using hs

end
end MindFormal.A595Carried.Omission
