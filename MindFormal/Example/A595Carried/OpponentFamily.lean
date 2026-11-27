import MindFormal.Example.A595Carried.OpponentCalendar
import MindFormal.Example.A595Carried.OmissionPrimeEnd

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
open OmissionScale OmissionLeading

def opponentAcquisition : ℝ := acquisitionConstant (1/2)

theorem opponentAcquisition_pos : 0 < opponentAcquisition := by
  exact mul_pos (by norm_num : (0 : ℝ) < 1-1/2) integral_Z1_pos

structure OpponentFamily where
  R : ℝ
  choice : OpponentChoice opponentAcquisition R

theorem exists_opponent_family : Nonempty OpponentFamily := by
  obtain ⟨R,hR⟩ := exists_opponent_choice opponentAcquisition_pos
  exact ⟨R,hR⟩

namespace OpponentFamily
variable (F : OpponentFamily)

def parameters : Parameters :=
  ⟨gain F.R,1/2,1,gain_pos F.R,F.choice.gain_small,by norm_num,by norm_num,by norm_num⟩
def display : Display 3 := opponentDisplay F.R
def H : ℝ≥0 := ⟨horizon 2 F.R,by dsimp [horizon]; linarith [F.choice.R_pos]⟩
def K : ℝ := relation 2 F.R
def blankEnd : ℝ := 1+4*F.R
def cueStart : ℝ := 2+4*F.R

theorem H_pos : 0 < F.H := by change 0 < 1+4*F.R+2; linarith [F.choice.R_pos]
theorem K_pos : 0 < F.K := by
  unfold K relation
  exact mul_pos (mul_pos (by norm_num) (gain_pos _)) F.H_pos

theorem small : 9*F.K+F.parameters.m^2 ≤ 1/12 := F.choice.target_small.le

theorem K_small : 4*F.K ≤ 1 := by
  have h := F.small
  nlinarith [sq_nonneg F.parameters.m]

theorem weights {t : ℝ} (ht : t ∈ Icc (0 : ℝ) F.H) (i j : Fin 3) :
    |mindRelation ((reference F.parameters F.display).state t) i j| ≤ F.K := by
  have hsmall : (3+1)*(4*F.parameters.m*F.H) ≤ 1 := by
    norm_num only
    change 4*F.K ≤ 1
    exact F.K_small
  have h := reference_relation_cap F.parameters F.display F.H F.H_pos hsmall t ht i j
  exact h.le

theorem enclosure {t : ℝ} (ht : t ∈ Icc (0 : ℝ) F.H) :
    ‖(reference F.parameters F.display).state t‖ ≤ 1 := by
  apply reference_norm F.parameters F.display ht.1
  intro i j
  exact (F.weights ht i j).trans (by linarith [F.K_small,F.K_pos])

theorem times : 0 ≤ F.blankEnd ∧ F.blankEnd+1=F.cueStart ∧
    F.cueStart+1=(F.H : ℝ) := by
  change 0 ≤ 1+4*F.R ∧ (1+4*F.R)+1=2+4*F.R ∧ (2+4*F.R)+1=1+4*F.R+2
  constructor
  · linarith [F.choice.R_pos]
  constructor <;> ring

theorem before_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) F.blankEnd) :
    Unfed.part 2 ((reference F.parameters F.display).state t)=0 := by
  apply Unfed.reference_zero F.parameters F.display ⟨F.blankEnd,F.times.1⟩ 2
    (fun s hs ↦ opponent_unfed_before hs) (fun s hs ↦ by
      change s ∈ Icc (0 : ℝ) F.blankEnd at hs
      exact F.enclosure ⟨hs.1,by have he := F.times.2; linarith [hs.2,he.1,he.2]⟩) t ht

theorem column_zero (i : Fin 3) :
    mindRelation ((reference F.parameters F.display).state F.blankEnd) i 2=0 := by
  have h := congrFun (F.before_zero ⟨F.times.1,le_rfl⟩) (.inl (i,2))
  simpa [Unfed.part_apply,Unfed.selected,mindRelation] using h

theorem blank_bounds (i : Fin 3) :
    mindActivity ((reference F.parameters F.display).state F.blankEnd) i ≤ tail F.R ∧
      mindTrace ((reference F.parameters F.display).state F.blankEnd) i () ≤ tail F.R := by
  have hK := F.K_pos.le
  have hh := reference_blank_tail F.parameters F.display (a := 1) (t := 4*F.R)
    (by norm_num) (by linarith [F.choice.R_pos]) hK
    (by norm_num only [Nat.cast_ofNat]; nlinarith [F.small,sq_nonneg F.parameters.m])
    (fun s hs ↦ opponent_blank F.choice.R_pos hs)
    (fun s hs ↦ F.weights ⟨by linarith [hs.1],by
      change s ≤ 1+4*F.R+2
      linarith [hs.2]⟩) i
  have he : Real.exp (-(3/4)*(4*F.R))=(gain F.R)^3 := by
    dsimp only [gain]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he] at hh
  change mindActivity ((reference F.parameters F.display).state F.blankEnd) i ≤ _ ∧
    mindTrace ((reference F.parameters F.display).state F.blankEnd) i () ≤ _ at hh
  refine ⟨?_,hh.2⟩
  exact hh.1.trans (by unfold tail; nlinarith [F.choice.R_pos,pow_pos (gain_pos F.R) 3])

theorem prime_initial : ‖Prime.part ((reference F.parameters F.display).state F.blankEnd)‖ ≤ tail F.R := by
  have ht : 0 ≤ tail F.R := by unfold tail; have hm := gain_pos F.R; have hR := F.choice.R_pos; positivity
  apply (pi_norm_le_iff_of_nonneg ht).mpr
  intro c
  rw [Real.norm_eq_abs,Prime.part_apply]
  rcases c with ⟨i,j⟩ | (i | (iba | il))
  · by_cases hi : i=2
    · simp [Prime.selected,hi,ht]
    · by_cases hj : j=2
      · subst j
        simp only [Prime.selected,hi,ne_eq,not_false_eq_true,and_self,decide_true,ite_true]
        change |mindRelation ((reference F.parameters F.display).state F.blankEnd) i 2| ≤ _
        rw [F.column_zero,abs_zero]
        exact ht
      · simp [Prime.selected,hi,hj,ht]
  · by_cases hi : i=2
    · simp [Prime.selected,hi,ht]
    · have hx := (F.blank_bounds i).1
      have hx0 := ((reference_caps F.parameters F.display F.blankEnd F.times.1).1 i).1
      have hxabs : |mindActivity ((reference F.parameters F.display).state F.blankEnd) i| ≤ tail F.R := by
        rw [abs_of_nonneg hx0]
        exact hx
      simpa [Prime.selected,hi,mindActivity] using hxabs
  · simp [Prime.selected,ht]
  · simp [Prime.selected,ht]

theorem acquired {t : ℝ} (ht : t ∈ Icc (1 : ℝ) F.H) (i j : Fin 3)
    (hi : i ≠ 2) (hj : j ≠ 2) :
    F.parameters.m*opponentAcquisition/2 <
      mindRelation ((reference F.parameters F.display).state t) i j := by
  have h := acquisition_relation_lower F.parameters F.display ht.1 F.K_pos.le
    (by norm_num only; exact F.small)
    (fun s hs ↦ F.weights ⟨hs.1,hs.2.trans ht.2⟩) i j
    (by
      intro s hs
      rw [show F.display.input s=![1,1,0] from opponent_training F.R hs]
      fin_cases i <;> simp_all)
    (by
      intro s hs
      rw [show F.display.input s=![1,1,0] from opponent_training F.R hs]
      fin_cases j <;> simp_all [normalizedTarget,pool,Fin.sum_univ_three] <;> norm_num)
  have hm := F.parameters.m_pos
  have hk := F.K_pos
  have hcost := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ F.parameters.m*4*F.K by positivity)
  have hsmall := mul_lt_mul_of_pos_left F.choice.acquired_small hm
  change F.parameters.m*(4*F.K*(F.H : ℝ)) < F.parameters.m*(opponentAcquisition/2) at hsmall
  norm_num only [Nat.cast_ofNat] at h
  change F.parameters.m*opponentAcquisition-F.parameters.m*4*F.K*t ≤ _ at h
  nlinarith

end OpponentFamily
end
end MindFormal.A595Carried.Omission
