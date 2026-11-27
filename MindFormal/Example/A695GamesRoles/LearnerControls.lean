import MindFormal.Example.A695GamesRoles.LearnerReceipts
import MindFormal.Tools.A695GamesRoles.RetainedCalendar

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory RetainedCalendar
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def gate (s : Set ℝ) (t : ℝ) : ℝ := s.indicator (fun _ ↦ 1) t

theorem gate_bounds (s : Set ℝ) (t : ℝ) : gate s t ∈ Icc (0:ℝ) 1 := by
  by_cases ht : t∈s <;> simp [gate,ht]

theorem gate_measurable {s : Set ℝ} (hs : MeasurableSet s) : Measurable (gate s) :=
  measurable_const.indicator hs

private theorem gated_sum_bounds {J : Type*} [Fintype J]
    (s : J → Set ℝ) (t : ℝ) {f : J → ℝ} {b : ℝ}
    (hf : ∀ j, f j ∈ Icc (0 : ℝ) b) :
    (∑ j,gate (s j) t*f j) ∈ Icc (0 : ℝ) (Fintype.card J*b) := by
  constructor
  · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (gate_bounds _ _).1 (hf j).1
  · calc
      _ ≤ ∑ _j : J,b := Finset.sum_le_sum fun j _ ↦
        (mul_le_mul (gate_bounds _ _).2 (hf j).2 (hf j).1 (by norm_num)).trans (by simp)
      _ = _ := by simp

def offers (epsilon t : ℝ) (a : Fin 2) (i : Fin 7) : ℝ :=
  if a=0 then (if i=0 ∨ i=1 then 20+1/250000000 else if i=4 then 100 else 0)
  else if i=0 then 10*((∑ j : Fin 4,gate (offered epsilon epsilon j.val 0) t)+
    ∑ j : Fin 3,gate (offered epsilon epsilon j.val 2) t)
  else if i=1 then 10*((∑ j : Fin 4,gate (offered epsilon epsilon j.val 0) t)+
    ∑ j : Fin 3,gate (offered epsilon epsilon j.val 4) t) else 0

/-- Every free and training receipt is included. At a free cut the world
reads both actual commitments for that encounter. At a training cut it
reads the two actual own-action exposure commitments with equal weights. -/
def receipts (epsilon t : ℝ) (h : RawHist) (c : Fin 3) : ℝ :=
  (∑ j : Fin 4,gate (freeReceipt epsilon epsilon j.val) t*freePay h j.val c)+
    ∑ j : Fin 3,gate (trainingReceipt epsilon j.val) t*pairPay h j.val c

theorem receipts_bounds (epsilon t : ℝ) (h : RawHist) (c : Fin 3) :
    receipts epsilon t h c ∈ Icc (0:ℝ) 28 := by
  have hF := gated_sum_bounds (fun j : Fin 4 ↦ freeReceipt epsilon epsilon j.val) t
    (fun j ↦ freePay_bounds h j.val c)
  have hT := gated_sum_bounds (fun j : Fin 3 ↦ trainingReceipt epsilon j.val) t
    (fun j ↦ pairPay_bounds h j.val c)
  norm_num only [Fintype.card_fin,Nat.cast_ofNat] at hF hT
  constructor <;> dsimp [receipts] <;> linarith [hF.1,hF.2,hT.1,hT.2]

theorem offers_bounds (epsilon t : ℝ) (a : Fin 2) (i : Fin 7) :
    offers epsilon t a i ∈ Icc (0:ℝ) 100 := by
  have hh (k : ℝ) (n : ℕ) :
      (∑ j : Fin n,gate (offered epsilon epsilon j.val k) t) ∈ Icc (0:ℝ) n := by
    simpa only [mul_one,Fintype.card_fin] using gated_sum_bounds
      (fun j : Fin n ↦ offered epsilon epsilon j.val k) t
      (fun _ ↦ by norm_num : ∀ _j : Fin n,(1:ℝ)∈Icc (0:ℝ) 1)
  have h0 := hh 0 4
  have h2 := hh 2 3
  have h4 := hh 4 3
  norm_num only [Nat.cast_ofNat] at h0 h2 h4
  unfold offers
  split_ifs <;> constructor <;> linarith [h0.1,h0.2,h2.1,h2.2,h4.1,h4.2]

theorem offers_primary (epsilon t : ℝ) (a : Fin 2) :
    offers epsilon t a 5=0 ∧ offers epsilon t a 6=0 := by
  by_cases ha : a=0 <;> norm_num [offers,ha]

theorem offers_measurable (epsilon : ℝ) : Measurable (offers epsilon) := by
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro i
  unfold offers
  split_ifs
  all_goals first
    | exact measurable_const
    | exact ((Finset.measurable_sum _ fun _ _ ↦ gate_measurable measurableSet_Icc).add
        (Finset.measurable_sum _ fun _ _ ↦ gate_measurable measurableSet_Icc)).const_mul 10

theorem receipts_measurable (epsilon : ℝ) (c : Fin 3) :
    Measurable (fun p : ℝ×RawHist ↦ receipts epsilon p.1 p.2 c) := by
  exact (Finset.measurable_sum _ fun j _ ↦
    ((gate_measurable measurableSet_Ioc).comp measurable_fst).mul
      ((freePay_measurable j.val c).comp measurable_snd)).add
    (Finset.measurable_sum _ fun j _ ↦
      ((gate_measurable measurableSet_Ioc).comp measurable_fst).mul
        ((pairPay_measurable j.val c).comp measurable_snd))

end
end MindFormal.A695GamesRoles.Learner
