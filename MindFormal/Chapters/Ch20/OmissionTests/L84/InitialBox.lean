import MindFormal.Chapters.Ch20.OmissionTests.L84.PrimitiveFields
import MindFormal.Chapters.Ch20.OmissionTests.L84.InstructionQuench

set_option linter.style.header false

/-! Complete finite II/III budgets on the initial instruction window.
The bounds apply to every physical state in the box and every binary
native focus, rather than to a frozen or prescribed activity trajectory. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

def omissionStart : MindState (Fin 6) 1 Unit Unit :=
  exposureState exposureLevel 10000 exposureLevel 4000

theorem omission_start_relation (i j : Fin 6) :
    |mindRelation omissionStart i j| ≤ 10000 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [omissionStart,mindRelation,exposureState,exposureLevel]

theorem omission_start_value (i : Fin 6) (b : Fin 1) (a : Unit) :
    mindValue omissionStart i b a = 0 := rfl

theorem initial_box_rows (s : MindState (Fin 6) 1 Unit Unit)
    (hs : InCorridorBox omissionStart 2 2 1 1 s) :
    (∀ i j, |mindRelation s i j| ≤ 10001) ∧
    (∑ j, mindActivity s j ≤ 12) ∧
    (∀ i b a, |mindValue s i b a| ≤ 1) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    have h := hs.2.2.1 i j
    have hb := omission_start_relation i j
    have ht := abs_add_le (mindRelation s i j-mindRelation omissionStart i j)
      (mindRelation omissionStart i j)
    rw [sub_add_cancel] at ht
    linarith
  · calc
      _ ≤ ∑ _ : Fin 6, (2 : ℝ) := Finset.sum_le_sum (fun j _ ↦ (hs.1 j).2)
      _ = 12 := by norm_num
  · intro i b a
    simpa only [omission_start_value,sub_zero] using hs.2.2.2 i b a

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (noise : ℝ)

/-- On the short instruction window the peak input is paid explicitly.
The loss part of the complete prediction and the positive binding writer
are both included in this uniform bound. -/
theorem initial_writer_bound (s : MindState (Fin 6) 1 Unit Unit)
    (hs : InCorridorBox omissionStart 2 2 1 1 s) (u q : Fin 6 → ℝ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 10 ^ 12)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) (i j : Fin 6) :
    |assembledDrift (exposureInstance hν hlam noise).drift u q s (.inl (i,j))| ≤ 10 ^ 15 := by
  have hd (i : Fin 6) : |u i + q i| ≤ (10 ^ 12 : ℝ) + 1 := by
    rcases hq i with h | h
    · rw [h,add_zero,abs_of_nonneg (hu i).1]
      linarith [(hu i).2]
    · simp only [Set.mem_singleton_iff] at h
      rw [h,abs_of_nonneg (by linarith [(hu i).1] : 0 ≤ u i + 1)]
      linarith [(hu i).2]
  obtain ⟨hW,hS,hv⟩ := initial_box_rows s hs
  have he := full_error_abs_bill (fun k ↦ mindRelation s i k) (mindActivity s)
    (by norm_num : (0:ℝ) ≤ 10001) (hW i) (fun k ↦ (hs.1 k).1) hS (hd i)
  have hw := writer_abs_bill
    (β := exposureBeta) (m := 100000) (pr := mindTrace s j ())
    (xi := mindActivity s i) (error := u i + q i-∑ k, mindRelation s i k * mindActivity s k)
    (w := mindRelation s i j) (K := (10 ^ 12 : ℝ) + 1 + 10001 * 12) (P := 2) (M := 10001)
    (by norm_num [exposureBeta]) (by norm_num) (hs.2.1 j ()).1 (hs.1 i).1
    (hs.2.1 j ()).2 he (hW i j)
  simp only [assembledDrift,Sum.elim_inl,omission_presence,omission_drive,
    omission_beta,omission_gain]
  have hpr := (hs.2.1 j ()).2
  have hxi := (hs.1 i).2
  norm_num [writerFactor,exposureBeta] at hw ⊢
  nlinarith

/-- III's whole residual retains the presence derivative from D4 as
well as trace loss at the value horizon. The trace rate is charged explicitly. -/
theorem initial_residual_bound (s : MindState (Fin 6) 1 Unit Unit)
    (hs : InCorridorBox omissionStart 2 2 1 1 s) (u : Fin 6 → ℝ)
    (hu5 : u 5 = 0) (b : Fin 1) (a : Unit) :
    |assembledResidual (exposureInstance hν hlam noise).drift u s a b| ≤
      12 * (lam : ℝ) + 12 := by
  have hLam : 0 ≤ (lam : ℝ) := by exact_mod_cast hlam.le
  have hphys : PhysicalMindState s := ⟨fun i ↦ (hs.1 i).1,fun i l ↦ (hs.2.1 i l).1⟩
  have hc (j : Fin 6) :
      |(lam : ℝ) * (mindActivity s j - mindTrace s j ()) - mindTrace s j ()| ≤
        2 * (lam : ℝ) + 2 := by
    have hx := hs.1 j
    have hr := hs.2.1 j ()
    rw [abs_le]
    constructor <;> nlinarith
  have hv := (initial_box_rows s hs).2.2
  have hres : assembledResidual (exposureInstance hν hlam noise).drift u s a b =
      ∑ j, ((lam : ℝ) * (mindActivity s j - mindTrace s j ()) - mindTrace s j ()) *
        mindValue s j b a := by
    unfold assembledResidual
    rw [omission_reward hν hlam noise u hu5 b,zero_add]
    apply Finset.sum_congr rfl
    intro j _
    rw [omission_presence_rate hν hlam noise s hphys j,omission_presence]
    simp [exposureInstance,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]
  rw [hres]
  calc
    _ ≤ ∑ j, |((lam : ℝ) * (mindActivity s j - mindTrace s j ()) - mindTrace s j ()) *
        mindValue s j b a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 6, (2 * (lam : ℝ) + 2) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      simpa only [mul_one] using
        mul_le_mul (hc j) (hv j b a) (abs_nonneg _) (by positivity : 0 ≤ 2 * (lam : ℝ) + 2)
    _ = _ := by norm_num; ring

/-- Every full value writer on the initial physical box has this
rate-dependent bound. No zero presence derivative is assumed. -/
theorem initial_value_bound (s : MindState (Fin 6) 1 Unit Unit)
    (hs : InCorridorBox omissionStart 2 2 1 1 s) (u q : Fin 6 → ℝ)
    (hu5 : u 5 = 0) (i : Fin 6) (b : Fin 1) (a : Unit) :
    |assembledDrift (exposureInstance hν hlam noise).drift u q s
      (.inr (.inr (.inl (i,b,a))))| ≤ 24 * (lam : ℝ) + 24 := by
  have hp := initial_residual_bound hν hlam noise s hs u hu5 b a
  have hr := hs.2.1 i ()
  have hLam : 0 ≤ (lam : ℝ) := by exact_mod_cast hlam.le
  have hh := mul_le_mul hr.2 hp (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,omission_presence,omission_response]
  have hη : (exposureInstance hν hlam noise).drift.η b = 1 := by
    simp [exposureInstance,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]
  rw [hη,mul_one,abs_mul,abs_of_nonneg hr.1]
  linarith

end
end MindFormal.OmissionTests.L84
