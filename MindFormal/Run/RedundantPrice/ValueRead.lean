import MindFormal.Run.RedundantPrice.Aggregate

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.RedundantPrice
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def valueRead (w : Fin n → T → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) : ℝ :=
  ∑ b,∑ a,w b a*mindValue s i b a

def valueWeight (w : Fin n → T → ℝ) : ℝ := ∑ b,∑ a,|w b a|

theorem valueWeight_nonneg (w : Fin n → T → ℝ) : 0 ≤ valueWeight w := by
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

omit [Fintype Λ] in
theorem value_read_error (w : Fin n → T → ℝ) (s z : MindState (Fin N) n T Λ)
    (i : Fin N) (E : ℝ) (he : ∀ b a,|mindValue s i b a-mindValue z i b a| ≤ E) :
    |valueRead w s i-valueRead w z i| ≤ valueWeight w*E := by
  unfold valueRead valueWeight
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ b,((∑ a,w b a*mindValue s i b a)-∑ a,w b a*mindValue z i b a)|
        ≤ ∑ b,|(∑ a,w b a*mindValue s i b a)-∑ a,w b a*mindValue z i b a| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b,(∑ a,|w b a|)*E := by
      apply Finset.sum_le_sum
      intro b _
      rw [← Finset.sum_sub_distrib,Finset.sum_mul]
      calc
        |∑ a,(w b a*mindValue s i b a-w b a*mindValue z i b a)|
            ≤ ∑ a,|w b a*mindValue s i b a-w b a*mindValue z i b a| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a,|w b a| *E := by
          apply Finset.sum_le_sum
          intro a _
          rw [← mul_sub,abs_mul]
          exact mul_le_mul_of_nonneg_left (he b a) (abs_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

variable {R : PhysicalGlobalData N n T Λ} {H : ℝ} {B : AggregateBox R H}
  (C : AggregateComparison R H B)

/-- Every moving value kind and trace is included in the affine endpoint bill. -/
theorem affine_score_error (hH : 0 ≤ H) (hn : B.Innovations)
    (w : Fin n → T → ℝ) (V : Fin N → ℝ) (Ev0 : ℝ)
    (initial : ∀ i,|valueRead w (R.state 0) i-V i| ≤ Ev0)
    (read : ∀ i,R.reads.scores false (R.realPath H) i=
      mindActivity (R.state H) i+valueRead w (R.state H) i) (i : Fin N) :
    |R.reads.scores false (R.realPath H) i-(C.reference i H+V i)| ≤
      C.activityError+Ev0+valueWeight w*(B.Kv*H+B.dv) := by
  have hx := C.activity_error hH hn i
  have hv := value_read_error w (R.state H) (R.state 0) i _
    (fun b a ↦ (B.closes hn H ⟨hH,le_rfl⟩).2.2 i b a)
  have hi := initial i
  rw [read]
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2,
    (abs_le.mp hv).1,(abs_le.mp hv).2,(abs_le.mp hi).1,(abs_le.mp hi).2]

/-- A fully derived contrast bill with the source's exact 2Ex+Ev decomposition. -/
theorem affine_contrast_error (hH : 0 ≤ H) (hn : B.Innovations)
    (w : Fin n → T → ℝ) (V : Fin N → ℝ) (Ev0 : ℝ)
    (initial : ∀ i,|valueRead w (R.state 0) i-V i| ≤ Ev0)
    (read : ∀ i,R.reads.scores false (R.realPath H) i=
      mindActivity (R.state H) i+valueRead w (R.state H) i) (a d : Fin N) :
    |(R.reads.scores false (R.realPath H) a-R.reads.scores false (R.realPath H) d)-
      ((C.reference a H+V a)-(C.reference d H+V d))| ≤
      2*C.activityError+2*(Ev0+valueWeight w*(B.Kv*H+B.dv)) := by
  have ha := affine_score_error C hH hn w V Ev0 initial read a
  have hd := affine_score_error C hH hn w V Ev0 initial read d
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp hd).1,(abs_le.mp hd).2]

/-- The same paid original event controls every pre-test score and every output. -/
theorem affine_score_error_at (hn : B.Innovations)
    (w : Fin n → T → ℝ) (V : Fin N → ℝ) (Ev0 : ℝ)
    (initial : ∀ i,|valueRead w (R.state 0) i-V i| ≤ Ev0)
    (read : ∀ t ∈ Icc (0:ℝ) H,∀ i,R.reads.scores false (R.realPath t) i=
      mindActivity (R.state t) i+valueRead w (R.state t) i)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) (i : Fin N) :
    |R.reads.scores false (R.realPath t) i-(C.reference i t+V i)| ≤
      C.activityError+Ev0+valueWeight w*(B.Kv*H+B.dv) := by
  have hh := affine_score_error (C.restrict ht) ht.1
    (B.innovations_restrict hn ht.2) w V Ev0 initial (read t ht) i
  have hk : B.Kv*t ≤ B.Kv*H := mul_le_mul_of_nonneg_left ht.2 B.Kv_nonneg
  exact hh.trans (by
    dsimp only [AggregateComparison.activityError,AggregateComparison.restrict,
      AggregateBox.restrict]
    nlinarith [mul_le_mul_of_nonneg_left hk (valueWeight_nonneg w)])

end
end MindFormal.RedundantPrice
