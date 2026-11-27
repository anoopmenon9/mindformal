import MindFormal.Example.A617PaperConsumers.BankCertificate
import MindFormal.Equations.FinitePulses
set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set MeasureTheory Page
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Twelve sensed command demonstrations. Reversal changes the shown command. -/
def taughtCommand (reverse : Bool) (k : Fin 12) : Fin 32 :=
  if reverse then ⟨5 - k.val / 2, by omega⟩ else ⟨k.val / 2, by omega⟩

def taughtCue : Fin 12 → Fin 32 := ![6, 6, 8, 9, 10, 10, 11, 11, 12, 13, 14, 14]
def oldFiller (k : Fin 12) : Fin 32 := ⟨20 + k.val%2, by omega⟩
def teachingVector (reverse : Bool) (k : Fin 12) (i : Fin 32) : ℝ :=
  (if i = taughtCommand reverse k ∨ i = taughtCue k then 1 else 0) +
    (if i = oldFiller k then 1 / 10 else 0)
def teachingStart (k : Fin 12) : ℝ := 2 * k.val
def teachingEnd (k : Fin 12) : ℝ := 2 * k.val + 1
def ready : ℝ≥0 := 24

def teachingCut := pulseCut teachingStart teachingEnd
def teachingInput (reverse : Bool) := pulseJump (teachingVector reverse)
def teachingTarget (reverse : Bool) :=
  pulseJump (fun k ↦ normalizedTarget 1 g (teachingVector reverse k))
def teachingDisplay (reverse : Bool) (t : ℝ) : Fin 32 → ℝ :=
  stepSignal teachingCut (teachingInput reverse) t

theorem teaching_order (k : Fin 12) : teachingStart k ≤ teachingEnd k := by
  dsimp [teachingStart, teachingEnd]; linarith

theorem teaching_disjoint : Pairwise fun k l ↦
    Disjoint (Ioc (teachingStart k) (teachingEnd k))
      (Ioc (teachingStart l) (teachingEnd l)) := by
  intro k l hkl
  have hne : k.val ≠ l.val := fun h ↦ hkl (Fin.ext h)
  apply Set.disjoint_left.mpr
  intro t hk hl
  dsimp [teachingStart, teachingEnd] at hk hl
  have hh : k.val + 1 ≤ l.val ∨ l.val + 1 ≤ k.val := by omega
  rcases hh with h | h
  · have hr : (k.val : ℝ) + 1 ≤ l.val := by exact_mod_cast h
    linarith [hk.1, hk.2, hl.1, hl.2]
  · have hr : (l.val : ℝ) + 1 ≤ k.val := by exact_mod_cast h
    linarith [hk.1, hk.2, hl.1, hl.2]

theorem teaching_vector_bounds (reverse : Bool) (k : Fin 12) (i : Fin 32) :
    0 ≤ teachingVector reverse k i ∧ teachingVector reverse k i ≤ 1 := by
  have hc : taughtCommand reverse k ≠ oldFiller k := by
    cases reverse <;> simp only [taughtCommand, Bool.false_eq_true, ↓reduceIte]
    <;> intro h <;> have he := congrArg Fin.val h <;> dsimp [oldFiller] at he <;> omega
  have hq : taughtCue k ≠ oldFiller k := by
    fin_cases k <;> norm_num [taughtCue, oldFiller]
  unfold teachingVector
  split_ifs with h h' h' <;> try norm_num
  rcases h with h | h
  · exact False.elim (hc (h.symm.trans h'))
  · exact False.elim (hq (h.symm.trans h'))

theorem teaching_display_bounds (reverse : Bool) (t : ℝ) (i : Fin 32) :
    0 ≤ teachingDisplay reverse t i ∧ teachingDisplay reverse t i ≤ 1 :=
  pulse_bounds teachingStart teachingEnd _ (by norm_num)
    teaching_order teaching_disjoint (teaching_vector_bounds reverse) t i

theorem teaching_model (reverse : Bool) (t : ℝ) :
    normalizedTarget 1 g (teachingDisplay reverse t) =
      stepSignal teachingCut (teachingTarget reverse) t :=
  pulse_model teachingStart teachingEnd _ (by norm_num : (0 : ℝ) ≤ g)
    teaching_order teaching_disjoint t

theorem teaching_cut_nonneg (k : Fin 12 × Bool) : 0 ≤ teachingCut k := by
  rcases k with ⟨k, b⟩
  cases b <;> dsimp [teachingCut, pulseCut, teachingStart, teachingEnd] <;> positivity

theorem teaching_variation (reverse : Bool) (t : ℝ) :
    jumpVariation teachingCut (teachingTarget reverse) t ≤ 24 := by
  apply (pulse_variation teachingStart teachingEnd _ (by norm_num : (0 : ℝ) ≤ 1) ?_ t).trans
    (by norm_num)
  intro k
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  have h := normalizedTarget_bounds 1 g (teachingVector reverse k) i
    (by norm_num) (by norm_num) (by norm_num) (fun j ↦ (teaching_vector_bounds reverse k j).1)
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  linarith [(by norm_num : 0 < g)]

/-- Every command/cue is presented twice or once exactly as the bank specifies;
the positive marker 7 and all new test fillers 15--18 are absent from teaching. -/
theorem teaching_excludes_new (reverse : Bool) (k : Fin 12) (i : Fin 32)
    (hi : i = 7 ∨ (15 ≤ i.val ∧ i.val ≤ 18)) : teachingVector reverse k i = 0 := by
  have hc : i ≠ taughtCommand reverse k := by
    cases reverse <;> simp only [taughtCommand, Bool.false_eq_true, ↓reduceIte]
    <;> intro he <;> have hv := congrArg Fin.val he
    <;> rcases hi with rfl | hi <;> dsimp at hv <;> omega
  have hq : i ≠ taughtCue k := by
    fin_cases k <;> simp only [taughtCue]
    <;> intro he <;> have hv := congrArg Fin.val he
    <;> rcases hi with rfl | hi <;> dsimp at hv <;> omega
  have hf : i ≠ oldFiller k := by
    intro he
    have hv := congrArg Fin.val he
    rcases hi with rfl | hi <;> dsimp [oldFiller] at hv <;> omega
  simp [teachingVector, hc, hq, hf]

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank
