import MindFormal.Example.A705SupportChoices.FiveGlobal

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.16.9: V's race margins read from a phase's bands. The action guard of an output port
is `x + v₀/100 - 3/20` (the other port `-1`), its score `x + v₀/100`. A quiet phase keeps every
guard negative; a rival-quiet phase keeps every other output's guard negative; a qualifying
end band puts the winner's guard at or above zero; a dominance phase keeps the winner's score
strictly above the other port's, from the two convolutions' common exponential mixture and
the value boxes. Each is a rational check the kernel decides. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set MeasureTheory CountableContinuationRepair FiveBands
open scoped NNReal BigOperators

/-- The action guard and score of content `i` on a path. -/
def guardR (G : SharpPath 3 2 Unit Unit) (i : Fin 3) (t : ℝ) : ℝ :=
  if i.val < 2 then xA G i t + vV G i t / 100 - 3 / 20 else -1
def scoreR (G : SharpPath 3 2 Unit Unit) (i : Fin 3) (t : ℝ) : ℝ := xA G i t + vV G i t / 100

/-- Every output guard below zero through the phase. -/
def quietB (S : Bands) (P : Phase) : Prop := ∀ j : Fin 3, j.val < 2 → P.XH S j + P.VH j / 100 < 3 / 20
/-- Every other output guard below zero through the phase. -/
def rivalB (S : Bands) (P : Phase) (w : Fin 3) : Prop :=
  ∀ j : Fin 3, j.val < 2 → j ≠ w → P.XH S j + P.VH j / 100 < 3 / 20
/-- The winner's guard at or above zero at the end. -/
def qualB (S' : Bands) (w : Fin 3) : Prop := w.val < 2 ∧ 3 / 20 ≤ S'.ml w - 2 * pw + (S'.wl w - pw) / 100
/-- The winner's score strictly above the other's through the phase. -/
def domB (S : Bands) (P : Phase) (w j : Fin 3) : Prop :=
  0 < min (S.ml w - S.mh j) (P.Tl w - P.Th j) - 4 * pw + (P.VL w - P.VH j) / 100

instance (S : Bands) (P : Phase) : Decidable (quietB S P) := by unfold quietB; infer_instance
instance (S : Bands) (P : Phase) (w : Fin 3) : Decidable (rivalB S P w) := by unfold rivalB; infer_instance
instance (S' : Bands) (w : Fin 3) : Decidable (qualB S' w) := by unfold qualB; infer_instance
instance (S : Bands) (P : Phase) (w j : Fin 3) : Decidable (domB S P w j) := by unfold domB; infer_instance

variable {G : SharpPath 3 2 Unit Unit} {H : ℝ}

theorem quiet_sound {S : Bands} {P : Phase} (hq : quietB S P) (hf : PhaseFacts G S P) :
    ∀ t ∈ Icc (P.a : ℝ) P.b, ∀ j, guardR G j t < 0 := by
  intro t ht j
  unfold guardR
  split_ifs with hj
  · have h := hq j hj
    have hx := (hf.2.1 t ht j).2
    have hv := (hf.2.2.1 t ht j).2
    have h' : ((P.XH S j : ℚ) : ℝ) + ((P.VH j : ℚ) : ℝ) / 100 < 3 / 20 := by
      have := (Rat.cast_lt (K := ℝ)).mpr h; push_cast at this; exact this
    linarith
  · norm_num

theorem rival_sound {S : Bands} {P : Phase} {w : Fin 3} (hq : rivalB S P w) (hf : PhaseFacts G S P) :
    ∀ t ∈ Icc (P.a : ℝ) P.b, ∀ j, j ≠ w → guardR G j t < 0 := by
  intro t ht j hjw
  unfold guardR
  split_ifs with hj
  · have h := hq j hj hjw
    have hx := (hf.2.1 t ht j).2
    have hv := (hf.2.2.1 t ht j).2
    have h' : ((P.XH S j : ℚ) : ℝ) + ((P.VH j : ℚ) : ℝ) / 100 < 3 / 20 := by
      have := (Rat.cast_lt (K := ℝ)).mpr h; push_cast at this; exact this
    linarith
  · norm_num

theorem qual_sound (hg : Good G H) {S' : Bands} {w : Fin 3} {b : ℝ} (hq : qualB S' w) (hb0 : 0 ≤ b) (hbH : b ≤ H)
    (hS : BandsAt G S' b) : 0 ≤ guardR G w b := by
  have hnear := abs_le.mp (G.activity_near_targetConv w (t1 := H) (ϖ := (pw : ℝ))
    (fun s hs ↦ hg.noise s hs _) b ⟨hb0, hbH⟩)
  have hξ := abs_le.mp (hg.noise b ⟨hb0, hbH⟩ (.inr (.inr (.inl (w, 0, ())))))
  have hm := (hS w).1.1
  have hv := (hS w).2.2.1
  have h' : (3 / 20 : ℝ) ≤ ((S'.ml w : ℚ) : ℝ) - 2 * pw + (((S'.wl w : ℚ) : ℝ) - pw) / 100 := by
    have := (Rat.cast_le (K := ℝ)).mpr hq.2; push_cast at this; exact this
  unfold guardR
  rw [ite_eq_left hq.1]
  unfold vT at hv
  unfold xA vV
  linarith

theorem dom_sound (hg : Good G H) {S : Bands} {P : Phase} {w j : Fin 3} (hd : domB S P w j)
    (hf : PhaseFacts G S P) (ha0 : (0 : ℝ) ≤ P.a) (hbH : (P.b : ℝ) ≤ H) :
    ∀ t ∈ Icc (P.a : ℝ) P.b, scoreR G j t < scoreR G w t := by
  intro t ht
  have htH : t ∈ Icc 0 H := ⟨ha0.trans ht.1, ht.2.trans hbH⟩
  have hnw := abs_le.mp (G.activity_near_targetConv w (t1 := H) (ϖ := (pw : ℝ)) (fun s hs ↦ hg.noise s hs _) t htH)
  have hnj := abs_le.mp (G.activity_near_targetConv j (t1 := H) (ϖ := (pw : ℝ)) (fun s hs ↦ hg.noise s hs _) t htH)
  have hmw := (hf.2.2.2 t ht w).1
  have hmj := (hf.2.2.2 t ht j).2
  have hvw := (hf.2.2.1 t ht w).1
  have hvj := (hf.2.2.1 t ht j).2
  have hE0 : 0 ≤ Real.exp (-10 * (t - P.a)) := (Real.exp_pos _).le
  have hE1 : Real.exp (-10 * (t - P.a)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  set E := Real.exp (-10 * (t - P.a))
  have hmin : min ((S.ml w : ℝ) - S.mh j) ((P.Tl w : ℝ) - P.Th j) ≤
      E * ((S.ml w : ℝ) - S.mh j) + (1 - E) * ((P.Tl w : ℝ) - P.Th j) := by
    have h1 := min_le_left ((S.ml w : ℝ) - S.mh j) ((P.Tl w : ℝ) - P.Th j)
    have h2 := min_le_right ((S.ml w : ℝ) - S.mh j) ((P.Tl w : ℝ) - P.Th j)
    nlinarith
  have hd' : (0 : ℝ) < min ((S.ml w : ℝ) - S.mh j) ((P.Tl w : ℝ) - P.Th j) - 4 * pw +
      (((P.VL w : ℚ) : ℝ) - P.VH j) / 100 := by
    have := hd
    unfold domB at this
    have h := (Rat.cast_lt (K := ℝ)).mpr this
    push_cast at h
    exact h
  unfold scoreR xA
  nlinarith

end
end MindFormal.A705SupportChoices
