import MindFormal.Example.A617PaperConsumers.FormationQuietFaces

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev QuietFace := StrongFace ⊕ ((Fin 2 × Fin 2) ⊕ ((Fin 2 × Fin 2) ⊕ Unit))

def quietValue (P : PhysicalGlobalData 6 2 Unit Unit) (r : ℝ) : QuietFace → ℝ
  | .inl (.inl ij) => P.W r ij.1 ij.2
  | .inl (.inr (.inl ij)) => -P.W r ij.1 ij.2
  | .inl (.inr (.inr i)) => if 2 ≤ i.val then P.x r i else 0
  | .inr (.inl ij) => P.W r (letter ij.1) (letter ij.2)
  | .inr (.inr (.inl ij)) => -P.W r (letter ij.1) (letter ij.2)
  | .inr (.inr (.inr _)) => P.x r 0 + P.x r 1

def quietCap : QuietFace → ℝ
  | .inl c => strongFaceCap c
  | .inr (.inl _) => 145 / 100
  | .inr (.inr (.inl _)) => -(135 / 100)
  | .inr (.inr (.inr _)) => 803 / 1000

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω
include Q

theorem quiet_box_of_faces (hstage : stage ≠ 0) {t : ℝ≥0}
    (h : ∀ s ≤ t, ∀ c, quietValue G (4000 + s) c ≤ quietCap c) :
    QuietBox G 4000 (4000 + t) := by
  have h_at (r : ℝ) (hr : r ∈ Icc (4000 : ℝ) (4000 + t)) (c : QuietFace) :
      quietValue G r c ≤ quietCap c := by
    have hd : 0 ≤ r - 4000 := sub_nonneg.mpr hr.1
    have hdt : (r - 4000).toNNReal ≤ t :=
      Real.toNNReal_le_iff_le_coe.mpr (by linarith only [hr.2])
    have hh := h (r - 4000).toNNReal hdt c
    rw [Real.coe_toNNReal _ hd, show 4000 + (r - 4000) = r by ring] at hh
    exact hh
  have R0 := strong_preparation_box Q hstage
  have hglobal : ∀ s : ℝ≥0, s ≤ 4000 + t → ∀ c,
      strongFaceValue G s c ≤ strongFaceCap c := by
    intro s hs c
    have hsR : (s : ℝ) ≤ 4000 + t := by exact_mod_cast hs
    by_cases hs0 : (s : ℝ) ≤ 4000
    · rcases c with ⟨i, j⟩ | (⟨i, j⟩ | i)
      · exact R0.upper s ⟨s.coe_nonneg, hs0⟩ i j
      · change -(G).W s i j ≤ 401 / 100
        linarith only [R0.lower s ⟨s.coe_nonneg, hs0⟩ i j]
      · change (if 2 ≤ i.val then (G).x s i else 0) ≤ 1 / 100
        split_ifs with hi
        · exact R0.quiet s ⟨s.coe_nonneg, hs0⟩ i hi
        · norm_num
    · have hh := h_at s ⟨(not_le.mp hs0).le, hsR⟩ (.inl c)
      rcases c with ⟨i, j⟩ | (⟨i, j⟩ | i) <;> exact hh
  refine ⟨strong_box_of_faces hglobal, ?_, ?_⟩
  · intro r hr i j hi hj
    let i2 : Fin 2 := ⟨i.val, hi⟩
    let j2 : Fin 2 := ⟨j.val, hj⟩
    have hei : letter i2 = i := by apply Fin.ext; rfl
    have hej : letter j2 = j := by apply Fin.ext; rfl
    have hl := h_at r hr (.inr (.inr (.inl (i2, j2))))
    have hu := h_at r hr (.inr (.inl (i2, j2)))
    change -(G).W r (letter i2) (letter j2) ≤ -(135 / 100) at hl
    change (G).W r (letter i2) (letter j2) ≤ 145 / 100 at hu
    rw [hei, hej] at hl hu
    exact ⟨by linarith only [hl], hu⟩
  · intro r hr
    exact h_at r hr (.inr (.inr (.inr ())))

/-- Quiet retention is proved on the original continuing history. All
provisional relation, activity and outside-awareness faces close strictly. -/
theorem quiet_preparation_box {t : ℝ} (ht : t ∈ Icc (4000 : ℝ) horizon)
    (hstage : stage ≠ 0)
    (hu : ∀ r ∈ Ioo 4000 t, ∀ i : Fin 6, i.val < 2 → (G).input r i = 0) :
    QuietBox G 4000 t := by
  let T : ℝ≥0 := (t - 4000).toNNReal
  have hT : (T : ℝ) = t - 4000 := Real.coe_toNNReal _ (sub_nonneg.mpr ht.1)
  have hc (c : QuietFace) : Continuous (fun s : ℝ≥0 ↦ quietValue G (4000 + s) c) := by
    rcases c with (ij | (ij | i)) | (ij | (ij | u))
    · unfold quietValue PhysicalGlobalData.W mindRelation
      fun_prop
    · unfold quietValue PhysicalGlobalData.W mindRelation
      fun_prop
    · by_cases hi : 2 ≤ i.val
      · simp only [quietValue, hi, ite_true]
        unfold PhysicalGlobalData.x mindActivity
        fun_prop
      · simp only [quietValue, hi, ite_false]
        fun_prop
    · unfold quietValue PhysicalGlobalData.W mindRelation
      fun_prop
    · unfold quietValue PhysicalGlobalData.W mindRelation
      fun_prop
    · unfold quietValue PhysicalGlobalData.x mindActivity
      fun_prop
  have R0 := strong_preparation_box Q hstage
  have h0 (c : QuietFace) : quietValue G (4000 + (0 : ℝ≥0)) c ≤ quietCap c := by
    simp only [NNReal.coe_zero, add_zero]
    rcases c with (⟨i, j⟩ | (⟨i, j⟩ | i)) | (⟨i, j⟩ | (⟨i, j⟩ | u))
    · exact R0.upper 4000 (by norm_num) i j
    · change -(G).W 4000 i j ≤ 401 / 100
      linarith only [R0.lower 4000 (by norm_num) i j]
    · change (if 2 ≤ i.val then (G).x 4000 i else 0) ≤ 1 / 100
      split_ifs with hi
      · exact R0.quiet 4000 (by norm_num) i hi
      · norm_num
    · exact (strong_endpoint Q hstage (letter i) (letter j)
        (by exact i.isLt) (by exact j.isLt)).2.trans (by norm_num [quietCap])
    · change -(G).W 4000 (letter i) (letter j) ≤ -(135 / 100)
      have hh := (strong_endpoint Q hstage (letter i) (letter j)
        (by exact i.isLt) (by exact j.isLt)).1
      linarith only [hh]
    · exact (strong_endpoint_total Q hstage).trans (by norm_num [quietCap])
  have hall := continuous_prefix_barrier (T := T)
    (fun s c ↦ quietValue G (4000 + s) c) quietCap hc h0 (by
      intro v hv hprefix s hs c
      have Rs := quiet_box_of_faces Q hstage (fun r hr d ↦ hprefix r (hr.trans hs) d)
      have hsT : (s : ℝ) ≤ T := by exact_mod_cast hs.trans hv
      have hsH : 4000 + (s : ℝ) ∈ Icc (4000 : ℝ) horizon :=
        ⟨by linarith only [s.coe_nonneg],
          by rw [hT] at hsT; linarith only [hsT, ht.2]⟩
      have hu_s : ∀ r ∈ Ioo 4000 (4000 + (s : ℝ)),
          ∀ i : Fin 6, i.val < 2 → (G).input r i = 0 := by
        intro r hr i hi
        exact hu r ⟨hr.1, by rw [hT] at hsT; linarith only [hr.2, hsT]⟩ i hi
      have hout := box_outside Q
        ⟨(by norm_num : (0 : ℝ) ≤ 4000).trans hsH.1, hsH.2⟩ Rs.global
      rcases c with (⟨i, j⟩ | (⟨i, j⟩ | i)) | (⟨i, j⟩ | (⟨i, j⟩ | u))
      · exact quiet_all_upper Q hsH hstage Rs hu_s i j
      · change -(G).W (4000 + (s : ℝ)) i j < 401 / 100
        linarith only [quiet_all_lower Q hsH Rs i j]
      · change (if 2 ≤ i.val then (G).x (4000 + (s : ℝ)) i else 0) < 1 / 100
        split_ifs with hi
        · exact (hout.2 (4000 + s) ⟨by positivity, le_rfl⟩ i hi).1.trans_lt
            (by norm_num [innovationAllowance, deliveryAmplitude])
        · norm_num
      · exact (quiet_AB_improved Q hsH hstage Rs hu_s (letter i) (letter j)
          (by exact i.isLt) (by exact j.isLt)).2.trans (by norm_num [quietCap])
      · change -(G).W (4000 + (s : ℝ)) (letter i) (letter j) < -(135 / 100)
        have hh := (quiet_AB_improved Q hsH hstage Rs hu_s (letter i) (letter j)
          (by exact i.isLt) (by exact j.isLt)).1
        linarith only [hh]
      · exact quiet_total_strict Q hsH hstage Rs hu_s)
  have hh := quiet_box_of_faces Q hstage (fun s hs c ↦ (hall s hs c).le)
  rw [hT, show 4000 + (t - 4000) = t by ring] at hh
  exact hh

end
end MindFormal.A617PaperConsumers.Formation
