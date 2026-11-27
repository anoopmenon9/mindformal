import MindFormal.Example.A617PaperConsumers.FormationRetainedFaces

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {w : Word} {ω : Ω} (Q : Tube B hB 1 w ω)
local notation "G" => fixedPath B hB 1 w ω
include Q

theorem retained_box_of_faces {t : ℝ≥0}
    (h : ∀ s ≤ t, ∀ c, quietValue G (ready + s) c ≤ quietCap c) :
    QuietBox G ready (ready + t) := by
  have ha0 : 0 ≤ ready := by norm_num [ready]
  have h_at (r : ℝ) (hr : r ∈ Icc ready (ready + t)) (c : QuietFace) :
      quietValue G r c ≤ quietCap c := by
    have hd : 0 ≤ r - ready := sub_nonneg.mpr hr.1
    have hdt : (r - ready).toNNReal ≤ t :=
      Real.toNNReal_le_iff_le_coe.mpr (by linarith only [hr.2])
    have hh := h (r - ready).toNNReal hdt c
    rw [Real.coe_toNNReal _ hd, show ready + (r - ready) = r by ring] at hh
    exact hh
  have R0 := (retained_start_box Q).global
  have hready : (ready.toNNReal : ℝ) = ready := Real.coe_toNNReal _ ha0
  have hglobal : ∀ s : ℝ≥0, s ≤ ready.toNNReal + t → ∀ c,
      strongFaceValue G s c ≤ strongFaceCap c := by
    intro s hs c
    have hsR : (s : ℝ) ≤ ready + t := by
      have hh : (s : ℝ) ≤ (ready.toNNReal : ℝ) + t := by exact_mod_cast hs
      simpa only [hready] using hh
    by_cases hs0 : (s : ℝ) ≤ ready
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
  have hbox : StrongBox G (ready + t) := by
    simpa only [NNReal.coe_add, hready] using strong_box_of_faces hglobal
  refine ⟨hbox, ?_, ?_⟩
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

/-- The retained enclosure is derived through the entire finite word
calendar, including every native focus choice and all original sources. -/
theorem retained_query_box {t : ℝ} (ht : t ∈ Icc ready (horizon : ℝ)) :
    QuietBox G ready t := by
  let T : ℝ≥0 := (t - ready).toNNReal
  have hT : (T : ℝ) = t - ready := Real.coe_toNNReal _ (sub_nonneg.mpr ht.1)
  have ha0 : 0 ≤ ready := by norm_num [ready]
  have hc (c : QuietFace) : Continuous (fun s : ℝ≥0 ↦ quietValue G (ready + s) c) := by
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
  have R0 := (retained_start_box Q).global
  have h0 (c : QuietFace) : quietValue G (ready + (0 : ℝ≥0)) c ≤ quietCap c := by
    simp only [NNReal.coe_zero, add_zero]
    rcases c with (⟨i, j⟩ | (⟨i, j⟩ | i)) | (⟨i, j⟩ | (⟨i, j⟩ | u))
    · exact R0.upper ready ⟨ha0, le_rfl⟩ i j
    · change -(G).W ready i j ≤ 401 / 100
      linarith only [R0.lower ready ⟨ha0, le_rfl⟩ i j]
    · change (if 2 ≤ i.val then (G).x ready i else 0) ≤ 1 / 100
      split_ifs with hi
      · exact R0.quiet ready ⟨ha0, le_rfl⟩ i hi
      · norm_num
    · exact (retained_start_relations Q (letter i) (letter j) i.isLt j.isLt).2.le.trans
        (by norm_num [quietCap])
    · change -(G).W ready (letter i) (letter j) ≤ -(135 / 100)
      linarith only [(retained_start_relations Q (letter i) (letter j) i.isLt j.isLt).1]
    · have hA := (retained_start_filters Q 0 (by norm_num)).1
      have hB' := (retained_start_filters Q 1 (by norm_num)).1
      change (G).x ready 0 + (G).x ready 1 ≤ 803 / 1000
      linarith only [hA, hB']
  have hall := continuous_prefix_barrier (T := T)
    (fun s c ↦ quietValue G (ready + s) c) quietCap hc h0 (by
      intro v hv hprefix s hs c
      have Rs := retained_box_of_faces Q (fun r hr d ↦ hprefix r (hr.trans hs) d)
      have hsT : (s : ℝ) ≤ T := by exact_mod_cast hs.trans hv
      have hsH : ready + (s : ℝ) ∈ Icc ready (horizon : ℝ) :=
        ⟨by linarith only [s.coe_nonneg],
          by rw [hT] at hsT; linarith only [hsT, ht.2]⟩
      have hout := box_outside Q ⟨ha0.trans hsH.1, hsH.2⟩ Rs.global
      rcases c with (⟨i, j⟩ | (⟨i, j⟩ | i)) | (⟨i, j⟩ | (⟨i, j⟩ | u))
      · exact retained_all_upper Q hsH Rs i j
      · change -(G).W (ready + (s : ℝ)) i j < 401 / 100
        linarith only [retained_all_lower Q hsH Rs i j]
      · change (if 2 ≤ i.val then (G).x (ready + (s : ℝ)) i else 0) < 1 / 100
        split_ifs with hi
        · exact (hout.2 (ready + s) ⟨by linarith only [ha0, s.coe_nonneg], le_rfl⟩ i hi).1.trans_lt
            (by norm_num [innovationAllowance, deliveryAmplitude])
        · norm_num
      · exact (retained_query_AB Q hsH Rs (letter i) (letter j) i.isLt j.isLt).2
      · change -(G).W (ready + (s : ℝ)) (letter i) (letter j) < -(135 / 100)
        linarith only [(retained_query_AB Q hsH Rs (letter i) (letter j) i.isLt j.isLt).1]
      · exact (retained_query_total Q hsH Rs).trans (by norm_num [quietCap]))
  have hh := retained_box_of_faces Q (t := T) (fun s hs c ↦ (hall s hs c).le)
  rw [hT, show ready + (t - ready) = t by ring] at hh
  exact hh

end
end MindFormal.A617PaperConsumers.Formation
