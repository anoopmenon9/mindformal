import MindFormal.Example.A617PaperConsumers.FormationWeakFaces
import MindFormal.Example.A617PaperConsumers.FormationBroadFaces

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev WeakFace := BroadFace ⊕ ((Fin 2 × Fin 2) ⊕ ((Fin 2 × Fin 2) ⊕ Unit))

def weakValue (P : PhysicalGlobalData 6 2 Unit Unit) (r : ℝ) : WeakFace → ℝ
  | .inl c => broadValue P r c
  | .inr (.inl ij) => P.W r (letter ij.1) (letter ij.2)
  | .inr (.inr (.inl ij)) => -P.W r (letter ij.1) (letter ij.2)
  | .inr (.inr (.inr _)) => P.x r 0 + P.x r 1

def weakCap : WeakFace → ℝ
  | .inl c => broadCap c
  | .inr (.inl _) => 145 / 100
  | .inr (.inr (.inl _)) => 1 / 1000
  | .inr (.inr (.inr _)) => 601 / 1000

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {w : Word} {ω : Ω} (Q : Tube B hB 2 w ω)
local notation "G" => fixedPath B hB 2 w ω
include Q

theorem weak_box_of_faces {t : ℝ≥0}
    (h : ∀ s ≤ t, ∀ c, weakValue G (5000 + s) c ≤ weakCap c) :
    WeakBox G (5000 + t) := by
  have h_at (r : ℝ) (hr : r ∈ Icc (5000 : ℝ) (5000 + t)) (c : WeakFace) :
      weakValue G r c ≤ weakCap c := by
    have hd : 0 ≤ r - 5000 := sub_nonneg.mpr hr.1
    have hdt : (r - 5000).toNNReal ≤ t :=
      Real.toNNReal_le_iff_le_coe.mpr (by linarith only [hr.2])
    have hh := h (r - 5000).toNNReal hdt c
    rw [Real.coe_toNNReal _ hd, show 5000 + (r - 5000) = r by ring] at hh
    exact hh
  have R0 : BroadBox G 5000 := (weak_start_box Q).global
  have hglobal : ∀ s : ℝ≥0, s ≤ 5000 + t → ∀ c,
      broadValue G s c ≤ broadCap c := by
    intro s hs c
    have hsR : (s : ℝ) ≤ 5000 + t := by exact_mod_cast hs
    by_cases hs0 : (s : ℝ) ≤ 5000
    · exact R0.faces ⟨s.coe_nonneg, hs0⟩ c
    · exact h_at s ⟨(not_le.mp hs0).le, hsR⟩ (.inl c)
  refine ⟨broad_box_of_faces hglobal, ?_, ?_⟩
  · intro r hr i j hi hj
    let i2 : Fin 2 := ⟨i.val, hi⟩
    let j2 : Fin 2 := ⟨j.val, hj⟩
    have hei : letter i2 = i := by apply Fin.ext; rfl
    have hej : letter j2 = j := by apply Fin.ext; rfl
    have hl := h_at r hr (.inr (.inr (.inl (i2, j2))))
    have hu := h_at r hr (.inr (.inl (i2, j2)))
    change -(G).W r (letter i2) (letter j2) ≤ 1 / 1000 at hl
    change (G).W r (letter i2) (letter j2) ≤ 145 / 100 at hu
    rw [hei, hej] at hl hu
    exact ⟨by linarith only [hl], hu⟩
  · intro r hr
    exact h_at r hr (.inr (.inr (.inr ())))

/-- Every rehearsal enclosure follows from the original native tube.
The finite-face continuation argument adds no physical stopping rule. -/
theorem weak_preparation_box {t : ℝ} (ht : t ∈ Icc (5000 : ℝ) 14000) : WeakBox G t := by
  let T : ℝ≥0 := (t - 5000).toNNReal
  have hT : (T : ℝ) = t - 5000 := Real.coe_toNNReal _ (sub_nonneg.mpr ht.1)
  have hc (c : WeakFace) : Continuous (fun s : ℝ≥0 ↦ weakValue G (5000 + s) c) := by
    rcases c with c | (⟨i, j⟩ | (⟨i, j⟩ | u))
    · exact (broadValue_continuous G c).comp (by fun_prop)
    · unfold weakValue PhysicalGlobalData.W mindRelation
      fun_prop
    · unfold weakValue PhysicalGlobalData.W mindRelation
      fun_prop
    · unfold weakValue PhysicalGlobalData.x mindActivity
      fun_prop
  have R0 : BroadBox G 5000 := (weak_start_box Q).global
  have h0 (c : WeakFace) : weakValue G (5000 + (0 : ℝ≥0)) c ≤ weakCap c := by
    simp only [NNReal.coe_zero, add_zero]
    rcases c with c | (⟨i, j⟩ | (⟨i, j⟩ | u))
    · exact R0.faces (by norm_num) c
    · have hh := (weak_start_relations Q (letter i) (letter j) i.isLt j.isLt).2
      change (G).W 5000 (letter i) (letter j) ≤ 145 / 100
      linarith only [hh]
    · have hh := (weak_start_relations Q (letter i) (letter j) i.isLt j.isLt).1
      change -(G).W 5000 (letter i) (letter j) ≤ 1 / 1000
      linarith only [hh]
    · have hA := (weak_start_filters Q 0 (by norm_num)).1
      have hB' := (weak_start_filters Q 1 (by norm_num)).1
      change (G).x 5000 0 + (G).x 5000 1 ≤ 601 / 1000
      linarith only [hA, hB']
  have hall := continuous_prefix_barrier (T := T)
    (fun s c ↦ weakValue G (5000 + s) c) weakCap hc h0 (by
      intro v hv hprefix s hs c
      have Rs := weak_box_of_faces Q (fun r hr d ↦ hprefix r (hr.trans hs) d)
      have hsT : (s : ℝ) ≤ T := by exact_mod_cast hs.trans hv
      have hsW : 5000 + (s : ℝ) ∈ Icc (5000 : ℝ) 14000 :=
        ⟨by linarith only [s.coe_nonneg],
          by rw [hT] at hsT; linarith only [hsT, ht.2]⟩
      have hout := box_outside Q
        ⟨by linarith only [hsW.1], hsW.2.trans (by norm_num [horizon])⟩ Rs.global
      rcases c with (⟨i, j⟩ | (⟨i, j⟩ | (⟨i, j⟩ | i))) |
        (⟨i, j⟩ | (⟨i, j⟩ | u))
      · exact weak_all_upper Q hsW Rs i j
      · change -(G).W (5000 + (s : ℝ)) i j < 401 / 100
        linarith only [weak_all_lower Q hsW Rs i j]
      · change (if 2 ≤ i.val then (G).W (5000 + (s : ℝ)) i j else 0) < 1 / 10 ^ 6
        split_ifs with hi
        · exact weak_outside_upper Q hsW Rs i hi j
        · norm_num
      · change (if 2 ≤ i.val then (G).x (5000 + (s : ℝ)) i else 0) < 1 / 100
        split_ifs with hi
        · exact (hout.2 (5000 + s) ⟨by positivity, le_rfl⟩ i hi).1.trans_lt
            (by norm_num [innovationAllowance, deliveryAmplitude])
        · norm_num
      · exact (weak_AB_improved Q hsW Rs (letter i) (letter j) i.isLt j.isLt).2
      · change -(G).W (5000 + (s : ℝ)) (letter i) (letter j) < 1 / 1000
        have hh := (weak_AB_improved Q hsW Rs (letter i) (letter j) i.isLt j.isLt).1
        linarith only [hh]
      · exact (weak_total_improved Q hsW Rs).trans (by norm_num [weakCap]))
  have hh := weak_box_of_faces Q (t := T) (fun s hs c ↦ (hall s hs c).le)
  rw [hT, show 5000 + (t - 5000) = t by ring] at hh
  exact hh

end
end MindFormal.A617PaperConsumers.Formation
