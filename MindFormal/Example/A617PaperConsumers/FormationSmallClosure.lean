import MindFormal.Example.A617PaperConsumers.FormationSmallFaces

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

abbrev SmallFace := BroadFace ⊕ ((Fin 2 × Fin 2) ⊕ Unit)

def smallValue (P : PhysicalGlobalData 6 2 Unit Unit) (r : ℝ) : SmallFace → ℝ
  | .inl c => broadValue P r c
  | .inr (.inl ij) => P.W r (letter ij.1) (letter ij.2)
  | .inr (.inr _) => P.x r 0 + P.x r 1

def smallCap (c : ℝ) : SmallFace → ℝ
  | .inl k => broadCap k
  | .inr (.inl _) => 34 / 100
  | .inr (.inr _) => c

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω

theorem small_box_of_faces {a c : ℝ} (ha : 0 ≤ a) (E : SmallSeed G a) {t : ℝ≥0}
    (h : ∀ s ≤ t, ∀ k, smallValue G (a + s) k ≤ smallCap c k) :
    SmallBox G a (a + t) c := by
  have h_at (r : ℝ) (hr : r ∈ Icc a (a + t)) (k : SmallFace) :
      smallValue G r k ≤ smallCap c k := by
    have hd : 0 ≤ r - a := sub_nonneg.mpr hr.1
    have hdt : (r - a).toNNReal ≤ t :=
      Real.toNNReal_le_iff_le_coe.mpr (by linarith only [hr.2])
    have hh := h (r - a).toNNReal hdt k
    rw [Real.coe_toNNReal _ hd, show a + (r - a) = r by ring] at hh
    exact hh
  have hcoe : (a.toNNReal : ℝ) = a := Real.coe_toNNReal _ ha
  have hglobal : ∀ s : ℝ≥0, s ≤ a.toNNReal + t → ∀ k,
      broadValue G s k ≤ broadCap k := by
    intro s hs k
    have hsR : (s : ℝ) ≤ a + t := by
      have hh : (s : ℝ) ≤ (a.toNNReal : ℝ) + t := by exact_mod_cast hs
      simpa only [hcoe] using hh
    by_cases hsa : (s : ℝ) ≤ a
    · exact E.global.faces ⟨s.coe_nonneg, hsa⟩ k
    · exact h_at s ⟨(not_le.mp hsa).le, hsR⟩ (.inl k)
  have hbox : BroadBox G (a + t) := by
    simpa only [NNReal.coe_add, hcoe] using broad_box_of_faces hglobal
  refine ⟨hbox, ?_, ?_⟩
  · intro r hr i j hi hj
    let i2 : Fin 2 := ⟨i.val, hi⟩
    let j2 : Fin 2 := ⟨j.val, hj⟩
    have hei : letter i2 = i := by apply Fin.ext; rfl
    have hej : letter j2 = j := by apply Fin.ext; rfl
    have hh := h_at r hr (.inr (.inl (i2, j2)))
    change (G).W r (letter i2) (letter j2) ≤ 34 / 100 at hh
    simpa only [hei, hej] using hh
  · intro r hr
    exact h_at r hr (.inr (.inr ()))

include Q

/-- Finite-face continuation for both small-link phases. Its two
comparison premises are proved from the corresponding calendar below. -/
theorem small_phase_box {a t c : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ horizon)
    (E : SmallSeed G a) (_hc : 0 ≤ c - 1 / 1000)
    (hstart : (G).x a 0 + (G).x a 1 ≤ c - 1 / 1000)
    (hu : ∀ r ∈ Icc a t, ∀ i : Fin 6, i.val < 2 → (G).input r i ≤ 1 / 2)
    (hT : ∀ s ∈ Icc a t, ∀ _R : SmallBox G a s c, ∀ r ∈ Ioo a s,
      (G).target 0 r + (G).target 1 r ≤ c - 1 / 1000)
    (hDose : ∀ s ∈ Icc a t, ∀ _R : SmallBox G a s c,
      (∫ r in a..s, (G).x r 0 + (G).x r 1) ≤ 3 / 10) : SmallBox G a t c := by
  let T : ℝ≥0 := (t - a).toNNReal
  have hTcoe : (T : ℝ) = t - a := Real.coe_toNNReal _ (sub_nonneg.mpr hat)
  have hcont (k : SmallFace) : Continuous (fun s : ℝ≥0 ↦ smallValue G (a + s) k) := by
    rcases k with k | (⟨i, j⟩ | u)
    · exact (broadValue_continuous G k).comp (by fun_prop)
    · unfold smallValue PhysicalGlobalData.W mindRelation
      fun_prop
    · unfold smallValue PhysicalGlobalData.x mindActivity
      fun_prop
  have h0 (k : SmallFace) : smallValue G (a + (0 : ℝ≥0)) k ≤ smallCap c k := by
    simp only [NNReal.coe_zero, add_zero]
    rcases k with k | (⟨i, j⟩ | u)
    · exact E.global.faces ⟨ha, le_rfl⟩ k
    · exact (E.upper (letter i) (letter j) i.isLt j.isLt).trans (by norm_num [smallCap])
    · change (G).x a 0 + (G).x a 1 ≤ c
      linarith only [hstart]
  have hall := continuous_prefix_barrier (T := T)
    (fun s k ↦ smallValue G (a + s) k) (smallCap c) hcont h0 (by
      intro v hv hprefix s hs k
      have Rs := small_box_of_faces ha E (fun r hr d ↦ hprefix r (hr.trans hs) d)
      have hsT : (s : ℝ) ≤ T := by exact_mod_cast hs.trans hv
      have hsphase : a + (s : ℝ) ∈ Icc a t :=
        ⟨by linarith only [s.coe_nonneg],
          by rw [hTcoe] at hsT; linarith only [hsT]⟩
      have hsH : a + (s : ℝ) ≤ horizon := hsphase.2.trans ht
      have hdose := hDose _ hsphase Rs
      have hu' := fun r (hr : r ∈ Icc a (a + s)) i hi ↦
        hu r ⟨hr.1, hr.2.trans hsphase.2⟩ i hi
      have hout := box_outside Q ⟨ha.trans hsphase.1, hsH⟩ Rs.global
      rcases k with (⟨i, j⟩ | (⟨i, j⟩ | (⟨i, j⟩ | i))) | (⟨i, j⟩ | u)
      · change (G).W (a + (s : ℝ)) i j < 401 / 100
        by_cases hi : i.val < 2
        · by_cases hj : j.val < 2
          · exact (Rs.upper _ ⟨hsphase.1, le_rfl⟩ i j hi hj).trans_lt (by norm_num)
          · exact (box_quiet_columns Q ⟨ha.trans hsphase.1, hsH⟩ Rs.global i j (by omega)).trans
              (by norm_num)
        · exact (small_outside_upper Q ha hsphase.1 hsH E Rs hdose i (by omega) j).trans
            (by norm_num)
      · change -(G).W (a + (s : ℝ)) i j < 401 / 100
        linarith only [small_all_lower Q ha hsphase.1 hsH E Rs hdose i j]
      · change (if 2 ≤ i.val then (G).W (a + (s : ℝ)) i j else 0) < 1 / 10 ^ 6
        split_ifs with hi
        · exact small_outside_upper Q ha hsphase.1 hsH E Rs hdose i hi j
        · norm_num
      · change (if 2 ≤ i.val then (G).x (a + (s : ℝ)) i else 0) < 1 / 100
        split_ifs with hi
        · exact (hout.2 _ ⟨ha.trans hsphase.1, le_rfl⟩ i hi).1.trans_lt
            (by norm_num [innovationAllowance, deliveryAmplitude])
        · norm_num
      · exact small_AB_upper Q ha hsphase.1 hsH E Rs hdose
          hu' (letter i) (letter j) i.isLt j.isLt
      · have hcν := (physical_constants deliveryAmplitude fixedNoise delivery_pos
          fixed_noise_pos B hB
          (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω).1
        have hh := activity_pair_cap_from G ha hsphase.1 hcν
          (fun r hr i ↦ Q.noise r ⟨hr.1, hr.2.trans hsH⟩ (.inr (.inl i))) hstart
          (fun r hr ↦ hT _ hsphase Rs r hr)
        change (G).x (a + (s : ℝ)) 0 + (G).x (a + (s : ℝ)) 1 < c
        norm_num [innovationAllowance, deliveryAmplitude] at hh
        linarith only [hh])
  have hh := small_box_of_faces ha E (t := T) (fun s hs k ↦ (hall s hs k).le)
  rw [hTcoe, show a + (t - a) = t by ring] at hh
  exact hh

end
end MindFormal.A617PaperConsumers.Formation
