import MindFormal.Example.A705SupportPrograms.SharedFormQuery

set_option linter.style.header false
set_option linter.style.longLine false

/-! The query box's faces and closure through the horizon `14018.3`, given the preparation's
block size `Bb`, tolerance `τ`, activity cap `X` with `8.3 cb + 10⁻⁴ < τ`, and a target cap
`X - .001` inside the box. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The block's drift allowance during the queries. -/
def qcb (Bb τ X : ℝ) : ℝ :=
  1 / 10000 * (45 / 100) * (517 / 1000 + (Bb + τ) * (2 * X)) + 99 / 10000 * X * (45 / 100 + Bb + τ)

variable (G : PhysicalGlobalData 6 2 Unit Unit)
  (hdata : G.data = canonicalPresenceData (mind amplitude).drift)
  (hreads : G.reads = (mind amplitude).reads)
  (hstart : G.state 0 = (A617PaperConsumers.Formation.start : PhysicalState 6 2 Unit Unit).val)
  (hcell : ∀ k < cellCount, ∀ r ∈ Icc ((k : ℝ) / 100) ((k + 1 : ℝ) / 100), ∀ i : Fin 6,
    |G.driver r.toNNReal (actRow i) - G.driver ((k : ℝ) / 100).toNNReal (actRow i)| ≤ 5 / 10 ^ 8)
  (htube : ∀ r ∈ Icc (0 : ℝ) (140183 / 10), ∀ d : RelVal, |G.driver r.toNNReal (relValRow d)| ≤ 1 / 20000)
  (hside : ∀ s ∈ Icc (0 : ℝ) (140183 / 10), ∀ i : Fin 6, 2 ≤ i.val → G.input s i = 0)
  {Bb : ℝ} (Q : QueryEntry G Bb)

set_option maxHeartbeats 2000000 in
-- The face cases expand the error and trace products.
include hdata hreads hstart hcell htube hside Q in
/-- Every face of the query box is strict. -/
theorem query_faces {τ X t : ℝ} (hBb : 0 ≤ Bb) (hBb' : Bb ≤ 41 / 10) (hτ : 0 < τ) (hτ' : τ ≤ 1 / 4)
    (hX : X ≤ 45 / 100) (hXl : 1 / 100 ≤ X) (hcond : 83 / 10 * qcb Bb τ X + 1 / 10 ^ 4 < τ)
    (ht : t ∈ Icc (14010 : ℝ) (140183 / 10)) (R : QueryBox G τ X t)
    (htarg : ∀ r ∈ Ioo 14010 t, ∀ i : Fin 6, i.val < 2 → G.target i r ≤ X - 1 / 1000) :
    (∀ i j, |G.W t i j - G.W 14010 i j| < qtol τ i j) ∧ (∀ i : Fin 6, 2 ≤ i.val → G.x t i < 1 / 1000) ∧
    (∀ i : Fin 6, i.val < 2 → G.x t i < X) := by
  obtain ⟨hpulse, -, hsidex, htr, hWb⟩ := query_facts G hdata hreads hstart hcell hside Q hX ht R
  have hz := zq_le
  have hzq0 : 0 ≤ zq := by unfold zq; have := zAct_pos; positivity
  have hx (s : ℝ) (k : Fin 6) : 0 ≤ G.x s k := (G.realPath s).property.1 k
  have hr (s : ℝ) (k : Fin 6) : 0 ≤ G.r s k () := (G.realPath s).property.2 k ()
  have hH : t ≤ 140183 / 10 := ht.2
  have hsI (s : ℝ) (hs : s ∈ Ioo 14010 t) : s ∈ Icc 14010 t := ⟨hs.1.le, hs.2.le⟩
  have hsH (s : ℝ) (hs : s ∈ Ioo 14010 t) : s ∈ Icc (0 : ℝ) (140183 / 10) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  -- the products of links and activities
  have hprod (s : ℝ) (hs : s ∈ Ioo 14010 t) (i k : Fin 6) :
      |G.W s i k * G.x s k| ≤ (if i.val < 2 ∧ k.val < 2 then Bb + τ else 43 / 10) *
        (if k.val < 2 then X else zq) := by
    rw [abs_mul, abs_of_nonneg (hx s k)]
    apply mul_le_mul (hWb s (hsI s hs) i k) _ (hx s k) (by split_ifs <;> linarith)
    split_ifs with hk
    · exact R.act s (hsI s hs) k hk
    · exact (hsidex s (hsI s hs) k (by omega)).1
  -- the `A`/`B` and side errors
  have hEab (s : ℝ) (hs : s ∈ Ioo 14010 t) (i : Fin 6) (hi : i.val < 2) :
      |actualError G i s| ≤ 517 / 1000 + (Bb + τ) * (2 * X) := by
    rw [form_error G hdata, sum_six]
    have hD : 0 ≤ A617PaperConsumers.Formation.drive (G.input s i) (G.pulse s i) (G.v s i) ∧
        A617PaperConsumers.Formation.drive (G.input s i) (G.pulse s i) (G.v s i) ≤ 1 / 2 + 1 / 100 + 5 / 10 ^ 6 := by
      rcases Q.input s ⟨hs.1.le, hs.2.le.trans ht.2⟩ i hi with hu | hu
      · have := ab_drive G hdata hstart hcell htube hside (hsH s hs) i hu le_rfl
        constructor <;> linarith [this.1, this.2]
      · have := ab_drive G hdata hstart hcell htube hside (hsH s hs) i hu (by norm_num)
        constructor <;> linarith [this.1, this.2]
    have a0 := abs_le.mp (hprod s hs i 0); have a1 := abs_le.mp (hprod s hs i 1)
    have a2 := abs_le.mp (hprod s hs i 2); have a3 := abs_le.mp (hprod s hs i 3)
    have a4 := abs_le.mp (hprod s hs i 4); have a5 := abs_le.mp (hprod s hs i 5)
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.ofNat_pos, hi, true_and, ite_true,
      show ¬ ((3 : Fin 6).val < 2) by decide,
      show ¬ ((4 : Fin 6).val < 2) by decide, show ¬ ((5 : Fin 6).val < 2) by decide, and_false, ite_false,
      Nat.one_lt_two, lt_self_iff_false] at a0 a1 a2 a3 a4 a5
    rw [abs_le]; constructor <;> nlinarith
  have hEs (s : ℝ) (hs : s ∈ Ioo 14010 t) (i : Fin 6) (hi : 2 ≤ i.val) : |actualError G i s| ≤ 39 / 10 := by
    rw [form_error G hdata, sum_six, hside s (hsH s hs) i hi, hpulse s ⟨by linarith [hs.1], hs.2.le⟩ i hi,
      drive_zero_zero]
    have a0 := abs_le.mp (hprod s hs i 0); have a1 := abs_le.mp (hprod s hs i 1)
    have a2 := abs_le.mp (hprod s hs i 2); have a3 := abs_le.mp (hprod s hs i 3)
    have a4 := abs_le.mp (hprod s hs i 4); have a5 := abs_le.mp (hprod s hs i 5)
    have hi' : ¬ i.val < 2 := by omega
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.ofNat_pos, hi', false_and, ite_true,
      show ¬ ((3 : Fin 6).val < 2) by decide,
      show ¬ ((4 : Fin 6).val < 2) by decide, show ¬ ((5 : Fin 6).val < 2) by decide, ite_false,
      Nat.one_lt_two, lt_self_iff_false] at a0 a1 a2 a3 a4 a5
    rw [abs_le]; constructor <;> nlinarith
  -- the drift bound for each relation
  have hdrift (s : ℝ) (hs : s ∈ Ioo 14010 t) (i j : Fin 6) :
      |(1 / 100) * ((1 / 100) * G.r s j () * actualError G i s + (99 / 100) * G.x s i * (G.r s j () - G.W s i j))| ≤
        (if i.val < 2 ∧ j.val < 2 then qcb Bb τ X else if i.val < 2 then 2 / 100 else 2 / 10 ^ 4) := by
    have hrj := htr s (hsI s hs) j
    have hWij := abs_le.mp (hWb s (hsI s hs) i j)
    split_ifs at hWij ⊢ with hAB hA
    · have hE := abs_le.mp (hEab s hs i hAB.1)
      have hxi := R.act s (hsI s hs) i hAB.1
      have p1 := abs_le.mp (show |G.r s j () * actualError G i s| ≤ 45 / 100 * (517 / 1000 + (Bb + τ) * (2 * X)) by
        rw [abs_mul, abs_of_nonneg (hr s j)]
        exact mul_le_mul hrj (hEab s hs i hAB.1) (abs_nonneg _) (by norm_num))
      have p2 := abs_le.mp (show |G.x s i * (G.r s j () - G.W s i j)| ≤ X * (45 / 100 + (Bb + τ)) by
        rw [abs_mul, abs_of_nonneg (hx s i)]
        exact mul_le_mul hxi (by rw [abs_le]; constructor <;> linarith [hr s j]) (abs_nonneg _) (by linarith))
      unfold qcb
      rw [abs_le]; constructor <;> nlinarith
    · have hj : 2 ≤ j.val := by omega
      have hrj' := (hsidex s (hsI s hs) j hj).2
      have hxi := R.act s (hsI s hs) i hA
      have p1 := abs_le.mp (show |G.r s j () * actualError G i s| ≤ zq * (517 / 1000 + (41 / 10 + 1 / 4) * (2 * (45 / 100))) by
        rw [abs_mul, abs_of_nonneg (hr s j)]
        refine mul_le_mul hrj' ((hEab s hs i hA).trans ?_) (abs_nonneg _) hzq0
        nlinarith)
      have p2 := abs_le.mp (show |G.x s i * (G.r s j () - G.W s i j)| ≤ 45 / 100 * (zq + 43 / 10) by
        rw [abs_mul, abs_of_nonneg (hx s i)]
        exact mul_le_mul (hxi.trans hX) (by rw [abs_le]; constructor <;> linarith [hr s j]) (abs_nonneg _) (by norm_num))
      rw [abs_le]; constructor <;> nlinarith
    · have hi : 2 ≤ i.val := by omega
      have hxi := (hsidex s (hsI s hs) i hi).1
      have p1 := abs_le.mp (show |G.r s j () * actualError G i s| ≤ 45 / 100 * (39 / 10) by
        rw [abs_mul, abs_of_nonneg (hr s j)]
        exact mul_le_mul hrj (hEs s hs i hi) (abs_nonneg _) (by norm_num))
      have p2 := abs_le.mp (show |G.x s i * (G.r s j () - G.W s i j)| ≤ zq * (45 / 100 + 43 / 10) by
        rw [abs_mul, abs_of_nonneg (hx s i)]
        exact mul_le_mul hxi (by rw [abs_le]; constructor <;> linarith [hr s j]) (abs_nonneg _) hzq0)
      rw [abs_le]; constructor <;> nlinarith
  refine ⟨fun i j ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hB : 0 ≤ (if i.val < 2 ∧ j.val < 2 then qcb Bb τ X else if i.val < 2 then 2 / 100 else 2 / 10 ^ 4) := by
      split_ifs
      · unfold qcb; positivity
      · norm_num
      · norm_num
    have hu := const_up G hdata htube (by norm_num) ht.1 hH i j _ _ hB le_rfl
      (fun s hs _ ↦ (abs_le.mp (hdrift s hs i j)).2)
    have hl := const_lo G hdata htube (by norm_num) ht.1 hH i j _ _ hB le_rfl
      (fun s hs _ ↦ (abs_le.mp (hdrift s hs i j)).1)
    have hT : t - 14010 ≤ 83 / 10 := by linarith [ht.2]
    have ht0 : 0 ≤ t - 14010 := by linarith [ht.1]
    unfold qtol
    rw [abs_lt]
    split_ifs at hu hl ⊢ with hAB hA
    · have hq : 0 ≤ qcb Bb τ X := by unfold qcb; positivity
      have := mul_le_mul_of_nonneg_left hT hq
      constructor <;> nlinarith
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  · have := (hsidex t ⟨ht.1, le_rfl⟩ i hi).1; linarith
  · have hν : G.data.activity.ν = 100 := (physical_constants G hdata).1
    have hb := restarted_level G i (h := X - 1 / 1000) (c := 14010) (t := t) (δ := 2 / 10 ^ 4) (by norm_num) ht.1
      (fun q hq ↦ late_noise G hcell (by norm_num) ⟨hq.1, by linarith [hq.2, ht.2]⟩ i)
      (fun q hq ↦ htarg q hq i hi)
    rw [hν, show mindActivity (G.state t) i = G.x t i from rfl,
      show mindActivity (G.state 14010) i = G.x 14010 i from rfl] at hb
    have hE1 : Real.exp (-100 * (t - 14010)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    have hE0 := Real.exp_pos (-100 * (t - 14010))
    have h0 := Q.act0 i hi
    nlinarith [mul_le_mul_of_nonneg_left h0 hE0.le, hx 14010 i]

abbrev QueryFace := (Fin 6 × Fin 6) ⊕ (Fin 6 × Fin 6) ⊕ Fin 6 ⊕ Fin 6

def queryFaceValue (G : PhysicalGlobalData 6 2 Unit Unit) (s : ℝ≥0) : QueryFace → ℝ
  | .inl (i, j) => G.W (14010 + s) i j - G.W 14010 i j
  | .inr (.inl (i, j)) => G.W 14010 i j - G.W (14010 + s) i j
  | .inr (.inr (.inl i)) => if 2 ≤ i.val then G.x (14010 + s) i else 0
  | .inr (.inr (.inr i)) => if i.val < 2 then G.x (14010 + s) i else 0

def queryFaceCap (τ X : ℝ) : QueryFace → ℝ
  | .inl (i, j) => qtol τ i j
  | .inr (.inl (i, j)) => qtol τ i j
  | .inr (.inr (.inl _)) => 1 / 1000
  | .inr (.inr (.inr _)) => X

theorem query_box_of_faces {τ X : ℝ} {t : ℝ≥0}
    (h : ∀ s ≤ t, ∀ c, queryFaceValue G s c ≤ queryFaceCap τ X c) : QueryBox G τ X (14010 + t) := by
  have hs (r : ℝ) (hr : r ∈ Icc 14010 (14010 + (t : ℝ))) : (r - 14010).toNNReal ≤ t :=
    Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2])
  have hc (r : ℝ) (hr : r ∈ Icc 14010 (14010 + (t : ℝ))) : 14010 + (((r - 14010).toNNReal : ℝ≥0) : ℝ) = r := by
    rw [Real.coe_toNNReal _ (by linarith [hr.1])]; ring
  refine ⟨fun r hr i j ↦ ?_, fun r hr i hi ↦ ?_, fun r hr i hi ↦ ?_⟩
  · have h1 := h _ (hs r hr) (.inl (i, j))
    have h2 := h _ (hs r hr) (.inr (.inl (i, j)))
    simp only [queryFaceValue, queryFaceCap, hc r hr] at h1 h2
    rw [abs_le]; constructor <;> linarith
  · have hh := h _ (hs r hr) (.inr (.inr (.inl i)))
    simp only [queryFaceValue, queryFaceCap, hc r hr, hi, ite_true] at hh
    exact hh
  · have hh := h _ (hs r hr) (.inr (.inr (.inr i)))
    simp only [queryFaceValue, queryFaceCap, hc r hr, hi, ite_true] at hh
    exact hh

include hdata hreads hstart hcell htube hside Q in
/-- The query box holds through the horizon, given the preparation's target cap. -/
theorem query_box {τ X : ℝ} (hBb : 0 ≤ Bb) (hBb' : Bb ≤ 41 / 10) (hτ : 0 < τ) (hτ' : τ ≤ 1 / 4)
    (hX : X ≤ 45 / 100) (hXl : 1 / 100 ≤ X) (hcond : 83 / 10 * qcb Bb τ X + 1 / 10 ^ 4 < τ)
    (htarg : ∀ t ∈ Icc (14010 : ℝ) (140183 / 10), QueryBox G τ X t →
      ∀ r ∈ Ioo 14010 t, ∀ i : Fin 6, i.val < 2 → G.target i r ≤ X - 1 / 1000) :
    QueryBox G τ X (140183 / 10) := by
  let T : ℝ≥0 := 83 / 10
  have hcont (c : QueryFace) : Continuous (fun s : ℝ≥0 ↦ queryFaceValue G s c) := by
    rcases c with ⟨i, j⟩ | (⟨i, j⟩ | (i | i))
    · unfold queryFaceValue PhysicalGlobalData.W mindRelation; fun_prop
    · unfold queryFaceValue PhysicalGlobalData.W mindRelation; fun_prop
    · by_cases hi : 2 ≤ i.val
      · simp only [queryFaceValue, hi, ite_true]; unfold PhysicalGlobalData.x mindActivity; fun_prop
      · simp only [queryFaceValue, hi, ite_false]; fun_prop
    · by_cases hi : i.val < 2
      · simp only [queryFaceValue, hi, ite_true]; unfold PhysicalGlobalData.x mindActivity; fun_prop
      · simp only [queryFaceValue, hi, ite_false]; fun_prop
  have hqt (i j : Fin 6) : 0 ≤ qtol τ i j := by unfold qtol; split_ifs <;> linarith
  have h0 (c : QueryFace) : queryFaceValue G 0 c ≤ queryFaceCap τ X c := by
    rcases c with ⟨i, j⟩ | (⟨i, j⟩ | (i | i))
    · simp only [queryFaceValue, queryFaceCap, NNReal.coe_zero, add_zero, sub_self]; exact hqt i j
    · simp only [queryFaceValue, queryFaceCap, NNReal.coe_zero, add_zero, sub_self]; exact hqt i j
    · simp only [queryFaceValue, queryFaceCap, NNReal.coe_zero, add_zero]
      split_ifs with hi
      · have := (Q.side0 i hi).1; have : zAct ≤ 52 / 10 ^ 8 := by norm_num [zAct]
        linarith
      · norm_num
    · simp only [queryFaceValue, queryFaceCap, NNReal.coe_zero, add_zero]
      split_ifs with hi
      · have := Q.act0 i hi; linarith
      · linarith
  have hall := continuous_prefix_barrier (T := T) (fun s c ↦ queryFaceValue G s c) (queryFaceCap τ X) hcont h0
    (fun t ht hprefix s hs c ↦ by
      have R := query_box_of_faces G (t := s) (fun q hq c ↦ hprefix q (hq.trans hs) c)
      have hse : (14010 : ℝ) + s ∈ Icc (14010 : ℝ) (140183 / 10) := ⟨by linarith [s.coe_nonneg], by
        have : (s : ℝ) ≤ T := by exact_mod_cast hs.trans ht
        change (s : ℝ) ≤ ((83 / 10 : ℝ≥0) : ℝ) at this
        norm_num at this
        linarith⟩
      obtain ⟨hW, hq, ha⟩ := query_faces G hdata hreads hstart hcell htube hside Q hBb hBb' hτ hτ' hX hXl hcond hse R
        (htarg _ hse R)
      rcases c with ⟨i, j⟩ | (⟨i, j⟩ | (i | i))
      · change G.W (14010 + s) i j - G.W 14010 i j < qtol τ i j; linarith [(abs_lt.mp (hW i j)).2]
      · change G.W 14010 i j - G.W (14010 + s) i j < qtol τ i j; linarith [(abs_lt.mp (hW i j)).1]
      · change (if 2 ≤ i.val then G.x (14010 + s) i else 0) < 1 / 1000
        split_ifs with hi
        · exact hq i hi
        · norm_num
      · change (if i.val < 2 then G.x (14010 + s) i else 0) < X
        split_ifs with hi
        · exact ha i hi
        · linarith)
  have hb := query_box_of_faces G (t := T) (fun s hs c ↦ (hall s hs c).le)
  have hT : (14010 : ℝ) + (T : ℝ) = 140183 / 10 := by norm_num [T]
  rw [hT] at hb
  exact hb

end
end MindFormal.A705SupportPrograms.Shared
