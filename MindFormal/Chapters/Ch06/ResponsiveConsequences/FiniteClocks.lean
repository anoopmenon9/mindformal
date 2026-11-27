import MindFormal.Chapters.Ch06.ResponsiveConsequences.Jumps
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set
open scoped BigOperators

/-- SR5's three affine branches. A zero slope contributes only its entering
sign. The two other branches have the printed quotient endpoint. -/
theorem affine_halfline (L γ a t : ℝ) :
    L+γ*(t-a) ≤ 0 ↔
      (γ = 0 → L ≤ 0) ∧ (γ < 0 → a-L/γ ≤ t) ∧ (0 < γ → t ≤ a-L/γ) := by
  by_cases hz : γ = 0
  · simp [hz]
  have hid : γ*(a-L/γ) = γ*a-L := by field_simp
  rcases lt_or_gt_of_ne hz with hn | hp
  · simp only [hn,not_lt.mpr hn.le,hz,false_implies,true_implies,and_true,true_and]
    constructor <;> intro h
    · by_contra hh
      have hm := mul_lt_mul_of_neg_left (lt_of_not_ge hh) hn
      nlinarith
    · have hm := mul_le_mul_of_nonpos_left h hn.le
      nlinarith
  · simp only [hp,not_lt.mpr hp.le,hz,false_implies,true_implies,true_and]
    constructor <;> intro h
    · by_contra hh
      have hm := mul_lt_mul_of_pos_left (lt_of_not_ge hh) hp
      nlinarith
    · have hm := mul_le_mul_of_nonneg_left h hp.le
      nlinarith

/-- Finite arithmetic loss interval for all currently available reads.
The maximum and minimum are over actual quotient and segment endpoints;
no optimization over an unknown trajectory is left in this formula. -/
theorem finite_loss_interval {ι : Type*}
    (reads : Finset ι) (L γ : ι → ℝ) (a b : ℝ) :
    let lowerSet := insert a ((reads.filter (fun i ↦ γ i < 0)).image (fun i ↦ a-L i/γ i))
    let upperSet := insert b ((reads.filter (fun i ↦ 0 < γ i)).image (fun i ↦ a-L i/γ i))
    let left := lowerSet.max' (Finset.insert_nonempty _ _)
    let right := upperSet.min' (Finset.insert_nonempty _ _)
    (∀ t, (t ∈ Icc a b ∧ ∀ i ∈ reads, L i+γ i*(t-a) ≤ 0) ↔
      (∀ i ∈ reads, γ i = 0 → L i ≤ 0) ∧ t ∈ Icc left right) ∧
    ((∀ i ∈ reads, γ i = 0 → L i ≤ 0) → left ≤ right →
      IsLeast {t | t ∈ Icc a b ∧ ∀ i ∈ reads, L i+γ i*(t-a) ≤ 0} left) ∧
    ((∀ i ∈ reads, γ i = 0 → L i ≤ 0) → left ≤ right → left < b →
      IsLeast {t | t ∈ Ico a b ∧ ∀ i ∈ reads, L i+γ i*(t-a) ≤ 0} left) := by
  classical
  intro lowerSet upperSet left right
  have hlo : a ≤ left := Finset.le_max' lowerSet a (by simp [lowerSet])
  have hhi : right ≤ b := Finset.min'_le upperSet b (by simp [upperSet])
  have hl (t) : left ≤ t ↔ a ≤ t ∧ ∀ i ∈ reads, γ i < 0 → a-L i/γ i ≤ t := by
    change lowerSet.max' _ ≤ t ↔ _
    rw [Finset.max'_le_iff]
    simp only [lowerSet,Finset.mem_insert,Finset.mem_image,Finset.mem_filter]
    constructor
    · intro hh
      exact ⟨hh a (Or.inl rfl),fun i hi hn ↦ hh _ (Or.inr ⟨i,⟨hi,hn⟩,rfl⟩)⟩
    · rintro ⟨ha,hh⟩ z (rfl | ⟨i,⟨hi,hn⟩,rfl⟩)
      · exact ha
      · exact hh i hi hn
  have hu (t) : t ≤ right ↔ t ≤ b ∧ ∀ i ∈ reads, 0 < γ i → t ≤ a-L i/γ i := by
    change t ≤ upperSet.min' _ ↔ _
    rw [Finset.le_min'_iff]
    simp only [upperSet,Finset.mem_insert,Finset.mem_image,Finset.mem_filter]
    constructor
    · intro hh
      exact ⟨hh b (Or.inl rfl),fun i hi hn ↦ hh _ (Or.inr ⟨i,⟨hi,hn⟩,rfl⟩)⟩
    · rintro ⟨hb,hh⟩ z (rfl | ⟨i,⟨hi,hn⟩,rfl⟩)
      · exact hb
      · exact hh i hi hn
  have heq (t) : (t ∈ Icc a b ∧ ∀ i ∈ reads, L i+γ i*(t-a) ≤ 0) ↔
      (∀ i ∈ reads, γ i = 0 → L i ≤ 0) ∧ t ∈ Icc left right := by
    constructor
    · rintro ⟨ht,hh⟩
      refine ⟨fun i hi ↦ ((affine_halfline _ _ _ _).mp (hh i hi)).1,
        (hl t).mpr ⟨ht.1,?_⟩,(hu t).mpr ⟨ht.2,?_⟩⟩
      · exact fun i hi ↦ ((affine_halfline _ _ _ _).mp (hh i hi)).2.1
      · exact fun i hi ↦ ((affine_halfline _ _ _ _).mp (hh i hi)).2.2
    · rintro ⟨hz,ht⟩
      have h1 := (hl t).mp ht.1
      have h2 := (hu t).mp ht.2
      exact ⟨⟨h1.1,h2.1⟩,fun i hi ↦ (affine_halfline _ _ _ _).mpr
        ⟨hz i hi,h1.2 i hi,h2.2 i hi⟩⟩
  refine ⟨heq,?_,?_⟩
  · intro hz hfit
    exact ⟨(heq left).mpr ⟨hz,le_rfl,hfit⟩,fun t ht ↦ ((heq t).mp ht).2.1⟩
  · intro hz hfit hlast
    have hm := (heq left).mpr ⟨hz,le_rfl,hfit⟩
    exact ⟨⟨⟨hm.1.1,hlast⟩,hm.2⟩,fun t ht ↦
      ((heq t).mp ⟨⟨ht.1.1,ht.1.2.le⟩,ht.2⟩).2.1⟩

/-- Return is the finite union of the complementary strict half-intervals.
Availability is a finite set at this piece; a newly available read uses its
own entering value. Actual event values are tested separately below. -/
theorem finite_return_interval {ι : Type*} (reads : Finset ι)
    (L γ : ι → ℝ) (a t : ℝ) :
    (∃ i ∈ reads, 0 < L i+γ i*(t-a)) ↔
      ∃ i ∈ reads,
        (γ i = 0 ∧ 0 < L i) ∨
        (γ i < 0 ∧ t < a-L i/γ i) ∨
        (0 < γ i ∧ a-L i/γ i < t) := by
  have hs (i) : 0 < L i+γ i*(t-a) ↔
      (γ i = 0 ∧ 0 < L i) ∨ (γ i < 0 ∧ t < a-L i/γ i) ∨
        (0 < γ i ∧ a-L i/γ i < t) := by
    rw [← not_le,affine_halfline]
    rcases lt_trichotomy (γ i) 0 with hn | hz | hp
    · simp only [ne_of_lt hn,hn,not_lt.mpr hn.le,false_implies,true_implies,
        false_and,true_and,and_true,false_or,or_false,not_le]
    · simp [hz]
    · simp [hp,ne_of_gt hp,not_lt.mpr hp.le]
  simp_rw [hs]

/-- The full SR5 affine solution and recurrence, including the actual
post-jump value at every event. This uses only the complete profile hold. -/
theorem affine_profile (e L γ jump : ℕ → ℝ) (S : ℝ → ℝ)
    (piece : ∀ k t, t ∈ Ico (e k) (e (k+1)) → S t = L k+γ k*(t-e k))
    (enter : ∀ k, S (e k) = L k)
    (boundary : ∀ k, L (k+1) = L k+γ k*(e (k+1)-e k)+jump (k+1)) :
    (∀ k t, t ∈ Ico (e k) (e (k+1)) → S t = L k+γ k*(t-e k)) ∧
    (∀ k, L (k+1) = L k+γ k*(e (k+1)-e k)+jump (k+1)) ∧
    (∀ k, γ k ≠ 0 → L k+γ k*((e k-L k/γ k)-e k) = 0) ∧
    (∀ k, (0 < S (e k) ↔ 0 < L k) ∧ (S (e k) ≤ 0 ↔ L k ≤ 0)) := by
  refine ⟨piece,boundary,?_,fun k ↦ by rw [enter k]; exact ⟨Iff.rfl,Iff.rfl⟩⟩
  intro k hn
  field_simp
  ; ring

/-- Once all segment and post-jump candidates have been retained, their
finite minimum is the first loss (or the infimum for strict return).
Both directions of the candidate test are explicit, not an assumed time. -/
theorem finite_candidate_infimum (candidates : Finset ℝ) (hne : candidates.Nonempty)
    (times : Set ℝ)
    (lower : ∀ t ∈ times, ∃ c ∈ candidates, c ≤ t)
    (approach : ∀ c ∈ candidates, ∀ z, c < z → ∃ t ∈ times, t < z) :
    IsGLB times (candidates.min' hne) := by
  refine ⟨?_,?_⟩
  · intro t ht
    obtain ⟨c,hc,hct⟩ := lower t ht
    exact (Finset.min'_le candidates c hc).trans hct
  · intro z hz
    by_contra hn
    obtain ⟨t,ht,htz⟩ := approach _ (Finset.min'_mem candidates hne) z (lt_of_not_ge hn)
    exact (not_lt_of_ge (hz ht)) htz

end
end MindFormal.ResponsiveConsequences
