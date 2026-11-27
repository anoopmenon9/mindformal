import MindFormal.Chapters.Ch06.ResponsiveConsequences.FiniteClocks
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def lossLeft {ι : Type*} (reads : Finset ι) (L γ : ι → ℝ) (a : ℝ) : ℝ :=
  (insert a ((reads.filter (fun i ↦ γ i < 0)).image (fun i ↦ a-L i/γ i))).max'
    (Finset.insert_nonempty _ _)

def lossRight {ι : Type*} (reads : Finset ι) (L γ : ι → ℝ) (a b : ℝ) : ℝ :=
  (insert b ((reads.filter (fun i ↦ 0 < γ i)).image (fun i ↦ a-L i/γ i))).min'
    (Finset.insert_nonempty _ _)

/-- SR5: the actual loss is a finite minimum of explicit segment roots and
post-event tests. In particular H is tested with its actual post-jump state.
Every native/response event is an entering endpoint of its own segment. -/
theorem explicit_loss {ι : Type*} (segments : Finset ℕ) (reads : ℕ → Finset ι)
    (a b : ℕ → ℝ) (L γ : ℕ → ι → ℝ) (H : ℝ)
    (S : ι → ℝ → ℝ) (available : ℝ → Finset ι)
    (contained : ∀ k ∈ segments, 0 ≤ a k ∧ b k ≤ H)
    (cover : ∀ t ∈ Ico (0 : ℝ) H, ∃ k ∈ segments, t ∈ Ico (a k) (b k))
    (profile : ∀ k ∈ segments, ∀ t ∈ Ico (a k) (b k),
      available t = reads k ∧ ∀ i ∈ reads k, S i t = L k i+γ k i*(t-a k)) :
    let left := fun k ↦ lossLeft (reads k) (L k) (γ k) (a k)
    let right := fun k ↦ lossRight (reads k) (L k) (γ k) (a k) (b k)
    let valid := segments.filter (fun k ↦
      (∀ i ∈ reads k, γ k i = 0 → L k i ≤ 0) ∧ left k ≤ right k ∧ left k < b k)
    let candidates := valid.image left ∪
      (if 0 ≤ H ∧ ∀ i ∈ available H, S i H ≤ 0 then {H} else ∅)
    let times := {t | t ∈ Icc (0 : ℝ) H ∧ ∀ i ∈ available t, S i t ≤ 0}
    (∀ h : candidates.Nonempty, IsLeast times (candidates.min' h)) ∧
      (candidates = ∅ ↔ times = ∅) := by
  classical
  intro left right valid candidates times
  have local_test (k) := (finite_loss_interval (reads k) (L k) (γ k) (a k) (b k)).1
  change ∀ k, ∀ t, _ at local_test
  have at_left (k) (hk : k ∈ valid) : left k ∈ times := by
    obtain ⟨hk,hz,hfit,hlast⟩ := Finset.mem_filter.mp hk
    have hle : IsLeast {t | t ∈ Ico (a k) (b k) ∧
        ∀ i ∈ reads k, L k i+γ k i*(t-a k) ≤ 0} (left k) :=
      (finite_loss_interval (reads k) (L k) (γ k) (a k) (b k)).2.2 hz hfit hlast
    have hp := profile k hk _ hle.1.1
    refine ⟨⟨(contained k hk).1.trans hle.1.1.1,
      hle.1.1.2.le.trans (contained k hk).2⟩,?_⟩
    rw [hp.1]
    intro i hi; rw [hp.2 i hi]; exact hle.1.2 i hi
  have candidate_mem (c) (hc : c ∈ candidates) : c ∈ times := by
    rcases Finset.mem_union.mp hc with hc | hc
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hc
      exact at_left k hk
    · split_ifs at hc with hh
      · have he : c = H := Finset.mem_singleton.mp hc
        subst c; exact ⟨⟨hh.1,le_rfl⟩,hh.2⟩
      · simp at hc
  have lower (t) (ht : t ∈ times) : ∃ c ∈ candidates, c ≤ t := by
    by_cases he : t = H
    · subst t
      refine ⟨H,Finset.mem_union_right _ ?_,le_rfl⟩
      rw [ite_eq_left (show 0 ≤ H ∧ ∀ i ∈ available H, S i H ≤ 0 from ⟨ht.1.1,ht.2⟩)]
      exact Finset.mem_singleton_self H
    · obtain ⟨k,hk,hkt⟩ := cover t ⟨ht.1.1,lt_of_le_of_ne ht.1.2 he⟩
      have hp := profile k hk t hkt
      have hs : ∀ i ∈ reads k, L k i+γ k i*(t-a k) ≤ 0 := by
        intro i hi
        rw [← hp.2 i hi]
        exact ht.2 i (hp.1.symm ▸ hi)
      have htest := (local_test k t).mp ⟨⟨hkt.1,hkt.2.le⟩,hs⟩
      refine ⟨left k,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k,?_,rfl⟩),htest.2.1⟩
      exact Finset.mem_filter.mpr ⟨hk,htest.1,htest.2.1.trans htest.2.2,
        htest.2.1.trans_lt hkt.2⟩
  refine ⟨fun h ↦ ⟨candidate_mem _ (Finset.min'_mem _ h),fun t ht ↦ ?_⟩,?_⟩
  · obtain ⟨c,hc,hct⟩ := lower t ht
    exact (Finset.min'_le _ _ hc).trans hct
  · constructor
    · intro hc
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨c,hm,_⟩ := lower t ht
      simp [hc] at hm
    · intro ht
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc
      have hh := candidate_mem c hc
      simp [ht] at hh

/-- A strict affine return has an explicit infimum even when its first root
is not attained. The zero-slope and initially-positive cases are separate. -/
theorem strict_affine_candidate (L γ a b : ℝ) (hab : a < b) :
    let c := if 0 < L then a else a-L/γ
    let valid := 0 < L ∨ (0 < γ ∧ a-L/γ < b)
    ((∃ t ∈ Ico a b, 0 < L+γ*(t-a)) ↔ valid) ∧
    (valid → IsGLB {t | t ∈ Ico a b ∧ 0 < L+γ*(t-a)} c) := by
  intro c valid
  have hroot (hγ : γ ≠ 0) : γ*(a-L/γ-a) = -L := by field_simp; ring
  have lower (t) (ht : t ∈ Ico a b) (hp : 0 < L+γ*(t-a)) : c ≤ t := by
    by_cases hL : 0 < L
    · simpa only [c,ite_eq_left hL] using ht.1
    · have hγ : 0 < γ := by
        by_contra hn
        have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (sub_nonneg.mpr ht.1)
        linarith
      have hr := hroot hγ.ne'
      have hc : a-L/γ < t := by nlinarith
      simpa only [c,ite_eq_right hL] using hc.le
  have approach (hv : valid) (z) (hz : c < z) :
      ∃ t ∈ Ico a b, 0 < L+γ*(t-a) ∧ t < z := by
    by_cases hL : 0 < L
    · refine ⟨a,⟨le_rfl,hab⟩,by simpa using hL,?_⟩
      simpa only [c,ite_eq_left hL] using hz
    · obtain ⟨hγ,hrb⟩ := hv.resolve_left hL
      have har : a ≤ a-L/γ := by
        have hh := div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hL) hγ.le
        linarith
      have hrz : a-L/γ < z := by simpa only [c,ite_eq_right hL] using hz
      obtain ⟨t,hrt,ht⟩ := exists_between (lt_min hrb hrz)
      refine ⟨t,⟨har.trans hrt.le,(lt_min_iff.mp ht).1⟩,?_,(lt_min_iff.mp ht).2⟩
      have hh := mul_pos hγ (sub_pos.mpr hrt)
      have hr := hroot hγ.ne'
      nlinarith
  refine ⟨?_,fun hv ↦ ⟨fun t ht ↦ lower t ht.1 ht.2,?_⟩⟩
  · constructor
    · rintro ⟨t,ht,hp⟩
      by_cases hL : 0 < L
      · exact Or.inl hL
      · right
        have hγ : 0 < γ := by
          by_contra hn
          have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (sub_nonneg.mpr ht.1)
          linarith
        refine ⟨hγ,?_⟩
        have hr := hroot hγ.ne'
        have hrt : a-L/γ < t := by nlinarith
        exact hrt.trans ht.2
    · intro hv
      obtain ⟨t,ht,hp,_⟩ := approach hv (c+1) (by linarith)
      exact ⟨t,ht,hp⟩
  · intro z hz
    by_contra hn
    obtain ⟨t,ht,hp,htz⟩ := approach hv z (lt_of_not_ge hn)
    exact (not_lt_of_ge (hz ⟨ht,hp⟩)) htz

/-- All finite available reads and all native/response endpoints contribute
to the strict-return infimum. A root at a departing endpoint is excluded;
the actual post-event reserve at that endpoint is tested by its new piece. -/
theorem explicit_return {ι : Type*} (segments : Finset ℕ) (reads : ℕ → Finset ι)
    (a b : ℕ → ℝ) (L γ : ℕ → ι → ℝ) (H : ℝ)
    (S : ι → ℝ → ℝ) (available : ℝ → Finset ι)
    (contained : ∀ k ∈ segments, 0 ≤ a k ∧ b k ≤ H)
    (cover : ∀ t ∈ Ico (0 : ℝ) H, ∃ k ∈ segments, t ∈ Ico (a k) (b k))
    (profile : ∀ k ∈ segments, ∀ t ∈ Ico (a k) (b k),
      available t = reads k ∧ ∀ i ∈ reads k, S i t = L k i+γ k i*(t-a k)) :
    let pairs := segments.biUnion (fun k ↦ (reads k).image (fun i ↦ (k,i)))
    let valid := pairs.filter (fun p ↦ a p.1 < b p.1 ∧
      (0 < L p.1 p.2 ∨ (0 < γ p.1 p.2 ∧ a p.1-L p.1 p.2/γ p.1 p.2 < b p.1)))
    let candidate := fun p : ℕ×ι ↦ if 0 < L p.1 p.2 then a p.1
      else a p.1-L p.1 p.2/γ p.1 p.2
    let candidates := valid.image candidate ∪
      (if 0 ≤ H ∧ ∃ i ∈ available H, 0 < S i H then {H} else ∅)
    let times := {t | t ∈ Icc (0 : ℝ) H ∧ ∃ i ∈ available t, 0 < S i t}
    (∀ h : candidates.Nonempty, IsGLB times (candidates.min' h)) ∧
      (candidates = ∅ ↔ times = ∅) := by
  classical
  intro pairs valid candidate candidates times
  have pair_mem (k) (i) : (k,i) ∈ pairs ↔ k ∈ segments ∧ i ∈ reads k := by
    simp [pairs]
  have lift_local (k) (hk : k ∈ segments) (i) (hi : i ∈ reads k)
      (t) (ht : t ∈ Ico (a k) (b k)) (hp : 0 < L k i+γ k i*(t-a k)) : t ∈ times := by
    have hh := profile k hk t ht
    refine ⟨⟨(contained k hk).1.trans ht.1,ht.2.le.trans (contained k hk).2⟩,
      i,hh.1.symm ▸ hi,?_⟩
    rw [hh.2 i hi]; exact hp
  have lower (t) (ht : t ∈ times) : ∃ c ∈ candidates, c ≤ t := by
    by_cases he : t = H
    · subst t
      refine ⟨H,Finset.mem_union_right _ ?_,le_rfl⟩
      rw [ite_eq_left (show 0 ≤ H ∧ ∃ i ∈ available H, 0 < S i H from ⟨ht.1.1,ht.2⟩)]
      exact Finset.mem_singleton_self H
    · obtain ⟨k,hk,hkt⟩ := cover t ⟨ht.1.1,lt_of_le_of_ne ht.1.2 he⟩
      obtain ⟨i,hi,hsi⟩ := ht.2
      have hprof := profile k hk t hkt
      have hir : i ∈ reads k := hprof.1 ▸ hi
      rw [hprof.2 i hir] at hsi
      have hab := hkt.1.trans_lt hkt.2
      have hv := (strict_affine_candidate (L k i) (γ k i) (a k) (b k) hab).1.mp ⟨t,hkt,hsi⟩
      have hc := (strict_affine_candidate (L k i) (γ k i) (a k) (b k) hab).2 hv
      exact ⟨candidate (k,i),Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(k,i),Finset.mem_filter.mpr ⟨(pair_mem k i).mpr ⟨hk,hir⟩,hab,hv⟩,rfl⟩),hc.1 ⟨hkt,hsi⟩⟩
  have approach (c) (hc : c ∈ candidates) (z) (hcz : c < z) :
      ∃ t ∈ times, t < z := by
    rcases Finset.mem_union.mp hc with hc | hc
    · obtain ⟨⟨k,i⟩,hki,rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨hki,hab,hv⟩ := Finset.mem_filter.mp hki
      obtain ⟨hk,hi⟩ := (pair_mem k i).mp hki
      have hglb := (strict_affine_candidate (L k i) (γ k i) (a k) (b k) hab).2 hv
      have hex : ∃ t, (t ∈ Ico (a k) (b k) ∧ 0 < L k i+γ k i*(t-a k)) ∧ t < z := by
        by_contra hn
        push Not at hn
        have hh := hglb.2 hn
        exact (not_lt_of_ge hh) hcz
      obtain ⟨t,ht,htz⟩ := hex
      exact ⟨t,lift_local k hk i hi t ht.1 ht.2,htz⟩
    · split_ifs at hc with hh
      · have he : c = H := Finset.mem_singleton.mp hc
        exact ⟨H,⟨⟨hh.1,le_rfl⟩,hh.2⟩,he ▸ hcz⟩
      · simp at hc
  refine ⟨fun h ↦ finite_candidate_infimum candidates h times lower approach,?_⟩
  constructor
  · intro hc
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨c,hm,_⟩ := lower t ht
    simp [hc] at hm
  · intro ht
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c hc
    obtain ⟨t,hm,_⟩ := approach c hc (c+1) (by linarith)
    simp [ht] at hm

end
end MindFormal.ResponsiveConsequences
