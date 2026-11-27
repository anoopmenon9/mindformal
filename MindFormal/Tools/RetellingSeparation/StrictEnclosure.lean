import Mathlib
set_option linter.style.header false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set

/-- A finite continuous enclosure closes when its own closed prefix
implies a strict endpoint enclosure. The first boundary is constructed;
membership in the enclosure is not supplied as a hypothesis. -/
theorem strict_enclosure {I : Type*} [Finite I] {H : ℝ}
    (f : I → ℝ → ℝ) (hc : ∀ i, Continuous (f i))
    (hz : ∀ i, f i 0 < 0)
    (close : ∀ t ∈ Icc 0 H, (∀ u ∈ Icc 0 t, ∀ i, f i u ≤ 0) → ∀ i, f i t < 0) :
    ∀ t ∈ Icc 0 H, ∀ i, f i t < 0 := by
  classical
  intro t ht i
  by_contra hbad
  let S : Set ℝ := {u | 0 ≤ u ∧ ∃ j, 0 ≤ f j u}
  have hS : S.Nonempty := ⟨t,ht.1,i,le_of_not_gt hbad⟩
  have hbelow : BddBelow S := ⟨0,fun u hu ↦ hu.1⟩
  have hclosed : IsClosed S := by
    have he : S = Ici 0 ∩ ⋃ j, {u | 0 ≤ f j u} := by ext u; simp [S]
    rw [he]
    exact isClosed_Ici.inter (isClosed_iUnion_of_finite
      (fun j ↦ isClosed_le continuous_const (hc j)))
  let r := sInf S
  have hrS : r ∈ S := hclosed.csInf_mem hS hbelow
  have hr0 : 0 ≤ r := hrS.1
  have hrt : r ≤ t := csInf_le hbelow ⟨ht.1,i,le_of_not_gt hbad⟩
  have before (u : ℝ) (hu : u ∈ Ico 0 r) (j : I) : f j u < 0 := by
    by_contra hn
    have he : r ≤ u := csInf_le hbelow ⟨hu.1,j,le_of_not_gt hn⟩
    exact (not_le_of_gt hu.2) he
  have hprefix : ∀ u ∈ Icc 0 r, ∀ j, f j u ≤ 0 := by
    rcases eq_or_lt_of_le hr0 with he | hp
    · rw [← he]
      intro u hu j
      have hu0 : u=0 := le_antisymm hu.2 hu.1
      rw [hu0]
      exact (hz j).le
    · have hclosed' : IsClosed {u | ∀ j, f j u ≤ 0} := by
        simp only [ofPred_forall]
        exact isClosed_iInter (fun j ↦ isClosed_le (hc j) continuous_const)
      have hsub : Ico 0 r ⊆ {u | ∀ j, f j u ≤ 0} := fun u hu j ↦ (before u hu j).le
      have hcl := closure_minimal hsub hclosed'
      rw [closure_Ico hp.ne] at hcl
      exact fun u hu ↦ hcl hu
  obtain ⟨j,hj⟩ := hrS.2
  exact (not_le_of_gt (close r ⟨hr0,hrt.trans ht.2⟩ hprefix j)) hj

theorem strict_enclosure_from {I : Type*} [Finite I] {a H : ℝ}
    (f : I → ℝ → ℝ) (hc : ∀ i, Continuous (f i))
    (hz : ∀ i, f i a < 0)
    (close : ∀ t ∈ Icc a H, (∀ u ∈ Icc a t, ∀ i, f i u ≤ 0) → ∀ i, f i t < 0) :
    ∀ t ∈ Icc a H, ∀ i, f i t < 0 := by
  have hh := strict_enclosure (H := H-a)
    (fun i u ↦ f i (a+u)) (fun i ↦ (hc i).comp (by fun_prop))
    (by simpa only [add_zero] using hz) (by
      intro t ht hp i
      apply close (a+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩ _ i
      intro u hu j
      have h := hp (u-a) ⟨by linarith [hu.1],by linarith [hu.2]⟩ j
      simpa only [add_sub_cancel] using h)
  intro t ht i
  have h := hh (t-a) ⟨by linarith [ht.1],by linarith [ht.2]⟩ i
  simpa only [add_sub_cancel] using h

end
end MindFormal.RetellingSeparation
