import MindFormal.Equations.A881AcquiredRoutes.PhysicalCells
set_option linter.style.header false

/-! The finite R3 minimum and the all-continuation strict R3 foreclosure
criterion.  The physical-time ODE, not an assumed projective representation,
supplies the cells.  An atlas includes every declared endpoint. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem HeldAtlas.root_is_hit {x : ℝ → I → ℝ} (hx : Continuous x)
    {H : ℝ} {S : Type*} (A : HeldAtlas x H S) (i : I) (h : ℝ)
    {s : S} {τ : ℝ} (hh : ((A.cell s).segment hx).firstTime i h = some τ) :
    τ ∈ Icc (0 : ℝ) H ∧ h ≤ x τ i := by
  obtain ⟨ℓ, hℓ, hclock, hhit, _⟩ :=
    (((A.cell s).segment hx).firstTime_some i h τ).mp hh
  obtain ⟨u, hu, hcu, hxu⟩ := (A.cell s).segment_point hx hℓ
  have he : (A.cell s).start + u = τ := hcu.symm.trans hclock
  refine ⟨he ▸ A.contained s u hu, ?_⟩
  change h ≤ (A.cell s).branch.x ℓ i at hhit
  simpa only [hxu, he] using hhit

theorem HeldAtlas.hit_has_root {x : ℝ → I → ℝ} (hx : Continuous x)
    {H : ℝ} {S : Type*} (A : HeldAtlas x H S) (i : I) (h : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (hhit : h ≤ x t i) :
    ∃ s τ, ((A.cell s).segment hx).firstTime i h = some τ ∧ τ ≤ t := by
  obtain ⟨s, u, hu, he⟩ := A.cover t ht
  have hs := (A.cell s).segment_at hx hu
  have hh : h ≤ ((A.cell s).segment hx).branch.x ((A.cell s).localClock u) i := by
    change h ≤ (A.cell s).branch.x _ i
    simpa only [hs.2.2, he] using hhit
  obtain ⟨τ, hτ, hle⟩ := ((A.cell s).segment hx).firstTime_le_of_hit i h hs.1 hh
  exact ⟨s, τ, hτ, by simpa only [hs.2.1, he] using hle⟩

/-- R3's finite minimum is exactly the closed first physical contact.
No finite assertion is made here for an infinite accumulating family. -/
theorem HeldAtlas.finite_first_root {x : ℝ → I → ℝ} (hx : Continuous x)
    {H : ℝ} {S : Type*} [Finite S] (A : HeldAtlas x H S) (i : I) (h : ℝ) :
    itineraryFirst (fun s => (A.cell s).segment hx) i h =
      firstContact (fun t => x t i - h) H := by
  have hc : Continuous (fun t => x t i - h) := by fun_prop
  cases he : firstContact (fun t => x t i - h) H with
  | none =>
    apply (itineraryFirst_none _ i h).mpr
    intro s
    apply (((A.cell s).segment hx).firstTime_none i h).mpr
    have hn : ∀ t ∈ Icc (0 : ℝ) H, x t i < h := by
      have hh := (firstContact_none _ H).mp he
      intro t ht
      linarith [hh t ht]
    have hf := (A.no_hit_iff hx i h).mp hn
    intro ℓ hℓ
    exact ((A.cell s).branch.below_iff i h
      (((A.cell s).segment hx).branch.V_positive
        ((A.cell s).segment hx).length_nonneg ((A.cell s).segment hx).raw_nonneg ℓ hℓ)).mpr
      (hf s ℓ hℓ)
  | some τ =>
    obtain ⟨hτ, hhit, hbefore⟩ := (firstContact_some hc).mp he
    have hh : h ≤ x τ i := by linarith
    obtain ⟨s, u, hsu, huτ⟩ := A.hit_has_root hx i h hτ hh
    have hu := A.root_is_hit hx i h hsu
    have hτu : τ ≤ u := by
      by_contra! hlt
      linarith [hbefore u hu.1 hlt, hu.2]
    have hue : u = τ := le_antisymm huτ hτu
    apply (itineraryFirst_some _ i h τ).mpr
    refine ⟨⟨s, hue ▸ hsu⟩, ?_⟩
    rintro v ⟨s', hsv⟩
    have hv := A.root_is_hit hx i h hsv
    by_contra! hlt
    linarith [hbefore v hv.1 hlt, hv.2]

/-- Entire allowed protocol/duration families are quantified.  Each atlas
must cover its whole allowed closed interval, including accumulation limits.
The strict inequality is retained even when its supremum equals the bar. -/
theorem all_continuations_no_hit_iff {P : Type*} {S : P → Type*}
    (x : P → ℝ → I → ℝ) (hx : ∀ p, Continuous (x p)) (H : P → ℝ)
    (A : ∀ p, HeldAtlas (x p) (H p) (S p)) (i : I) (α : ℝ) :
    (¬ ∃ p t, t ∈ Icc (0 : ℝ) (H p) ∧ α ≤ x p t i) ↔
      ∀ p s ℓ, ℓ ∈ Icc (0 : ℝ) (((A p).cell s).segment (hx p)).length →
        ((A p).cell s).branch.F i α ℓ < 0 := by
  have hn : (¬ ∃ p t, t ∈ Icc (0 : ℝ) (H p) ∧ α ≤ x p t i) ↔
      ∀ p, ∀ t ∈ Icc (0 : ℝ) (H p), x p t i < α := by
    simp only [not_exists, not_and, not_le]
  rw [hn]
  exact forall_congr' fun p => (A p).no_hit_iff (hx p) i α

end
end MindFormal.A881AcquiredRoutes
