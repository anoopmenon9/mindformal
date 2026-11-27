import MindFormal.Tools.A881AcquiredRoutes.FirstRoot
set_option linter.style.header false

/-! Closed valid segments and their first physical contact times.  In an
accumulating itinerary the continuous limit is a separate closed endpoint;
the definitions below never discard that endpoint. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set
attribute [local instance] Classical.propDecidable

variable {I : Type*} [Fintype I] [DecidableEq I]

structure ClosedSegment (I : Type*) [Fintype I] [DecidableEq I] where
  branch : Branch I
  start : ℝ
  length : ℝ
  length_nonneg : 0 ≤ length
  sigma_positive : 0 < branch.σ
  nu_positive : 0 < branch.ν
  raw_nonneg : ∀ ℓ ∈ Icc (0 : ℝ) length, ∀ i ∈ branch.K, 0 ≤ branch.raw ℓ i

def ClosedSegment.clock (s : ClosedSegment I) (ℓ : ℝ) := s.start + s.branch.time ℓ
def ClosedSegment.firstTime (s : ClosedSegment I) (i : I) (h : ℝ) : Option ℝ :=
  (firstContact (s.branch.F i h) s.length).map s.clock

theorem ClosedSegment.pool_lower (s : ClosedSegment I) {ℓ : ℝ}
    (hℓ : ℓ ∈ Icc (0 : ℝ) s.length) : s.branch.σ ≤ s.branch.P ℓ := by
  have hv := s.branch.V_positive s.length_nonneg s.raw_nonneg ℓ hℓ
  rw [← s.branch.total_div hv.ne', le_div_iff₀ hv, s.branch.total_split]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i hi => s.raw_nonneg ℓ hℓ i hi)

theorem ClosedSegment.clock_strict (s : ClosedSegment I) :
    StrictMonoOn s.clock (Icc (0 : ℝ) s.length) := by
  have hd (ℓ : ℝ) (hℓ : ℓ ∈ Icc (0 : ℝ) s.length) :=
    (s.branch.time_derivative
      (s.branch.V_positive s.length_nonneg s.raw_nonneg ℓ hℓ)).const_add s.start
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (fun ℓ hℓ => (hd ℓ hℓ).continuousAt.continuousWithinAt)
    (fun ℓ hℓ => (hd ℓ (interior_subset hℓ)).hasDerivWithinAt)
  intro ℓ hℓ
  exact div_pos (s.sigma_positive.trans_le (s.pool_lower (interior_subset hℓ))) s.nu_positive

theorem ClosedSegment.firstTime_none (s : ClosedSegment I) (i : I) (h : ℝ) :
    s.firstTime i h = none ↔
      ∀ ℓ ∈ Icc (0 : ℝ) s.length, s.branch.x ℓ i < h := by
  simpa only [ClosedSegment.firstTime, Option.map_eq_none_iff] using
    (s.branch.first_valid_contact i h s.length_nonneg s.raw_nonneg).1

theorem ClosedSegment.firstTime_some (s : ClosedSegment I) (i : I) (h τ : ℝ) :
    s.firstTime i h = some τ ↔
      ∃ ℓ ∈ Icc (0 : ℝ) s.length,
        s.clock ℓ = τ ∧ h ≤ s.branch.x ℓ i ∧
        ∀ u ∈ Icc (0 : ℝ) s.length, s.clock u < τ → s.branch.x u i < h := by
  constructor
  · intro hh
    obtain ⟨ℓ, hroot, hτ⟩ := Option.map_eq_some_iff.mp hh
    obtain ⟨hℓ, hhit, hbefore⟩ := (firstContact_some (s.branch.F_continuous i h)).mp hroot
    refine ⟨ℓ, hℓ, hτ, ?_, ?_⟩
    · exact (s.branch.contact_iff i h
        (s.branch.V_positive s.length_nonneg s.raw_nonneg ℓ hℓ)).mpr hhit
    · intro u hu hut
      have hult : u < ℓ := by
        by_contra! hle
        exact (not_lt_of_ge (s.clock_strict.monotoneOn hℓ hu hle)) (hτ ▸ hut)
      exact (s.branch.below_iff i h
        (s.branch.V_positive s.length_nonneg s.raw_nonneg u hu)).mpr (hbefore u hu hult)
  · rintro ⟨ℓ, hℓ, hτ, hhit, hbefore⟩
    apply Option.map_eq_some_iff.mpr
    refine ⟨ℓ, ?_, hτ⟩
    apply (firstContact_some (s.branch.F_continuous i h)).mpr
    refine ⟨hℓ, ?_, ?_⟩
    · exact (s.branch.contact_iff i h
        (s.branch.V_positive s.length_nonneg s.raw_nonneg ℓ hℓ)).mp hhit
    · intro u hu hul
      apply (s.branch.below_iff i h
        (s.branch.V_positive s.length_nonneg s.raw_nonneg u hu)).mp
      exact hbefore u hu (hτ ▸ s.clock_strict hu hℓ hul)

theorem ClosedSegment.firstTime_le_of_hit (s : ClosedSegment I) (i : I) (h : ℝ)
    {ℓ : ℝ} (hℓ : ℓ ∈ Icc (0 : ℝ) s.length) (hhit : h ≤ s.branch.x ℓ i) :
    ∃ τ, s.firstTime i h = some τ ∧ τ ≤ s.clock ℓ := by
  cases hh : s.firstTime i h with
  | none => exact False.elim (not_lt_of_ge hhit ((s.firstTime_none i h).mp hh ℓ hℓ))
  | some τ =>
    refine ⟨τ, rfl, ?_⟩
    obtain ⟨_, _, _, _, hbefore⟩ := (s.firstTime_some i h τ).mp hh
    by_contra! hlt
    exact (not_lt_of_ge hhit) (hbefore ℓ hℓ hlt)

/-- The minimum is taken over actual segment first times. `none` is infinity.
For a finite itinerary this is an attained finite minimum, not a supremum test. -/
def firstTimes {S : Type*} (segments : S → ClosedSegment I) (i : I) (h : ℝ) : Set ℝ :=
  {τ | ∃ s, (segments s).firstTime i h = some τ}

def itineraryFirst {S : Type*} (segments : S → ClosedSegment I) (i : I) (h : ℝ) :
    Option ℝ :=
  if (firstTimes segments i h).Nonempty then some (sInf (firstTimes segments i h)) else none

theorem itineraryFirst_none {S : Type*} (segments : S → ClosedSegment I) (i : I) (h : ℝ) :
    itineraryFirst segments i h = none ↔ ∀ s, (segments s).firstTime i h = none := by
  simp only [itineraryFirst, ite_eq_right_iff, Option.some_ne_none, imp_false]
  constructor
  · intro hn s
    cases hh : (segments s).firstTime i h with
    | none => rfl
    | some τ => exact False.elim (hn ⟨τ, s, hh⟩)
  · intro hh ⟨τ, s, hs⟩
    simp [hh s] at hs

theorem firstTimes_finite {S : Type*} [Finite S]
    (segments : S → ClosedSegment I) (i : I) (h : ℝ) :
    (firstTimes segments i h).Finite := by
  apply (Set.finite_range (fun s => ((segments s).firstTime i h).getD 0)).subset
  rintro τ ⟨s, hs⟩
  exact ⟨s, by simp [hs]⟩

theorem itineraryFirst_some {S : Type*} [Finite S]
    (segments : S → ClosedSegment I) (i : I) (h τ : ℝ) :
    itineraryFirst segments i h = some τ ↔
      (∃ s, (segments s).firstTime i h = some τ) ∧
      ∀ u, (∃ s, (segments s).firstTime i h = some u) → τ ≤ u := by
  let A := firstTimes segments i h
  have hc : IsCompact A := (firstTimes_finite segments i h).isCompact
  constructor
  · intro hh
    have hn : A.Nonempty := by
      by_contra hn
      simp [itineraryFirst, show ¬ (firstTimes segments i h).Nonempty from hn] at hh
    have he : sInf A = τ := by
      change (if A.Nonempty then some (sInf A) else none) = some τ at hh
      rw [ite_eq_left hn] at hh
      exact Option.some.inj hh
    refine ⟨he ▸ hc.sInf_mem hn, ?_⟩
    intro u hu
    exact he ▸ csInf_le hc.bddBelow hu
  · rintro ⟨hτ, hmin⟩
    have hn : A.Nonempty := ⟨τ, hτ⟩
    have he : sInf A = τ := le_antisymm (csInf_le hc.bddBelow hτ)
      (hmin _ (hc.sInf_mem hn))
    change (if A.Nonempty then some (sInf A) else none) = some τ
    rw [ite_eq_left hn, he]

end
end MindFormal.A881AcquiredRoutes
