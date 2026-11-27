import MindFormal.Chapters.Ch15.MarketComparisonMath.Redistribution
set_option linter.style.header false

/-! Complete simultaneous W3.4 outer/inner tests, including coefficient signs. -/

namespace MindFormal.MarketComparisonMath
noncomputable section
open Set

def LinearBoundaryCases (A B c p : ℝ) : Prop :=
  (c < 0 → (A ≤ c * p ↔ p ≤ A / c) ∧ (c * p ≤ B ↔ B / c ≤ p)) ∧
    (c = 0 → (A ≤ c * p ↔ A ≤ 0) ∧ (c * p ≤ B ↔ 0 ≤ B))

theorem linear_boundary_cases (A B c p : ℝ) : LinearBoundaryCases A B c p := by
  exact ⟨fun hc ↦ ⟨((signed_linear_tests A c p).2.1 hc).1,
    ((signed_linear_tests B c p).2.1 hc).2⟩,
    fun hc ↦ ⟨((signed_linear_tests A c p).2.2 hc).1,
      ((signed_linear_tests B c p).2.2 hc).2⟩⟩

variable {State : Fin 2 → Type*}

structure OuterConsequences (F : Redistribution State) (base chi err : Fin 2 → ℝ) : Prop where
  undivided : ∀ p, F.budgetSupports p → RawOuter F base chi err p
  divided : (∀ i, 0 < 1 + chi i) → ∀ p, F.budgetSupports p → Outer F base chi err p
  empty : (∀ i, 0 < 1 + chi i) → {p | Outer F base chi err p} = ∅ →
    ¬ ∃ p t1 t2, F.supports p t1 t2
  other_signs : ∀ p i, LinearBoundaryCases
    (base i + chi i * F.d - err i) (base i + chi i * F.d + err i) (1 + chi i) p

theorem outer_consequences (F : Redistribution State) (base chi err : Fin 2 → ℝ)
    (h : ResponseBands F base chi err) : OuterConsequences F base chi err := by
  refine ⟨outer_raw F base chi err h,?_,?_,?_⟩
  · intro hpos p hs
    exact (outer_divided F base chi err hpos p).mp (outer_raw F base chi err h p hs)
  · intro hpos hempty hsupport
    obtain ⟨p,t1,t2,hs⟩ := hsupport
    have hp : p ∈ {p | Outer F base chi err p} :=
      (outer_divided F base chi err hpos p).mp (outer_raw F base chi err h p hs.2)
    rw [hempty] at hp
    exact hp
  · intro p i
    exact linear_boundary_cases _ _ _ _

structure InnerConsequences (F : Redistribution State) (base chi err : Fin 2 → ℝ) : Prop where
  undivided : ∀ p, RawInner F base chi err p → F.supports p (F.d - p) (p - F.d)
  divided : (∀ i, 0 < 1 + chi i) → ∀ p, Inner F base chi err p →
    F.supports p (F.d - p) (p - F.d)
  strict : ∀ p, p ∈ F.admissible →
    base 0 + chi 0 * F.d + err 0 < (1 + chi 0) * p →
    (1 + chi 1) * p < base 1 + chi 1 * F.d - err 1 →
    F.cutoff 0 p < p ∧ p < F.cutoff 1 p ∧ F.strictUnitSupport p
  zero_error : err = 0 → (∀ i, 0 < 1 + chi i) → ∀ p,
    F.supports p (F.d - p) (p - F.d) ↔ Outer F base chi err p
  other_signs : ∀ p i, LinearBoundaryCases
    (base i + chi i * F.d + err i) (base i + chi i * F.d - err i) (1 + chi i) p

theorem inner_consequences (F : Redistribution State) (base chi err : Fin 2 → ℝ)
    (h : ResponseBands F base chi err) : InnerConsequences F base chi err := by
  have hs p (hp : RawInner F base chi err p) : F.supports p (F.d - p) (p - F.d) := by
    have hb := inner_raw F base chi err h p hp
    exact ⟨(financing_iff F p _ _).mpr ⟨hp.1,rfl,rfl⟩,hb⟩
  refine ⟨hs,?_,?_,?_,?_⟩
  · intro hpos p hp
    exact hs p ((inner_divided F base chi err hpos p).mpr hp)
  · intro p hp h1 h2
    obtain ⟨hl,hr⟩ := inner_strict F base chi err h p hp h1 h2
    exact ⟨hl,hr,strict_unit_support F p hp hl hr⟩
  · rintro rfl hpos p
    have heq : F.supports p (F.d - p) (p - F.d) ↔ F.budgetSupports p := by
      rw [redistribution_support_iff,budget_support_iff]
      tauto
    rw [heq]
    exact zero_band_exact F base chi h hpos p
  · intro p i
    exact linear_boundary_cases _ _ _ _

end
end MindFormal.MarketComparisonMath
