import MindFormal.Run.GivenCompleteHistory.Activity
import MindTag
set_option linter.style.header false

namespace MindFormal.GivenHistoryRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : History (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))

/-- 24.16.40 (CA5's named comparison), L563 scope repair. P: arbitrary
supplied complete E on its original ground, finite horizon H, member a,
activity coordinate i, held target T and fixed threshold bar. H: this one
activity row has the ordinary minimal floor (lower=0, no upper boundary),
its actual target is T and its ORIGINAL activity innovation is zero over H.
All other rows, countably many sources, values, native clocks and returned
inputs remain unrestricted. C: exact exponential activity and exact upward
and downward first-passage tests on every inclusive subhorizon, plus the
logarithmic endpoint iff on each strict crossing branch. extendedPassageTime
retains ALL branches: already qualifying gives time zero; start below need
below target gives the displayed logarithm; need at/above the limiting target
gives infinity, including equality/no finite crossing. Applying the same
three branches to the negated curve gives every downward/start case.
No all-moving stochastic waiting-time law or extra global moment is claimed. -/
@[clause "24.16" 40]
theorem result_24_16_40_L563 : ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∃ k : ℕ,
    H ≤ (E.equations.window k).time ω ∧ ∀ a (i : Fin (N a)),
    (E.normal.range a).lower (.inr (.inl i)) = some 0 →
    (E.normal.range a).upper (.inr (.inl i)) = none → ∀ T bar : ℝ,
    (∀ s : ℝ≥0, s ≤ H → target E.observed a s ω i = T) →
    (∀ s : ℝ≥0, s ≤ H → innovation E k a (.inr (.inl i)) ω s = 0) →
    let ν := (E.observed.member a).activity.ν
    let start := activity E.observed a 0 ω i
    (∀ t ∈ Icc (0 : ℝ) H, activity E.observed a t.toNNReal ω i =
      referenceActivity ν T start t) ∧
    (∀ t ∈ Icc (0 : ℝ) H,
      (extendedPassageTime ν T start bar ≤ (t : WithTop ℝ) ↔
        ∃ s ∈ Icc (0 : ℝ) t, bar ≤ activity E.observed a s.toNNReal ω i) ∧
      (extendedPassageTime ν (-T) (-start) (-bar) ≤ (t : WithTop ℝ) ↔
        ∃ s ∈ Icc (0 : ℝ) t, activity E.observed a s.toNNReal ω i ≤ bar)) ∧
    (start < bar → bar < T → ∀ t ∈ Icc (0 : ℝ) H,
      bar ≤ activity E.observed a t.toNNReal ω i ↔ passageTime ν T start bar ≤ t) ∧
    (T < bar → bar < start → ∀ t ∈ Icc (0 : ℝ) H,
      activity E.observed a t.toNNReal ω i ≤ bar ↔
        Real.log ((start - T) / (bar - T)) / ν ≤ t) := by
  filter_upwards [constant_activity E, E.equations.coverage] with ω he hc H
  obtain ⟨k, hk⟩ := hc H
  refine ⟨k, hk, ?_⟩
  intro a i hlo hup T bar hT hN ν start
  have hx := he k a H hk i hlo hup T hT hN
  have hν : 0 < ν := (E.observed.member a).activity.ν_pos
  have hneg (s : ℝ) : referenceActivity ν (-T) (-start) s =
      -referenceActivity ν T start s := by unfold referenceActivity; ring
  refine ⟨hx, ?_, ?_, ?_⟩
  · intro t ht
    constructor
    · rw [extendedPassageTime_iff hν ht.1]
      constructor
      · rintro ⟨s, hs0, hst, hqual⟩
        exact ⟨s, ⟨hs0, hst⟩, by rwa [hx s ⟨hs0, hst.trans ht.2⟩]⟩
      · rintro ⟨s, ⟨hs0, hst⟩, hqual⟩
        exact ⟨s, hs0, hst, by rwa [← hx s ⟨hs0, hst.trans ht.2⟩]⟩
    · rw [extendedPassageTime_iff hν ht.1]
      simp_rw [hneg, neg_le_neg_iff]
      constructor
      · rintro ⟨s, hs0, hst, hqual⟩
        exact ⟨s, ⟨hs0, hst⟩, by rwa [hx s ⟨hs0, hst.trans ht.2⟩]⟩
      · rintro ⟨s, ⟨hs0, hst⟩, hqual⟩
        exact ⟨s, hs0, hst, by rwa [← hx s ⟨hs0, hst.trans ht.2⟩]⟩
  · intro hs ht t htH
    rw [hx t htH]
    exact qualification_iff hν hs ht
  · intro ht hs t htH
    rw [hx t htH]
    have hq := qualification_iff (ν := ν) (target := -T) (start := -start)
      (need := -bar) (t := t) hν (by linarith) (by linarith)
    rw [hneg] at hq
    simpa only [neg_le_neg_iff, passageTime, neg_sub_neg] using hq

end
end MindFormal.GivenHistoryRepair
