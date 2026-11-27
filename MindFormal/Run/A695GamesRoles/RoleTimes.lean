import MindFormal.Run.A695GamesRoles.RoleBounds
import MindFormal.Run.A674GeneralNoise.Recognition

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise A678NativeRoles
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Nonempty A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : Pair (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB)}
  {required : (a : A) → Finset (Fin (N a))} {H : ℝ≥0} (D : Bounds E required H)

def roleBoundHit (upper side everyone : Bool) (role : Role)
    (cue : (a : A) → required a) (meaning : (a : A) → Finset (required a))
    (deadline : ℝ≥0) : Set Ω :=
  {ω | ∃ t ≤ deadline, if everyone then ∀ a,
    (0 : WithBot ℝ) ≤ margin role (cue a) (meaning a)
      ((if upper then upperMargin D else lowerMargin D) side ω t a)
    else ∃ a, (0 : WithBot ℝ) ≤ margin role (cue a) (meaning a)
      ((if upper then upperMargin D else lowerMargin D) side ω t a)}

omit [Finite J] in
theorem role_first_le_iff (side everyone : Bool) (role : Role)
    (cue : (a : A) → required a) (meaning : (a : A) → Finset (required a))
    (ω : Ω) (t : ℝ≥0) :
    first E required side everyone role cue meaning ω ≤ t ↔
      ∃ s ≤ t, if everyone then ∀ a,
        (0 : WithBot ℝ) ≤ margin role (cue a) (meaning a) (readMargin E required side s ω a)
      else ∃ a, (0 : WithBot ℝ) ≤ margin role (cue a) (meaning a)
        (readMargin E required side s ω a) := by
  cases everyone
  · simpa only [first, Bool.false_eq_true, ↓reduceIte] using
      (anyTime_le_iff (readMargin E required side) role cue meaning ω
        (fun a i ↦ activityMargin_continuous (E side) ω a i) t)
  · simpa only [first, ↓reduceIte] using
      (allTime_le_iff (readMargin E required side) role cue meaning ω
        (fun a i ↦ activityMargin_continuous (E side) ω a i) t)

theorem role_first_bracket (hH : 0 < H) (side everyone : Bool) (role : Role)
    (cue : (a : A) → required a) (meaning : (a : A) → Finset (required a))
    (t : ℝ≥0) (ht : t ≤ H) :
    max 0 (μ.real (roleBoundHit D false side everyone role cue meaning t) - price D) ≤
      μ.real {ω | first E required side everyone role cue meaning ω ≤ t} ∧
    μ.real {ω | first E required side everyone role cue meaning ω ≤ t} ≤
      min 1 (μ.real (roleBoundHit D true side everyone role cue meaning t) + price D) := by
  obtain ⟨good, hm, _, hp, _, hb⟩ := role_enclosure D hH
  constructor
  · apply branch_transfer μ good _ _ hm hp
    rintro ω ⟨hg, s, hs, hl⟩
    apply (role_first_le_iff side everyone role cue meaning ω t).mpr
    refine ⟨s, hs, ?_⟩
    cases everyone
    · obtain ⟨a, ha⟩ := hl
      exact ⟨a, ha.trans (hb ω hg side s (hs.trans ht) a role (cue a) (meaning a)).1⟩
    · exact fun a ↦ (hl a).trans
        (hb ω hg side s (hs.trans ht) a role (cue a) (meaning a)).1
  · apply upper_transfer μ good _ _ hm hp
    rintro ω ⟨hg, hω⟩
    obtain ⟨s, hs, hl⟩ := (role_first_le_iff side everyone role cue meaning ω t).mp hω
    refine ⟨s, hs, ?_⟩
    cases everyone
    · obtain ⟨a, ha⟩ := hl
      exact ⟨a, ha.trans (hb ω hg side s (hs.trans ht) a role (cue a) (meaning a)).2⟩
    · exact fun a ↦ (hl a).trans
        (hb ω hg side s (hs.trans ht) a role (cue a) (meaning a)).2

/-- The absence event is on the actual coupled world. Taking the
complement of first entry charges correlated carriers by one finite
original-row bound; no independence of recipients or absences is inserted. -/
theorem role_absence (hH : 0 < H) (side : Bool) (role : Role)
    (cue : (a : A) → required a) (meaning : (a : A) → Finset (required a))
    (ceilings : ∀ ω ∈ D.enclosure, ∀ t ≤ H, ∀ a,
      margin role (cue a) (meaning a) (upperMargin D side ω t a) < (0 : WithBot ℝ)) :
    MeasurableSet {ω | (H : WithTop ℝ≥0) < first E required side false role cue meaning ω} ∧
      1 - price D ≤ μ.real
        {ω | (H : WithTop ℝ≥0) < first E required side false role cue meaning ω} := by
  obtain ⟨good, hm, he, hp, _, hb⟩ := role_enclosure D hH
  refine ⟨measurableSet_lt measurable_const
    (first_stopping E required side false role cue meaning).measurable', hp.trans ?_⟩
  apply measureReal_mono (μ := μ) (h₂ := measure_ne_top μ _)
  intro ω hω
  change (H : WithTop ℝ≥0) < first E required side false role cue meaning ω
  apply lt_of_not_ge
  intro hn
  obtain ⟨t, ht, a, ha⟩ := (role_first_le_iff side false role cue meaning ω H).mp hn
  exact (not_lt_of_ge (ha.trans (hb ω hω side t ht a role (cue a) (meaning a)).2))
    (ceilings ω (he hω) t ht a)

/-- MM2 with the actual common scaling of the joint-world rows. The
positive constants are computed from the finite gaps, rates and unscaled
loadings. Common branch/calibration failure is added once. -/
theorem scaled_role_absence (hH : 0 < H) (side : Bool)
    (cue : (a : A) → required a) (meaning : (a : A) → Finset (required a))
    (ceilings : ∀ ω ∈ D.enclosure, ∀ t ≤ H, ∀ a,
      margin .meaning (cue a) (meaning a) (upperMargin D side ω t a) < (0 : WithBot ℝ))
    (χ : ℝ) (hχ : 0 < χ) (unscaled : ReadCoordinate required → ℝ)
    (positive : ∀ k, 0 < unscaled k)
    (scaling : ∀ k, D.loading k = χ * unscaled k) :
    let K := fun k : ReadCoordinate required ↦ D.allowance k ^ 2 /
      (8 * A641Awareness.activityVariance (unscaled k)
        ((E k.1).observed.member k.2.1).activity.ν H)
    (∀ k, 0 < K k) ∧
      1 - min 1 (D.failure + ∑ k, 2 * Real.exp (-K k / χ ^ 2)) ≤
        μ.real {ω | (H : WithTop ℝ≥0) < first E required side false .meaning cue meaning ω} := by
  dsimp only
  have hv (k : ReadCoordinate required) :
      0 < A641Awareness.activityVariance (unscaled k)
        ((E k.1).observed.member k.2.1).activity.ν H := by
    have hν := ((E k.1).observed.member k.2.1).activity.ν_pos
    unfold A641Awareness.activityVariance
    apply div_pos
    · apply mul_pos (sq_pos_of_pos (positive k))
      exact sub_pos.mpr (Real.one_lt_exp_iff.mpr
        (by positivity : 0 < 2 * ((E k.1).observed.member k.2.1).activity.ν * H))
    · positivity
  refine ⟨fun k ↦ div_pos (sq_pos_of_pos (D.positive k))
    (mul_pos (by norm_num) (hv k)), ?_⟩
  have he : price D = min 1 (D.failure + ∑ k : ReadCoordinate required,
      2 * Real.exp (-(D.allowance k ^ 2 /
        (8 * A641Awareness.activityVariance (unscaled k)
          ((E k.1).observed.member k.2.1).activity.ν H)) / χ ^ 2)) := by
    unfold price
    congr 2
    apply Finset.sum_congr rfl
    intro k _
    rw [scaling k]
    congr 2
    have hs : A641Awareness.activityVariance (χ * unscaled k)
        ((E k.1).observed.member k.2.1).activity.ν H =
        χ ^ 2 * A641Awareness.activityVariance (unscaled k)
          ((E k.1).observed.member k.2.1).activity.ν H := by
      unfold A641Awareness.activityVariance
      ring
    rw [hs]
    field_simp [hχ.ne', (hv k).ne']
  rw [← he]
  exact (role_absence D hH side .meaning cue meaning ceilings).2

end
end MindFormal.A695GamesRoles
