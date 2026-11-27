import MindTag
import MindFormal.Chapters.Ch10.A695LogicPaper.Majority
import MindFormal.Run.A695LogicPaper.CompleteWeighted

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open CountableScopeRepair OriginalWindows A630NativeMargins Logic Logic.L82 ReflectedOU
open scoped NNReal ENNReal BigOperators Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

theorem complete_disagreement_bound (a : A) (i : Fin (N a)) (H : ℝ≥0)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none)
    (referenceTarget : ℝ → ℝ)
    (hreference : IntervalIntegrable referenceTarget volume 0 H)
    {referenceStart d0 bar G εenv : ℝ} (hstartRef : 0 ≤ referenceStart) (hd0 : 0 ≤ d0)
    (htargetRef : ∀ s ∈ Icc (0 : ℝ) H, 0 ≤ referenceTarget s)
    (d : ℝ → ℝ) (hd : IntervalIntegrable d volume 0 H)
    (hn : ∀ s ∈ Icc (0 : ℝ) H, 0 ≤ d s)
    (bound : ∀ᵐ ω ∂μ, ∀ t ∈ Ioc 0 H,
      ∑ j, ((E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
          (.inr (.inl i)) j) ^ 2 ≤ G ^ 2)
    (enclosure : Set Ω) (hmass : μ.real enclosureᶜ ≤ εenv)
    (henv : ∀ᵐ ω ∂μ, ω ∈ enclosure →
      |mindActivity (E.observed.path a 0 ω) i - referenceStart| ≤ d0 ∧
      ∀ s ∈ Icc (0 : ℝ) H, |completeTarget E a i ω s - referenceTarget s| ≤ d s)
    (hgap : historyBudget (E.observed.member a).activity.ν d0 d
        ⟨H, H.coe_nonneg, le_rfl⟩ <
      |Logic.L82.referenceActivity H.coe_nonneg (E.observed.member a).activity.ν
        referenceStart referenceTarget hreference ⟨H, H.coe_nonneg, le_rfl⟩ - bar|) :
    let ν := (E.observed.member a).activity.ν
    let t : HorizonTime H := ⟨H, H.coe_nonneg, le_rfl⟩
    let r := Logic.L82.referenceActivity H.coe_nonneg ν referenceStart
      referenceTarget hreference t
    let ε := min 1 (εenv+rowPrice ((|r-bar|-historyBudget ν d0 d t)/2)
      (G^2*((1-Real.exp (-2*ν*H))/(2*ν))))
    μ.real {ω | ¬ (bar ≤ mindActivity (E.observed.path a H ω) i ↔ bar ≤ r)} ≤ ε ∧
      (ε < 1/2 →
        (1/2 < μ.real {ω | bar ≤ mindActivity (E.observed.path a H ω) i} ↔ bar ≤ r) ∧
        1/2-ε ≤ |μ.real {ω | bar ≤ mindActivity (E.observed.path a H ω) i}-1/2|) := by
  dsimp only
  let ν := (E.observed.member a).activity.ν
  let t : HorizonTime H := ⟨H, H.coe_nonneg, le_rfl⟩
  let r := Logic.L82.referenceActivity H.coe_nonneg ν referenceStart
    referenceTarget hreference t
  let b := (|r-bar|-historyBudget ν d0 d t)/2
  let X := CompleteProjection.coordinateInnovation E a (.inr (.inl i))
  let hit : Set Ω := {ω | ∃ s ≤ H, b ≤ |discountedPrimitive ν H X s ω|}
  have hb : 0 < b := div_pos (sub_pos.mpr hgap) (by norm_num)
  have htail := complete_weighted_tail E a i H hb bound
  have hsub : μ {ω | ¬ (bar ≤ mindActivity (E.observed.path a H ω) i ↔ bar ≤ r)} ≤
      μ (enclosureᶜ ∪ hit) := by
    apply measure_mono_ae
    filter_upwards [henv, complete_activity E a H i hlo hup] with ω he hscalar hwrong
    by_cases hA : ω ∈ enclosure
    · right
      obtain ⟨x, w, hx, hw, ht, hD, hz⟩ := hscalar
      have hs : |x ⟨0, le_rfl, H.coe_nonneg⟩-referenceStart| ≤ d0 := by
        rw [hx]
        change |mindActivity (E.observed.path a 0 ω) i-referenceStart| ≤ d0
        exact (he hA).1
      have hh : ¬ (bar ≤ x t ↔ bar ≤ r) := by
        rw [hx]
        change ¬ (bar ≤ mindActivity (E.observed.path a H ω) i ↔ bar ≤ r)
        exact hwrong
      exact scalar_disagreement_excursion (E.observed.member a).activity.ν_pos
        x w (completeTarget E a i ω) ht hD X ω hw hz referenceTarget hreference
        hstartRef hd0 htargetRef d hd hn hs (he hA).2 hh
    · exact Or.inl hA
  have hprob : μ.real {ω | ¬ (bar ≤ mindActivity (E.observed.path a H ω) i ↔ bar ≤ r)} ≤
      min 1 (εenv+rowPrice b (G^2*((1-Real.exp (-2*ν*H))/(2*ν)))) := by
    apply le_min measureReal_le_one
    have hr := ENNReal.toReal_mono (measure_ne_top μ (enclosureᶜ ∪ hit)) hsub
    exact hr.trans ((measureReal_union_le enclosureᶜ hit).trans (add_le_add hmass htail))
  exact ⟨hprob, fun hε ↦ probability_majority_of_disagreement
    (fun ω ↦ mindActivity (E.observed.path a H ω) i) r bar hprob hε⟩

/-- The original-row energy price is exactly the printed LM1.6 exponent.
The zero-loading branch contributes zero. -/
theorem source_row_price {ν G : ℝ} (hν : 0 < ν) {H : ℝ≥0} (hH : 0 < H) (gap : ℝ) :
    rowPrice (gap/2) (G^2*((1-Real.exp (-2*ν*H))/(2*ν))) =
      if G = 0 then 0 else
        2*Real.exp (-ν*gap^2/(4*G^2*(1-Real.exp (-2*ν*H)))) := by
  by_cases hG : G = 0
  · simp [hG, rowPrice]
  · have hE : 0 < 1-Real.exp (-2*ν*H) := by
      apply sub_pos.mpr
      apply Real.exp_lt_one_iff.mpr
      have hh : (0 : ℝ) < H := by exact_mod_cast hH
      nlinarith
    have hV : G^2*((1-Real.exp (-2*ν*H))/(2*ν)) ≠ 0 :=
      (mul_pos (sq_pos_of_ne_zero hG) (div_pos hE (by positivity))).ne'
    simp only [rowPrice, hV, hG, ite_false]
    congr 2
    field_simp [hν.ne', hG, hE.ne']
    ring

/-- 06.18.12, ORDER L696. P: supplied complete native finite-original-noise
experiments with the ordinary activity floor. H: exactly the printed complete
target/entering enclosure and original activity-row bound, together with
strict reference clearance. Supplied steps: none. C: the native disagreement
probability has the exact LM1.6 price (zero for zero loading), its strict
majority and distance from one half follow, and finite cached rule patterns
and complete word masks pay one union bill without independence. Actual
continuous activity is extracted from exhausted native equation windows;
there is no global solver, moment, acquisition or successful-bit premise. -/
@[clause "06.18" 12]
theorem result_06_18_12_L696 :
    (type_of% @complete_disagreement_bound) ∧
    (type_of% @source_row_price) ∧
    (type_of% @historyBudget_convolution) ∧
    (type_of% @cached_pattern_bill) ∧
    (type_of% @reference_pattern_holds_bill) ∧
    (type_of% @reference_pattern_fails_bill) ∧
    (type_of% @native_word_battery_event) :=
  ⟨@complete_disagreement_bound, @source_row_price, @historyBudget_convolution,
    @cached_pattern_bill, @reference_pattern_holds_bill, @reference_pattern_fails_bill,
    @native_word_battery_event⟩

end
end MindFormal.A695LogicPaper
