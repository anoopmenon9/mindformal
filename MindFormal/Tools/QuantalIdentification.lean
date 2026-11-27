import MindFormal.Tools.MinorizedObservables
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.OpenPos
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.Quantal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.propDecidable

variable {A : Type*} [Fintype A] [Nonempty A] [LinearOrder A]

/-- All maximizers of a finite score vector, retaining exact ties. -/
def maximizers (u : A → ℝ) : Finset A := Finset.univ.filter (fun a ↦ ∀ b, u b ≤ u a)

omit [LinearOrder A] in
theorem maximizers_nonempty (u : A → ℝ) : (maximizers u).Nonempty := by
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b ↦ ha b (Finset.mem_univ _)⟩⟩

/-- A fixed priority selects among exact ties. Gaussian errors make ties
null, but identification below does not need to assume or discard ties. -/
def winner (u : A → ℝ) : A := (maximizers u).min' (maximizers_nonempty u)

theorem winner_max (u : A → ℝ) (b : A) : u b ≤ u (winner u) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (maximizers_nonempty u))).2 b

theorem winner_eq_iff (u : A → ℝ) (a : A) :
    winner u = a ↔ (∀ b, u b ≤ u a) ∧ (∀ b, (∀ c, u c ≤ u b) → a ≤ b) := by
  constructor
  · intro h
    subst a
    refine ⟨winner_max u, ?_⟩
    intro b hb
    exact Finset.min'_le _ b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
  · rintro ⟨ha, hb⟩
    apply le_antisymm
    · exact Finset.min'_le _ a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    · exact hb _ (winner_max u)

theorem winner_of_strict (u : A → ℝ) (a : A) (h : ∀ b, b ≠ a → u b < u a) :
    winner u = a := by
  by_contra hn
  exact (not_lt_of_ge (winner_max u a)) (h _ hn)

/-- A common score offset preserves the fixed-priority winner pointwise. -/
theorem winner_offset (u : A → ℝ) (c : ℝ) : winner (fun a ↦ u a + c) = winner u := by
  have he : maximizers (fun a ↦ u a + c) = maximizers u := by
    ext a
    simp only [maximizers, Finset.mem_filter, Finset.mem_univ, true_and, add_le_add_iff_right]
  unfold winner
  congr 1

/-- A winner with a fixed learned score vector is a measurable read of
the finite error vector. The proof retains the exact priority tie regions. -/
theorem winner_measurable [MeasurableSpace A] (u : A → ℝ) :
    Measurable (fun e : A → ℝ ↦ winner (fun a ↦ u a + e a)) := by
  apply measurable_to_countable
  intro e₀
  let a := winner (fun b ↦ u b + e₀ b)
  change MeasurableSet {e : A → ℝ | winner (fun b ↦ u b + e b) = a}
  have he : {e : A → ℝ | winner (fun a ↦ u a + e a) = a} =
      {e | (∀ b, u b + e b ≤ u a + e a) ∧
        ∀ b, (∀ c, u c + e c ≤ u b + e b) → a ≤ b} := by
    ext e; exact winner_eq_iff _ _
  rw [he]
  have hmax (a : A) : MeasurableSet {e : A → ℝ | ∀ b, u b + e b ≤ u a + e a} := by
    have he : {e : A → ℝ | ∀ b, u b + e b ≤ u a + e a} =
        ⋂ b, {e | u b + e b ≤ u a + e a} := by ext e; simp
    rw [he]
    exact MeasurableSet.iInter fun b ↦ measurableSet_le
      (measurable_const.add (measurable_pi_apply b))
      (measurable_const.add (measurable_pi_apply a))
  apply (hmax a).inter
  change MeasurableSet {e : A → ℝ | ∀ b, (∀ c, u c + e c ≤ u b + e b) → a ≤ b}
  have he : {e : A → ℝ | ∀ b, (∀ c, u c + e c ≤ u b + e b) → a ≤ b} =
      ⋂ b, {e | (∀ c, u c + e c ≤ u b + e b) → a ≤ b} := by ext e; simp
  rw [he]
  apply MeasurableSet.iInter
  intro b
  by_cases hab : a ≤ b
  · simp [hab]
  · convert (hmax b).compl using 1
    ext e
    simp [hab]

/-- The specified random-utility response, including its error law. -/
def response (μ : Measure (A → ℝ)) (u : A → ℝ) (a : A) : ℝ :=
  μ.real {e | winner (fun b ↦ u b + e b) = a}

/-- The constructed finite response is a probability, including all
tie regions under its fixed priority. -/
theorem response_probability (μ : Measure (A → ℝ)) [IsProbabilityMeasure μ]
    (u : A → ℝ) : (∀ a, 0 ≤ response μ u a) ∧ (∑ a, response μ u a) = 1 := by
  let : MeasurableSpace A := ⊤
  refine ⟨fun _ ↦ measureReal_nonneg, ?_⟩
  have h := sum_measureReal_preimage_singleton (μ := μ) Finset.univ
    (fun a _ ↦ winner_measurable u (measurableSet_singleton a))
  have he : (∑ a, response μ u a) =
      ∑ a, μ.real ((fun e : A → ℝ ↦ winner (fun b ↦ u b + e b)) ⁻¹' {a}) := by
    apply Finset.sum_congr rfl
    intro a _
    apply congrArg μ.real
    ext e
    rfl
  rw [he]
  simpa using h

/-- Coupled maximizers have nonnegative score-contrast gain pointwise. -/
theorem contrast_gain_nonneg (u v e : A → ℝ) :
    0 ≤ (u (winner (fun a ↦ u a + e a)) - v (winner (fun a ↦ u a + e a))) -
      (u (winner (fun a ↦ v a + e a)) - v (winner (fun a ↦ v a + e a))) := by
  have hu := winner_max (fun a ↦ u a + e a) (winner (fun a ↦ v a + e a))
  have hv := winner_max (fun a ↦ v a + e a) (winner (fun a ↦ u a + e a))
  linarith

/-- A strict increase in one contrast gives a nonempty open error region
where the coupled winners differ in that direction. -/
theorem switch_region (u v : A → ℝ) {a b : A} (gap : u b - v b < u a - v a) :
    ∃ S : Set (A → ℝ), IsOpen S ∧ S.Nonempty ∧
      ∀ e ∈ S, winner (fun c ↦ u c + e c) = a ∧ winner (fun c ↦ v c + e c) = b := by
  let S : Set (A → ℝ) := {e | (∀ c, c ≠ a → u c + e c < u a + e a) ∧
    ∀ c, c ≠ b → v c + e c < v b + e b}
  have ho : IsOpen S := by
    apply IsOpen.inter
    · change IsOpen {e : A → ℝ | ∀ c, c ≠ a → u c + e c < u a + e a}
      have he : {e : A → ℝ | ∀ c, c ≠ a → u c + e c < u a + e a} =
          ⋂ c, {e | c ≠ a → u c + e c < u a + e a} := by ext e; simp
      rw [he]
      apply isOpen_iInter_of_finite
      intro c
      by_cases hc : c = a
      · simp [hc]
      · simpa [hc] using isOpen_lt
          (continuous_const.add (continuous_apply c))
          (continuous_const.add (continuous_apply a))
    · change IsOpen {e : A → ℝ | ∀ c, c ≠ b → v c + e c < v b + e b}
      have he : {e : A → ℝ | ∀ c, c ≠ b → v c + e c < v b + e b} =
          ⋂ c, {e | c ≠ b → v c + e c < v b + e b} := by ext e; simp
      rw [he]
      apply isOpen_iInter_of_finite
      intro c
      by_cases hc : c = b
      · simp [hc]
      · simpa [hc] using isOpen_lt
          (continuous_const.add (continuous_apply c))
          (continuous_const.add (continuous_apply b))
  have hab : a ≠ b := by intro h; subst b; exact (lt_irrefl _ gap)
  let δ := (u a - v a) - (u b - v b)
  let e := fun c ↦ if c = a then -u a else if c = b then -u b - δ / 2
    else min (-u c) (-v c - (u a - v a)) - δ - 1
  have he : e ∈ S := by
    have hd : 0 < δ := sub_pos.mpr gap
    have ha : e a = -u a := by simp [e]
    have hb : e b = -u b - δ / 2 := by simp [e, hab.symm]
    constructor
    · intro c hca
      rw [ha]
      by_cases hcb : c = b
      · subst c; rw [hb]; linarith
      · have hc : e c ≤ -u c - δ - 1 := by
          dsimp [e]; rw [ite_eq_right hca, ite_eq_right hcb]
          linarith [min_le_left (-u c) (-v c - (u a - v a))]
        linarith
    · intro c hcb
      rw [hb]
      by_cases hca : c = a
      · subst c; rw [ha]; dsimp [δ] at *; linarith
      · have hc : e c ≤ -v c - (u a - v a) - δ - 1 := by
          dsimp [e]; rw [ite_eq_right hca, ite_eq_right hcb]
          linarith [min_le_right (-u c) (-v c - (u a - v a))]
        dsimp [δ] at *; linarith
  exact ⟨S, ho, ⟨e, he⟩, fun e he ↦
    ⟨winner_of_strict _ a he.1, winner_of_strict _ b he.2⟩⟩

/-- Any full-support finite error distribution identifies every score
contrast. A coupling gives nonnegative contrast gain everywhere and strictly
positive gain on an open switching region when a contrast differs. Equality
of choice laws contradicts that gain. No convexity or identification premise
is supplied, and exact ties retain the declared priority. -/
theorem response_identifies (μ : Measure (A → ℝ)) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] (u v : A → ℝ) :
    response μ u = response μ v ↔ ∀ a b, u a - u b = v a - v b := by
  let : MeasurableSpace A := ⊤
  constructor
  · intro heq
    let wu := fun e : A → ℝ ↦ winner (fun a ↦ u a + e a)
    let wv := fun e : A → ℝ ↦ winner (fun a ↦ v a + e a)
    let d := fun a ↦ u a - v a
    have hwu : Measurable wu := winner_measurable u
    have hwv : Measurable wv := winner_measurable v
    have hmap : μ.map wu = μ.map wv := by
      apply Measure.ext_of_singleton
      intro a
      rw [Measure.map_apply hwu (measurableSet_singleton a),
        Measure.map_apply hwv (measurableSet_singleton a)]
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      exact congrFun heq a
    have hid : IdentDistrib wu wv μ μ := ⟨hwu.aemeasurable, hwv.aemeasurable, hmap⟩
    have bd (a) : ‖d a‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun b ↦ ‖d b‖) :=
      Finset.le_sup' (fun b ↦ ‖d b‖) (Finset.mem_univ a)
    have iu : Integrable (d ∘ wu) μ := MinorizedInvariant.bounded_integrable μ
      ((measurable_of_finite d).comp hwu) (fun e ↦ bd (wu e))
    have iv : Integrable (d ∘ wv) μ := MinorizedInvariant.bounded_integrable μ
      ((measurable_of_finite d).comp hwv) (fun e ↦ bd (wv e))
    have izero : (∫ e, d (wu e) - d (wv e) ∂μ) = 0 :=
      (integral_sub iu iv).trans
        (sub_eq_zero.mpr ((hid.comp (measurable_of_finite d)).integral_eq))
    have hz : (fun e ↦ d (wu e) - d (wv e)) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (contrast_gain_nonneg u v) (iu.sub iv)).mp izero
    have noGap (a b : A) : ¬(u b - v b < u a - v a) := by
      intro gap
      obtain ⟨S, ho, hne, hs⟩ := switch_region u v gap
      have hn : ∀ᵐ e ∂μ, e ∉ S := hz.mono fun e he hS ↦ by
        obtain ⟨hua, hvb⟩ := hs e hS
        change d (wu e) - d (wv e) = 0 at he
        change wu e = a at hua
        change wv e = b at hvb
        rw [hua, hvb] at he
        dsimp only [d] at he
        linarith
      have hnull : μ S = 0 := by simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hn
      exact ho.measure_ne_zero μ hne hnull
    intro a b
    have hab := le_of_not_gt (noGap a b)
    have hba := le_of_not_gt (noGap b a)
    linarith
  · intro contrasts
    let b : A := Classical.choice inferInstance
    let c := u b - v b
    have hu (a : A) : u a = v a + c := by dsimp [c]; linarith [contrasts a b]
    have hw (e : A → ℝ) : winner (fun a ↦ u a + e a) =
        winner (fun a ↦ v a + e a) := by
      have he : (fun a ↦ u a + e a) = (fun a ↦ (v a + e a) + c) := by
        funext a; rw [hu]; ring
      rw [he, winner_offset]
    funext a
    unfold response
    congr 1
    ext e
    change winner (fun b ↦ u b + e b) = a ↔ winner (fun b ↦ v b + e b) = a
    rw [hw]

/-- OM2's Gaussian quantal identification on every finite nonempty menu.
The primitive errors are independent centered Gaussians with a specified
positive variance for each action. Their joint full support is proved from
Gaussian/Lebesgue equivalence, so the response-identification step is closed. -/
theorem gaussian_response_identifies (variance : A → ℝ≥0)
    (positive : ∀ a, 0 < variance a) (u v : A → ℝ) :
    response (Measure.pi (fun a ↦ gaussianReal 0 (variance a))) u =
      response (Measure.pi (fun a ↦ gaussianReal 0 (variance a))) v ↔
        ∀ a b, u a - u b = v a - v b := by
  have (a : A) : (gaussianReal 0 (variance a)).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (positive a).ne').isOpenPosMeasure
  exact response_identifies _ u v

end
end MindFormal.Quantal
