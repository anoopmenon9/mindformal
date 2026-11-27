import MindFormal.Run.ActualScalarPaths
import MindFormal.Run.ScalarPassageBounds
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
    {S : PhysicalNoiseData Ω N n T Λ J 𝒩} [IsProbabilityMeasure S.μ]
    {H : ℝ≥0} {R : FrozenReference S.data H}

/-- 02.20 / SE1, B5: target enclosure on the derived corridor event, needed only up
to the first actual activity hit. This is a coefficient/target assumption;
it contains no path comparison or probability of passing. -/
def ScalarTargetEnclosure (P : FrozenCorridorControl S R) (i : Fin N)
    (a lo hi : ℝ) : Prop :=
  ∀ z ∈ P.good, ∀ t : HorizonTime (H : ℝ),
    (∀ s : HorizonTime (H : ℝ), s < t → actualScalarPath S H i z s < a) →
    let D := (S.globalData z).toFinite H
    lo ≤ D.scalarTarget D.coupledHistory i t ∧ D.scalarTarget D.coupledHistory i t ≤ hi

/-- 02.20 / SE1, B5. On the constructed measurable corridor, a
target enclosure up to the first actual hit orders both constructed OU
comparisons through that hit. The initial value and innovation are the actual
ones; the allowance is P.failure. No path ordering is an input. -/
theorem corridor_scalar_comparison (P : FrozenCorridorControl S R) (i : Fin N)
    {a lo hi : ℝ} (he : ScalarTargetEnclosure P i a lo hi) :
    ∀ z ∈ P.good, ∀ t : HorizonTime (H : ℝ),
      (∀ s : HorizonTime (H : ℝ), s < t → actualScalarPath S H i z s < a) →
      actualScalarOU S H i lo z t ≤ actualScalarPath S H i z t ∧
        actualScalarPath S H i z t ≤ actualScalarOU S H i hi z t := by
  intro z hz t hbefore
  apply actualScalar_comparison S H i z t
  intro s hst
  exact he z hz s (fun r hrs ↦ hbefore r (hrs.trans_le hst))

/-- 02.20 / SE1, B5 universal enclosure. For every run and every
derived corridor, the full normalized target lies between zero and 1-g,
without further coefficient control. Tighter bounds can be supplied by
verified target estimates on the same corridor. -/
theorem corridor_scalar_universal_enclosure (P : FrozenCorridorControl S R)
    (i : Fin N) (a : ℝ) : ScalarTargetEnclosure P i a 0 (1-S.data.activity.g) := by
  intro z _ t _
  let D := (S.globalData z).toFinite H
  have hb := assembledTarget_bounds D.data (D.world.input (D.coupledHistory false).val t)
    (historyPulse (D.pause true) (D.coupledHistory true).val t)
    ((D.response D.coupledHistory).IccExtend H.coe_nonneg t) i
  exact ⟨hb.1,hb.2.le⟩

/-- 02.20 / SE1, B5--B6: construct ScalarPassage's common-event and comparison fields
for the actual activity. This B5 constructor records the TWO EXACT comparison
event masses as its bounds; B6 replaces them by explicit estimates below.
Primitive data, a verified reference/corridor control and
the stopped target enclosure are the only premises. All searches and hit
measurability are derived. This does not claim an exact passage formula. -/
def corridorScalarPassage (P : FrozenCorridorControl S R) (i : Fin N)
    (a lo hi : ℝ) (he : ScalarTargetEnclosure P i a lo hi) :
    ScalarPassage S.μ
      (fun z ↦ (actualScalarOU S H i lo z).IccExtend H.coe_nonneg)
      (fun z ↦ (actualScalarPath S H i z).IccExtend H.coe_nonneg)
      (fun z ↦ (actualScalarOU S H i hi z).IccExtend H.coe_nonneg) H a
      (S.μ.real {z | scalarHit a (actualScalarOU S H i lo z)})
      (S.μ.real {z | scalarHit a (actualScalarOU S H i hi z)}) P.failure where
  good := P.good
  measurable_good := (frozen_good_spec P).1
  failure := by
    have hc := probReal_add_probReal_compl (μ := S.μ) (frozen_good_spec P).1
    linarith [(frozen_good_spec P).2.1]
  actual_search := fun z _ ↦ scalarNativeSearch H.coe_nonneg a (actualScalarPath S H i z)
  comparison := by
    intro z hz t ht hbefore
    let t' : HorizonTime (H : ℝ) := ⟨t,ht⟩
    have hb := corridor_scalar_comparison P i he z hz t' (by
      intro s hst
      have hs := hbefore s s.property.1 hst
      change Set.IccExtend H.coe_nonneg (actualScalarPath S H i z) (s : ℝ) < a at hs
      rwa [Set.IccExtend_val] at hs)
    change Set.IccExtend H.coe_nonneg (actualScalarOU S H i lo z) (t' : ℝ) ≤
      Set.IccExtend H.coe_nonneg (actualScalarPath S H i z) (t' : ℝ) ∧
      Set.IccExtend H.coe_nonneg (actualScalarPath S H i z) (t' : ℝ) ≤
      Set.IccExtend H.coe_nonneg (actualScalarOU S H i hi z) (t' : ℝ)
    simpa only [Set.IccExtend_val] using hb
  measurable_actual := by
    simpa only [← scalarHit_iff_extension H.coe_nonneg] using
      scalarHit_measurable (actualScalarPath_measurable S H i) a
  measurable_comparisons := by
    constructor <;> simpa only [← scalarHit_iff_extension H.coe_nonneg] using
      scalarHit_measurable (actualScalarOU_measurable S H i _) a
  lower_passage := by simp only [← scalarHit_iff_extension H.coe_nonneg,le_refl]
  upper_passage := by simp only [← scalarHit_iff_extension H.coe_nonneg,le_refl]

/-- 02.20 / SE1, B5 / SE1 sandwich for the ACTUAL constructed run. Under primitive
data, a probability measure, verified reference/corridor
control and stopped target enclosure, actual finite-time passage lies between
the two same-innovation OU passage probabilities minus/plus P.failure.
Both hits are measurable and the actual first hit is native. No independence
between the enclosure event and the innovation is required. -/
theorem corridor_scalar_passage_sandwich (P : FrozenCorridorControl S R)
    (i : Fin N) (a lo hi : ℝ) (he : ScalarTargetEnclosure P i a lo hi) :
    S.μ.real {z | scalarHit a (actualScalarOU S H i lo z)} - P.failure ≤
      S.μ.real {z | ∃ t ∈ Icc 0 (H : ℝ), a ≤ mindActivity ((S.globalData z).state t) i} ∧
    S.μ.real {z | ∃ t ∈ Icc 0 (H : ℝ), a ≤ mindActivity ((S.globalData z).state t) i} ≤
      S.μ.real {z | scalarHit a (actualScalarOU S H i hi z)} + P.failure := by
  have hevent : {z | ∃ t ∈ Icc 0 (H : ℝ), a ≤
      (actualScalarPath S H i z).IccExtend H.coe_nonneg t} =
      {z | ∃ t ∈ Icc 0 (H : ℝ), a ≤ mindActivity ((S.globalData z).state t) i} := by
    ext z
    apply exists_congr
    intro t
    apply and_congr_right
    intro ht
    change a ≤ Set.IccExtend H.coe_nonneg (actualScalarPath S H i z) t ↔ _
    rw [Set.IccExtend_of_mem H.coe_nonneg (actualScalarPath S H i z) ht]
    rfl
  simpa only [hevent] using scalar_passage_sandwich S.μ (corridorScalarPassage P i a lo hi he)

end
end MindFormal
