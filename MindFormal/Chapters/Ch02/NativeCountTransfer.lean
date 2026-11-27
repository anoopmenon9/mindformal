import MindFormal.Run.ActualScalarPaths
import MindFormal.Run.ChapterBundles
import MindFormal.Run.SupportRecords

set_option linter.style.header false
set_option linter.style.whitespace false

/-! RP13 and the four-error net-lead bill on the actual activity
family. The common ranged corridor still has to be constructed for R10;
this file neither assumes a full-clause conclusion nor supplies the
remaining release, joint-focus and censored-arrival assembly for R11. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The count reads the actual constructed own history at a declared
finite time, rather than a frozen scalar proxy or an assigned record. -/
def rpNativeActivityCount (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (items : Finset (Fin N)) (level : ℝ) (t : HorizonTime (H:ℝ)) (ω : Ω) : ℕ :=
  (items.filter fun i ↦ level ≤ actualScalarPath E.own.data.toPhysicalNoiseData H i ω t).card

theorem rpNativeActivityCount_measurable (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (items : Finset (Fin N)) (level : ℝ) (t : HorizonTime (H:ℝ)) :
    Measurable (rpNativeActivityCount E H items level t) := by
  unfold rpNativeActivityCount
  simp_rw [Finset.card_filter]
  apply Finset.measurable_sum
  intro i _
  apply Measurable.ite
  · exact measurableSet_le measurable_const
      ((ContinuousMap.measurable_eval t).comp
        (actualScalarPath_measurable E.own.data.toPhysicalNoiseData H i))
  · exact measurable_const
  · exact measurable_const

/-- A pointwise corridor gives both count directions, including
threshold equality. A lower count alone supplies no maximal capacity. -/
theorem rp_count_sandwich (items : Finset (Fin N)) (x ref : Fin N → ℝ)
    (level err : ℝ) (he : ∀ i ∈ items,|x i-ref i| ≤ err) :
    (items.filter fun i ↦ level+err ≤ ref i).card ≤
      (items.filter fun i ↦ level ≤ x i).card ∧
      (items.filter fun i ↦ level ≤ x i).card ≤
        (items.filter fun i ↦ level-err ≤ ref i).card := by
  constructor
  · apply Finset.card_le_card
    intro i hi
    obtain ⟨hi,hl⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_filter.mpr
    have hb := (abs_le.mp (he i hi)).1
    exact ⟨hi,by linarith⟩
  · apply Finset.card_le_card
    intro i hi
    obtain ⟨hi,hl⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_filter.mpr
    have hb := (abs_le.mp (he i hi)).2
    exact ⟨hi,by linarith⟩

/-- The same common event carries the two native count bounds; their
probability is paid once. The deterministic corridor is an explicit
partial-transfer premise, still to be discharged at R10's full scope. -/
theorem rp_native_count_probability (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (items : Finset (Fin N)) (level err failure : ℝ) (t : HorizonTime (H:ℝ))
    (ref : Fin N → ℝ) (good : Set Ω) (hmass : 1-failure ≤ E.ground.μ.real good)
    (corridor : ∀ ω ∈ good,∀ i ∈ items,
      |actualScalarPath E.own.data.toPhysicalNoiseData H i ω t-ref i| ≤ err) :
    MeasurableSet {ω |
      (items.filter fun i ↦ level+err ≤ ref i).card ≤
        rpNativeActivityCount E H items level t ω ∧
      rpNativeActivityCount E H items level t ω ≤
        (items.filter fun i ↦ level-err ≤ ref i).card} ∧
    1-failure ≤ E.ground.μ.real {ω |
      (items.filter fun i ↦ level+err ≤ ref i).card ≤
        rpNativeActivityCount E H items level t ω ∧
      rpNativeActivityCount E H items level t ω ≤
        (items.filter fun i ↦ level-err ≤ ref i).card} := by
  have := E.ground.probability
  have hc := rpNativeActivityCount_measurable E H items level t
  refine ⟨(measurableSet_le measurable_const hc).inter
    (measurableSet_le hc measurable_const),hmass.trans (measureReal_mono ?_)⟩
  intro ω hω
  exact rp_count_sandwich items _ ref level err (corridor ω hω)

/-- Matching lower and upper certified counts determine the exact
actual count on the same event, including an empty item set. -/
theorem rp_native_count_exact (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (items : Finset (Fin N)) (level err failure : ℝ) (t : HorizonTime (H:ℝ))
    (ref : Fin N → ℝ) (good : Set Ω) (hmass : 1-failure ≤ E.ground.μ.real good)
    (corridor : ∀ ω ∈ good,∀ i ∈ items,
      |actualScalarPath E.own.data.toPhysicalNoiseData H i ω t-ref i| ≤ err)
    (equal : (items.filter fun i ↦ level+err ≤ ref i).card=
      (items.filter fun i ↦ level-err ≤ ref i).card) :
    1-failure ≤ E.ground.μ.real {ω | rpNativeActivityCount E H items level t ω=
      (items.filter fun i ↦ level+err ≤ ref i).card} := by
  have := E.ground.probability
  apply hmass.trans
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  have hb := rp_count_sandwich items _ ref level err (corridor ω hω)
  exact le_antisymm (hb.2.trans_eq equal.symm) hb.1

/-- Two coordinate errors at each of two endpoints cost four errors
in the increase of a lead. This proves net increase, not monotonicity
between the endpoints of a continuously noisy path. -/
theorem rp_net_lead_increase (x0 x1 r0 r1 : Fin N → ℝ) (i j : Fin N)
    {err : ℝ} (h0i : |x0 i-r0 i| ≤ err) (h0j : |x0 j-r0 j| ≤ err)
    (h1i : |x1 i-r1 i| ≤ err) (h1j : |x1 j-r1 j| ≤ err)
    (growth : 4*err < (r1 i-r1 j)-(r0 i-r0 j)) :
    x0 i-x0 j < x1 i-x1 j := by
  obtain ⟨_,h0i⟩ := abs_le.mp h0i
  obtain ⟨h0j,_⟩ := abs_le.mp h0j
  obtain ⟨h1i,_⟩ := abs_le.mp h1i
  obtain ⟨_,h1j⟩ := abs_le.mp h1j
  linarith

end
end MindFormal
