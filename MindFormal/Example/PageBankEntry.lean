import MindFormal.Example.PageBankHeader
import MindFormal.Example.PageBankClocks
import MindFormal.Example.PageBankPresentation
set_option linter.style.header false

/-! The entering event uses only the state at the first native act. -/
namespace MindFormal.PageBank.InWorld
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The common full-state entry bounds at any relation allowance. -/
def boundsRegion (R : ℝ) : Set (PhysicalState 3 2 Unit Unit) := {z |
  (∀ i, mindActivity z.val i ≤ 91 / 100) ∧
  (∀ i, mindTrace z.val i () ≤ 1) ∧
  ∀ i j, |mindRelation z.val i j| ≤ R}

theorem boundsRegion_measurable (R : ℝ) : MeasurableSet (boundsRegion R) := by
  have hc (c : PageFamily.Coord 3) :
      Measurable (fun z : PhysicalState 3 2 Unit Unit ↦ z.val c) :=
    (measurable_pi_apply c).comp measurable_subtype_coe
  unfold boundsRegion
  simp only [ofPred_and, ofPred_forall, mindActivity, mindTrace, mindRelation]
  refine (MeasurableSet.iInter fun i ↦ measurableSet_le (hc (.inr (.inl i)))
    measurable_const).inter ?_
  refine (MeasurableSet.iInter fun i ↦ measurableSet_le (hc (.inr (.inr (.inr (i, ())))))
    measurable_const).inter ?_
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    measurableSet_le (hc (.inl (i, j))).abs measurable_const

/-- The bank's entering region includes its actual C qualification and
excludes wrong header actors, while retaining all values. -/
def headerRegion : Set (PhysicalState 3 2 Unit Unit) := {z |
  (∀ i, mindActivity z.val i ≤ 91 / 100) ∧
  (∀ i, mindTrace z.val i () ≤ 1) ∧
  (∀ i j, |mindRelation z.val i j| ≤ 5) ∧
  (3 / 10 : ℝ) ≤ PageFamily.score (1 / 1000)
    (mindActivity z.val 2, mindValue z.val 2) ∧
  ∀ i : Fin 3, i ≠ 2 → PageFamily.score (1 / 1000)
    (mindActivity z.val i, mindValue z.val i) < 4 / 1000}

theorem headerRegion_measurable : MeasurableSet headerRegion := by
  have hm (i : Fin 3) : Measurable (fun z : PhysicalState 3 2 Unit Unit ↦
      PageFamily.score (1 / 1000) (mindActivity z.val i, mindValue z.val i)) :=
    (PageFamily.score_regular (1 / 1000)).continuous.measurable.comp
      (measurable_subtype_coe.comp (physicalReadState i).continuous.measurable)
  have hscore : MeasurableSet {z : PhysicalState 3 2 Unit Unit |
      (3 / 10 : ℝ) ≤ PageFamily.score (1 / 1000)
        (mindActivity z.val 2, mindValue z.val 2) ∧
      ∀ i : Fin 3, i ≠ 2 → PageFamily.score (1 / 1000)
        (mindActivity z.val i, mindValue z.val i) < 4 / 1000} := by
    simp only [ofPred_and, ofPred_forall]
    exact (measurableSet_le measurable_const (hm 2)).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ : i ≠ 2 ↦
        measurableSet_lt (hm i) measurable_const)
  simpa only [headerRegion, boundsRegion, ofPred_and, inter_assoc] using
    (boundsRegion_measurable 5).inter hscore

variable {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
variable (P : Program M n) (s : ℝ) (hs : 0 < s)
  (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G) (H : ℝ≥0)
  (W : ConstructedWorld (PageFamily.mind (parameters s hs)) G)

local notation "bank" => experimentWorld P s hs G hG H W

/-- The event used to enter the product induction is known at the header
clock. It does not condition on any innovation after that clock. -/
def headerReady : Set Ω := {ω |
  ((bank).supportHistory ω).path (headerClock P s hs G hG H W ω) ∈ headerRegion}

theorem headerReady_known :
    MeasurableSet[(headerClock_stopping P s hs G hG H W).measurableSpace]
      (headerReady P s hs G hG H W) :=
  headerRegion_measurable.preimage (header_state_measurable P s hs G hG H W)

variable (ω : Ω)
local notation "run" => StateExperiment.supportHistory (experimentWorld P s hs G hG H W) ω

/-- The earlier header estimate supplies this stopped entering event. The
full .01 noise event is used only as a sufficient event for its probability. -/
theorem headerReady_of_small
    (hinput : ∀ r ∈ Ioc 0 (headerClock P s hs G hG H W ω : ℝ),
      (run).input r = PageDelivery.header)
    (hξx : ∀ r ∈ Icc 0 (1 / 100 : ℝ), ∀ i,
      |(run).driver r.toNNReal (.inr (.inl i))| ≤ 1 / 1000)
    (hξW : ∀ r ∈ Icc 0 (1 / 100 : ℝ), ∀ i j,
      |(run).driver r.toNNReal (.inl (i, j))| ≤ 1 / 1000) :
    ω ∈ headerReady P s hs G hG H W := by
  obtain ⟨τ, ht, he, hx, hr, hW⟩ := header_first P s hs G hG H W ω hinput hξx hξW
  have hc := headerClock_hit P s hs G hG H W (1 / 100) ω he ht.2
  change (run).path (headerClock P s hs G hG H W ω) ∈ headerRegion
  rw [hc]
  change (run).realPath τ ∈ headerRegion
  have hq := ((((run).native (1 / 100) false).search 0).attained τ 2 he).2.2
  change 0 ≤ (run).reads.output (physicalReadState 2 ((run).realPath τ)) -
    (3 / 10 : ℝ) at hq
  refine ⟨fun i ↦ (hx i).le.trans (by norm_num), fun i ↦ (hr i).le,
    fun i j ↦ (hW i j).le.trans (by norm_num), ?_, ?_⟩
  · change (3 / 10 : ℝ) ≤ (run).reads.output (physicalReadState 2 ((run).realPath τ))
    linarith
  · intro i hi
    apply header_wrong_score P s hs G hG H W ω ht.1 ht.2 _
      (fun r hrr k ↦ hξx r ⟨hrr.1, hrr.2.trans ht.2⟩ k)
      (fun r hrr k l ↦ hξW r ⟨hrr.1, hrr.2.trans ht.2⟩ k l) hi
    intro r hrr
    exact hinput r (by simpa only [hc, Real.coe_toNNReal _ ht.1] using hrr)

/-- Membership of the stopped entering event proves the actual first native
label and all entering state bounds, on every adequate finite horizon. -/
theorem headerReady_native (hready : ω ∈ headerReady P s hs G hG H W)
    (B : ℝ≥0) (hB : headerClock P s hs G hG H W ω ≤ B) :
    let τ : ℝ := headerClock P s hs G hG H W ω
    (((run).native B false).search 0).event = some (τ, 2) ∧
      (∀ i, mindActivity ((run).state τ) i ≤ 91 / 100) ∧
      (∀ i, mindTrace ((run).state τ) i () ≤ 1) ∧
      ∀ i j, |mindRelation ((run).state τ) i j| ≤ 5 := by
  let τ := headerClock P s hs G hG H W ω
  let S := (run).native τ false
  have hz : (run).realPath (τ : ℝ) ∈ headerRegion := by
    change (run).path τ ∈ headerRegion at hready
    simpa only [PhysicalGlobalData.realPath, ContinuousMap.coe_mk, Real.toNNReal_coe]
      using hready
  have hq : 0 ≤ (run).reads.guards false ((run).realPath τ) 2 := by
    change 0 ≤ (run).reads.output (physicalReadState 2 ((run).realPath τ)) - (3 / 10 : ℝ)
    exact sub_nonneg.mpr hz.2.2.2.1
  obtain ⟨t, i, he, ht⟩ := native_qualified_by (S.search 0)
    ⟨by rw [S.initial_release]; exact τ.coe_nonneg, le_rfl⟩ 2 hq
  have ha := (S.search 0).attained t i he
  have ht0 : 0 ≤ t := by simpa only [S.initial_release] using ha.1
  have hc := headerClock_hit P s hs G hG H W τ ω he
    (ht.trans (show (τ : ℝ) ≤ 1 / 100 from headerClock_le P s hs G hG H W ω))
  have hteq : t = (τ : ℝ) := by
    have hh := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hc
    rw [Real.coe_toNNReal _ ht0] at hh
    exact hh.symm
  subst t
  have hi : i = 2 := by
    by_contra hn
    have hw := hz.2.2.2.2 i hn
    have hhit := ha.2.2
    change 0 ≤ (run).reads.output (physicalReadState i ((run).realPath τ)) -
      (3 / 10 : ℝ) at hhit
    change (run).reads.output (physicalReadState i ((run).realPath τ)) < 4 / 1000 at hw
    linarith
  subst i
  have heB := native_schedule_horizon_compatible (show (τ : ℝ) ≤ B from hB)
    S ((run).native B false) 0
  rw [he] at heB
  exact ⟨((censorNativeEvent_some τ _ (τ, 2)).mp heB.symm).1, hz.1, hz.2.1, hz.2.2.1⟩

end
end MindFormal.PageBank.InWorld

namespace MindFormal.PageBank
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
variable (P : Program M n) (s : ℝ) (hs : 0 < s)
  (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G) (H : ℝ≥0)
/-- The original header region; no world enters its definition. -/
abbrev headerRegion := InWorld.headerRegion
/-- Measurability of the original header region. -/
abbrev headerRegion_measurable := InWorld.headerRegion_measurable

/-- The delivered exact-world instance of `InWorld.headerReady`. -/
abbrev headerReady := @InWorld.headerReady Ω _ M n P s hs G hG H
  (experiment P s hs G hG H).world

/-- The delivered exact-world instance of `InWorld.headerReady_known`. -/
abbrev headerReady_known := @InWorld.headerReady_known Ω _ M n P s hs G hG H
  (experiment P s hs G hG H).world

/-- The delivered exact-world instance of `InWorld.headerReady_native`. -/
abbrev headerReady_native := @InWorld.headerReady_native Ω _ M n P s hs G hG H
  (experiment P s hs G hG H).world

variable (ω : Ω)
local notation "bank" => experiment P s hs G hG H
local notation "run" => StateExperiment.supportHistory (experiment P s hs G hG H) ω

/-- The earlier header estimate supplies this stopped entering event. The
full .01 noise event is used only as a sufficient event for its probability. -/
theorem headerReady_of_small
    (hω : (bank).own.data.toPhysicalNoiseData.Good ω)
    (hξx : ∀ r ∈ Icc 0 (1 / 100 : ℝ), ∀ i,
      |(run).driver r.toNNReal (.inr (.inl i))| ≤ 1 / 1000)
    (hξW : ∀ r ∈ Icc 0 (1 / 100 : ℝ), ∀ i j,
      |(run).driver r.toNNReal (.inl (i, j))| ≤ 1 / 1000) :
    ω ∈ headerReady P s hs G hG H := by
  apply InWorld.headerReady_of_small P s hs G hG H (bank).world ω _ hξx hξW
  intro t ht
  exact (input_from_record P s hs G hG H ω hω
    (headerClock P s hs G hG H ω) t ⟨ht.1.le, ht.2⟩).trans
    (InWorld.presented_header P s hs G hG H (bank).world ω ht.2)


end
end MindFormal.PageBank
