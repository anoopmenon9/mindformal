import MindFormal.Example.A617PaperConsumers.NORHeader
import MindFormal.Example.A617PaperConsumers.NORRouting

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.NOR
noncomputable section
open Set MeasureTheory
open scoped NNReal

def boundsRegion (N : ℕ) (R : ℝ) : Set (PhysicalState N 2 (Fin 2) Unit) := {z |
  (∀ i, mindActivity z.val i ≤ 91 / 100) ∧ (∀ i, mindTrace z.val i () ≤ 1) ∧
  ∀ i j, |mindRelation z.val i j| ≤ R}

theorem boundsRegion_measurable (N : ℕ) (R : ℝ) : MeasurableSet (boundsRegion N R) := by
  have hc (c : Coord N) : Measurable (fun z : PhysicalState N 2 (Fin 2) Unit ↦ z.val c) :=
    (measurable_pi_apply c).comp measurable_subtype_coe
  unfold boundsRegion
  simp only [ofPred_and, ofPred_forall, mindActivity, mindTrace, mindRelation]
  refine (MeasurableSet.iInter fun i ↦ measurableSet_le (hc (.inr (.inl i)))
      measurable_const).inter ?_
  refine (MeasurableSet.iInter fun i ↦
    measurableSet_le (hc (.inr (.inr (.inr (i, ()))))) measurable_const).inter ?_
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    measurableSet_le (hc (.inl (i, j))).abs measurable_const

def headerRegion {N : ℕ} (hN : 5 ≤ N) : Set (PhysicalState N 2 (Fin 2) Unit) := {z |
  z ∈ boundsRegion N 5 ∧
  (3 / 10 : ℝ) ≤ score (1 / 10000) (mindActivity z.val (label hN 2), mindValue z.val (label hN 2)) ∧
  ∀ i, i ≠ label hN 2 → score (1 / 10000) (mindActivity z.val i, mindValue z.val i) < 21 / 10000}

theorem headerRegion_measurable {N : ℕ} (hN : 5 ≤ N) : MeasurableSet (headerRegion hN) := by
  have hm (i : Fin N) : Measurable (fun z : PhysicalState N 2 (Fin 2) Unit ↦
      score (1 / 10000) (mindActivity z.val i, mindValue z.val i)) :=
    (score_regular (1 / 10000)).continuous.measurable.comp
      (measurable_subtype_coe.comp (physicalReadState i).continuous.measurable)
  unfold headerRegion
  simp only [ofPred_and, ofPred_forall]
  exact (boundsRegion_measurable N 5).inter
    ((measurableSet_le measurable_const (hm (label hN 2))).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ : i ≠ label hN 2 ↦
      measurableSet_lt (hm i) measurable_const))

variable {Ω : Type*} [MeasurableSpace Ω] {N M n : ℕ}
  (hN : 5 ≤ N) (s : ℝ) (hs : 0 < s) (P : PageBank.Program M n)
  (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B) (H : ℝ≥0)

local notation "bank" => experiment hN s hs P B hB H

def headerReady : Set Ω := {ω | ((bank).supportHistory ω).path
  (cappedFirstAct ((bank).supportHistory ω)) ∈ headerRegion hN}

theorem headerReady_known : MeasurableSet[(cappedFirstAct_stopping (bank)).measurableSpace]
    (headerReady hN s hs P B hB H) :=
  (headerRegion_measurable hN).preimage
    (stopped_state_measurable (bank) _ (cappedFirstAct_stopping (bank)))

variable (ω : Ω)
local notation "run" => StateExperiment.supportHistory (experiment hN s hs P B hB H) ω

theorem start_zero : (run).state 0 = 0 := by rw [physicalGlobal_state_zero]; rfl

theorem headerReady_of_small (hω : (bank).own.data.toPhysicalNoiseData.Good ω)
    (hξx : ∀ r ∈ Icc 0 (1 / 100 : ℝ), ∀ i, |(run).driver r.toNNReal (.inr (.inl i))| ≤ 1 / 1000)
    (hξW : ∀ r ∈ Icc 0 (1 / 100 : ℝ), ∀ i j, |(run).driver r.toNNReal (.inl (i, j))| ≤ 1 / 1000) :
    ω ∈ headerReady hN s hs P B hB H := by
  have hinput := header_input hN s hs P B hB H ω hω
  obtain ⟨τ, ht, he, hx, hr, hw⟩ := header_first hN s (run) rfl
    (start_zero hN s hs P B hB H ω) rfl hinput.1 hinput.2 hξx hξW
  have hc := cappedFirstAct_hit (run) (1 / 100) he ht.2
  change (run).path (cappedFirstAct (run)) ∈ headerRegion hN
  rw [hc]
  change (run).realPath τ ∈ headerRegion hN
  have hq := ((((run).native (1 / 100) false).search 0).attained τ (label hN 2) he).2.2
  rw [action_guard hN s (run) rfl] at hq
  rw [ite_eq_left (show (label hN 2).val < 3 by norm_num [label])] at hq
  refine ⟨⟨fun i ↦ (hx i).le.trans (by norm_num), fun i ↦ (hr i).le,
    fun i j ↦ (hw i j).le.trans (by norm_num)⟩, ?_, ?_⟩
  · change (3 / 10 : ℝ) ≤ (run).reads.output (physicalReadState (label hN 2) ((run).realPath τ))
    linarith
  · intro i hi
    apply header_wrong_score hN s (run) rfl (start_zero hN s hs P B hB H ω) rfl ht.1 ht.2 _ _
      (fun r hrr k ↦ hξx r ⟨hrr.1, hrr.2.trans ht.2⟩ k)
      (fun r hrr k l ↦ hξW r ⟨hrr.1, hrr.2.trans ht.2⟩ k l) hi
    · intro r hrr
      exact hinput.1 r (by simpa only [hc, Real.coe_toNNReal _ ht.1] using hrr)
    · intro r hrr
      exact hinput.2 r (by simpa only [hc, Real.coe_toNNReal _ ht.1] using hrr)

theorem headerReady_native (hready : ω ∈ headerReady hN s hs P B hB H)
    (D : ℝ≥0) (hD : cappedFirstAct (run) ≤ D) :
    let τ : ℝ := cappedFirstAct (run)
    (((run).native D false).search 0).event = some (τ, label hN 2) ∧
      (∀ i, mindActivity ((run).state τ) i ≤ 91 / 100) ∧
      (∀ i, mindTrace ((run).state τ) i () ≤ 1) ∧
      ∀ i j, |mindRelation ((run).state τ) i j| ≤ 5 := by
  let τ := cappedFirstAct (run)
  let S := (run).native τ false
  have hz : (run).realPath (τ : ℝ) ∈ headerRegion hN := by
    change (run).path τ ∈ headerRegion hN at hready
    simpa only [PhysicalGlobalData.realPath, ContinuousMap.coe_mk, Real.toNNReal_coe] using hready
  have hq : 0 ≤ (run).reads.guards false ((run).realPath τ) (label hN 2) := by
    rw [action_guard hN s (run) rfl]
    rw [ite_eq_left (show (label hN 2).val < 3 by norm_num [label])]
    exact sub_nonneg.mpr hz.2.1
  obtain ⟨t, i, he, ht⟩ := native_qualified_by (S.search 0)
    ⟨by rw [S.initial_release]; exact τ.coe_nonneg, le_rfl⟩ (label hN 2) hq
  have ha := (S.search 0).attained t i he
  have ht0 : 0 ≤ t := by simpa only [S.initial_release] using ha.1
  have hc := cappedFirstAct_hit (run) τ he (ht.trans (cappedFirstAct_le (run)))
  have hteq : t = (τ : ℝ) := by
    have hh := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hc
    rw [Real.coe_toNNReal _ ht0] at hh
    exact hh.symm
  subst t
  have hi : i = label hN 2 := by
    by_contra hn
    have hw := hz.2.2 i hn
    have hhit := ha.2.2
    rw [action_guard hN s (run) rfl] at hhit
    change (run).reads.output (physicalReadState i ((run).realPath τ)) < 21 / 10000 at hw
    split_ifs at hhit <;> linarith
  subst i
  have heD := native_schedule_horizon_compatible (show (τ : ℝ) ≤ D from hD)
    S ((run).native D false) 0
  rw [he] at heD
  exact ⟨((censorNativeEvent_some τ _ (τ, label hN 2)).mp heD.symm).1,
    hz.1.1, hz.1.2.1, hz.1.2.2⟩

end
end MindFormal.A617PaperConsumers.Moving.NOR
