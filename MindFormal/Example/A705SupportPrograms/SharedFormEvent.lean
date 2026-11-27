import MindFormal.Example.A705SupportPrograms.SharedFormWeakSigned
import MindFormal.Example.A705SupportPrograms.SharedFormation

set_option linter.style.header false
set_option linter.style.longLine false

/-! 06.14's event on each actual experiment: on one measurable set of probability above
`1 - 3.493·10⁻¹⁴` the run is the shared completion's from the common start, with the original
relation/value tube, every cell's activity increments, the side contents unprompted, and the
preparation's inputs. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal
open A617PaperConsumers.Formation (Word ready horizon preparation wordInput readTime)

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)

theorem form_horizon : ((horizon : ℝ≥0) : ℝ) = 140183 / 10 := by
  simp [horizon]

/-- The standing facts of one run of 06.14's experiment. -/
structure FormRun (G : PhysicalGlobalData 6 2 Unit Unit) (stage : Fin 3) (w : Word) : Prop where
  data : G.data = canonicalPresenceData (mind amplitude).drift
  reads : G.reads = (mind amplitude).reads
  start : G.state 0 = (A617PaperConsumers.Formation.start : PhysicalState 6 2 Unit Unit).val
  cell : ∀ k < cellCount, ∀ r ∈ Icc ((k : ℝ) / 100) ((k + 1 : ℝ) / 100), ∀ i : Fin 6,
    |G.driver r.toNNReal (actRow i) - G.driver ((k : ℝ) / 100).toNNReal (actRow i)| ≤ 5 / 10 ^ 8
  tube : ∀ r ∈ Icc (0 : ℝ) (140183 / 10), ∀ d : RelVal, |G.driver r.toNNReal (relValRow d)| ≤ 1 / 20000
  input : ∀ t ∈ Icc (0 : ℝ) (140183 / 10), ∀ i : Fin 6,
    G.input t i = if t < ready then preparation stage t i else wordInput w t i

/-- One event per experiment. -/
theorem form_event (stage : Fin 3) (w : Word) :
    ∃ good : Set Ω, MeasurableSet good ∧ B.μ.real goodᶜ < 3493 / 10 ^ 17 ∧
      ∀ ω ∈ good, FormRun ((formationExperiment B hB stage w).supportHistory ω) stage w := by
  obtain ⟨good, hm, hp, hg⟩ := formation_event B hB horizon (formationWorld B stage w) form_horizon
  refine ⟨good, hm, hp.trans_lt formation_bill, fun ω hω ↦ ?_⟩
  obtain ⟨hG, htube, hcell⟩ := hg ω hω
  refine ⟨rfl, rfl, by rw [physicalGlobal_state_zero]; rfl, hcell, ?_, fun t ht i ↦ ?_⟩
  · intro r hr d
    exact htube r ⟨hr.1, hr.2.trans_eq form_horizon.symm⟩ d
  · exact formation_input B hB stage w ω hG t ⟨ht.1, ht.2.trans_eq form_horizon.symm⟩ i

theorem side_input_zero (stage : Fin 3) (w : Word) (t : ℝ) {i : Fin 6} (hi : 2 ≤ i.val) :
    (if t < ready then preparation stage t i else wordInput w t i) = 0 := by
  split_ifs
  · unfold preparation; rw [ite_eq_right (by omega)]
  · unfold wordInput A617PaperConsumers.Formation.presented
    rw [ite_eq_right]
    rintro ⟨j, hj, -⟩
    have : i.val < 2 := by rw [hj]; exact (w.2 j).isLt
    omega

theorem FormRun.side {G : PhysicalGlobalData 6 2 Unit Unit} {stage : Fin 3} {w : Word} (F : FormRun G stage w) :
    ∀ s ∈ Icc (0 : ℝ) (140183 / 10), ∀ i : Fin 6, 2 ≤ i.val → G.input s i = 0 := fun s hs i hi ↦ by
  rw [F.input s hs i]; exact side_input_zero stage w s hi

theorem ready_eq : ready = 14010 := rfl

theorem FormRun.strong {G : PhysicalGlobalData 6 2 Unit Unit} {stage : Fin 3} {w : Word} (F : FormRun G stage w)
    (hs : stage ≠ 0) : ∀ s ∈ Icc (0 : ℝ) 4000, G.input s 0 = 100 ∧ G.input s 1 = 100 := fun s hs' ↦ by
  have hH : s ∈ Icc (0 : ℝ) (140183 / 10) := ⟨hs'.1, hs'.2.trans (by norm_num)⟩
  have hr : s < ready := by rw [ready_eq]; linarith [hs'.2]
  rw [F.input s hH 0, F.input s hH 1, ite_eq_left hr, ite_eq_left hr]
  unfold preparation
  simp [hs, hs'.1, hs'.2]

theorem FormRun.pause {G : PhysicalGlobalData 6 2 Unit Unit} {w : Word} (F : FormRun G 2 w) :
    ∀ s ∈ Ioo 4000 5000, G.input s 0 = 0 ∧ G.input s 1 = 0 := fun s hs' ↦ by
  have hH : s ∈ Icc (0 : ℝ) (140183 / 10) := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  have hr : s < ready := by rw [ready_eq]; linarith [hs'.2]
  rw [F.input s hH 0, F.input s hH 1, ite_eq_left hr, ite_eq_left hr]
  unfold preparation
  have h1 : ¬ s ≤ 4000 := by linarith [hs'.1]
  have h2 : ¬ 5000 ≤ s := by linarith [hs'.2]
  simp [h1, h2]

theorem FormRun.weak {G : PhysicalGlobalData 6 2 Unit Unit} {w : Word} (F : FormRun G 2 w) :
    ∀ s ∈ Icc (5000 : ℝ) 14000, G.input s 0 = 1 / 2 ∧ G.input s 1 = 1 / 2 := fun s hs' ↦ by
  have hH : s ∈ Icc (0 : ℝ) (140183 / 10) := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  have hr : s < ready := by rw [ready_eq]; linarith [hs'.2]
  rw [F.input s hH 0, F.input s hH 1, ite_eq_left hr, ite_eq_left hr]
  unfold preparation
  have h1 : ¬ s ≤ 4000 := by linarith [hs'.1]
  simp [h1, hs'.1, hs'.2]

/-- On the event, the rehearsed preparation's signed writers. -/
theorem rehearsed_signed {G : PhysicalGlobalData 6 2 Unit Unit} {w : Word} (F : FormRun G 2 w)
    (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :
    (34 / 10000 : ℝ) < (∫ s in (10502 : ℝ)..14000, errorWriter G i j s) ∧
      (∫ s in (5000 : ℝ)..14000, bindingWriter G i j s) < -(911 / 1000 : ℝ) :=
  weak_signed G F.data F.reads F.start F.cell F.tube F.side (F.strong (by decide)) F.pause F.weak i j hi hj

end
end MindFormal.A705SupportPrograms.Shared
