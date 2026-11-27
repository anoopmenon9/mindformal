import MindFormal.Example.TaskPreparations.LearnerInput
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Full II for the learner. Saturation bounds the drive and gain globally,
so relation closure does not presuppose the learner's value estimate. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem learner_relation_path {Ω : Type*} [MeasurableSpace Ω]
    (speed : ℚ) (hspeed : 0 < speed)
    (G : EquationGround Ω (Coord 5)) (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (learnerExperiment speed hspeed G hG).own.data.toPhysicalNoiseData.Good ω)
    (hnoise : ∀ t ∈ Icc (0 : ℝ) 2, ∀ c,
      |((learnerExperiment speed hspeed G hG).supportHistory ω).driver t.toNNReal c| ≤ tiny) :
    ∀ t ∈ Icc (0 : ℝ) 2, ∀ i j,
      |mindRelation (((learnerExperiment speed hspeed G hG).supportHistory ω).state t) i j| <
        200000 * tiny := by
  let E := learnerExperiment speed hspeed G hG
  let F := E.supportHistory ω
  have hstart : F.state 0 = (E.start.state ω).val := physicalGlobal_state_zero F
  have hW0 (i j : Fin 5) : mindRelation (F.state 0) i j = 0 := by
    rw [hstart]
    change ((0 : ℚ) : ℝ) = 0
    norm_num
  have htiny := tiny_pos
  have hc (p : Fin 5 × Fin 5) : Continuous (fun t : ℝ≥0 ↦
      |mindRelation (F.state t) p.1 p.2|) :=
    (((continuous_apply _).comp F.state.continuous).comp continuous_subtype_val).abs
  have hb := continuous_prefix_barrier (T := 2)
    (fun t (p : Fin 5 × Fin 5) ↦ |mindRelation (F.state t) p.1 p.2|)
    (fun _ ↦ 200000 * tiny) hc
    (fun p ↦ by simpa [hW0] using (show (0 : ℝ) ≤ 200000 * tiny by positivity)) ?_
  · intro t ht i j
    simpa only [Real.coe_toNNReal t ht.1] using
      hb t.toNNReal (by simpa using Real.toNNReal_le_toNNReal ht.2) (i, j)
  intro t ht hclosed s hs p
  have hs2 : (s : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨s.coe_nonneg, by exact_mod_cast hs.trans ht⟩
  have hcoef (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) s) :
      |assembledDrift F.data (F.input u) (F.pulse u) (F.state u) (.inl p)| ≤ 13000 * tiny := by
    have hu2 : u ∈ Icc (0 : ℝ) 2 := ⟨hu.1.le, hu.2.le.trans hs2.2⟩
    have hb := learner_activity_trace speed hspeed G hG ω hnoise u hu2
    have hi := learner_input speed hspeed G hG ω hω hu.1.le
    have hp (j) : F.data.presence (mindTrace (F.state u) j) = mindTrace (F.state u) j () := by
      change (mind (learnerData speed) (learner_admissible speed hspeed)).drift.presence _ = _
      unfold learnerData
      rw [table_presence]
    have hbeta : F.data.β = 1 / 2 := by change ((1 / 2 : ℚ) : ℝ) = _; norm_num
    have hW (i j) : |mindRelation (F.state u) i j| ≤ 300 := by
      have hh := hclosed u.toNNReal (by
        simpa using Real.toNNReal_le_toNNReal (hu.2.le.trans (show (s : ℝ) ≤ t from hs))) (i, j)
      rw [Real.coe_toNNReal u hu.1.le] at hh
      exact hh.trans (by norm_num [tiny])
    have hd (i) : |F.data.drive (F.input u i) (F.pulse u i) (mindValue (F.state u) i)| ≤ 101 := by
      have hh := drive_bounds (hi.1 i).1 (F.pulse_mem u i) (mindValue (F.state u) i)
      change |drive (F.input u i) (F.pulse u i) (mindValue (F.state u) i)| ≤ _
      rw [abs_of_nonneg ((hi.1 i).1.trans hh.1)]
      have hsmall : 201 * tiny < 1 := by norm_num [tiny]
      nlinarith [(hi.1 i).2]
    have hg : |F.data.gain (fun a b ↦ |assembledResidual F.data (F.input u) (F.state u) a b|)| ≤
        2 * tiny := by
      have hh := gain_bounds (fun a b ↦ |assembledResidual F.data (F.input u) (F.state u) a b|)
        (fun _ _ ↦ abs_nonneg _)
      change |PageFamily.gain tiny
        (fun a b ↦ |assembledResidual F.data (F.input u) (F.state u) a b|)| ≤ _
      rw [abs_of_pos (tiny_pos.trans_le hh.1)]
      exact hh.2.le
    exact (relation_bound (by norm_num) F.data (F.state u) (F.input u) (F.pulse u) hbeta
      (fun j ↦ by rw [hp, abs_of_nonneg (hb.2.1 j).1]; exact (hb.2.1 j).2)
      (fun j ↦ by rw [abs_of_nonneg (hb.1 j).1]; exact (hb.1 j).2) hW hd hg p.1 p.2).le
  have he := F.coord_bound (.inl p) rfl s.coe_nonneg hcoef
  change |mindRelation (F.state s) p.1 p.2 - mindRelation (F.state 0) p.1 p.2| ≤ _ at he
  rw [hW0, sub_zero] at he
  have hn := hnoise s hs2 (.inl p)
  have hmul := mul_le_mul_of_nonneg_left hs2.2 (show 0 ≤ 13000 * tiny by positivity)
  linarith

end
end MindFormal.TaskPreparations
