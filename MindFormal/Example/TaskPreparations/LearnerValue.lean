import MindFormal.Example.TaskPreparations.LearnerInput
import MindFormal.Example.TaskPreparations.LearnerReference
import MindFormal.Example.TaskPreparations.LearnerDamping
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Full III on the learner's native path. The temporary value cap is
removed by continuity; the reference pair is used only inside the proved estimate. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

theorem learner_value_prefix (speed : ℚ) (hspeed : 0 < speed) (hs1 : speed ≤ 1)
    (G : EquationGround Ω (Coord 5)) (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (learnerExperiment speed hspeed G hG).own.data.toPhysicalNoiseData.Good ω)
    (hnoise : ∀ t ∈ Icc (0 : ℝ) 2, ∀ c,
      |((learnerExperiment speed hspeed G hG).supportHistory ω).driver t.toNNReal c| ≤ tiny)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2)
    (hcap : ∀ s ∈ Icc (0 : ℝ) t, ∀ i b,
      |mindValue (((learnerExperiment speed hspeed G hG).supportHistory ω).state s) i b ()| ≤ 2)
    (i : Fin 5) (b : Fin 2) :
    |mindValue (((learnerExperiment speed hspeed G hG).supportHistory ω).state t) i b () -
      learnerValueRef speed t i b| < 10000 * tiny := by
  let E := learnerExperiment speed hspeed G hG
  let F := E.supportHistory ω
  let c : Coord 5 := .inr (.inr (.inl (i, b, ())))
  let v : ℝ → ℝ := fun s ↦ mindValue (F.state s) i b ()
  let R : ℝ → ℝ := fun s ↦ learnerValueRef speed s i b
  let R' : ℝ → ℝ := fun s ↦
    if i = 1 then learnerEta speed b * (learnerKappa b - R s) else 0
  let D : ℝ → ℝ := fun s ↦ assembledDrift F.data (F.input s) (F.pulse s) (F.state s) c
  let e := fun s ↦ v s - R s
  let ξ : ℝ → ℝ := fun s ↦ F.driver s.toNNReal c
  let a : ℝ := if i = 1 then learnerEta speed b else 0
  let f := fun s ↦ D s - R' s + a * e s
  have hsreal : (speed : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by exact_mod_cast hspeed.le, by exact_mod_cast hs1⟩
  have hR : Continuous R := continuous_iff_continuousAt.mpr fun s ↦
    (learner_value_deriv speed s i b).continuousAt
  have hR' : Continuous R' := by
    dsimp only [R']
    split_ifs <;> fun_prop
  have hv : Continuous v := (continuous_apply c).comp F.state.continuous
  have he : Continuous e := hv.sub hR
  have hξ : Continuous ξ := by dsimp only [ξ]; fun_prop
  have hstart : F.state 0 = (E.start.state ω).val := physicalGlobal_state_zero F
  have he0 : e 0 = 0 := by
    change mindValue (F.state 0) i b () - learnerValueRef speed 0 i b = 0
    rw [hstart, learner_value_start]
    change ((learnerValues i b : ℚ) : ℝ) - ((learnerValues i b : ℚ) : ℝ) = 0
    ring
  have hξ0 : ξ 0 = 0 := by simp [ξ, F.driver_zero]
  have hid : (fun s ↦ -a * e s + f s) = fun s ↦ D s - R' s := by
    funext s
    dsimp only [f]
    ring
  have hiD {s u : ℝ} (hs : 0 ≤ s) (hu : s ≤ u) :
      IntervalIntegrable D volume s u := physicalGlobal_drift_coordinate_integrable F c hs hu
  have hi : IntervalIntegrable (fun s ↦ -a * e s + f s) volume 0 t := by
    rw [hid]
    exact (hiD le_rfl ht.1).sub (hR'.intervalIntegrable _ _)
  have ha : a ∈ Icc (0 : ℝ) 8 := by
    have hh := learner_eta_bounds hsreal b
    dsimp only [a]
    split_ifs <;> constructor <;> linarith [hh.1, hh.2]
  have hf : ∀ s ∈ Icc (0 : ℝ) t, |f s| ≤ 1000 * tiny := by
    intro s hs
    have hs2 : s ∈ Icc (0 : ℝ) 2 := ⟨hs.1, hs.2.trans ht.2⟩
    have hc := learner_activity_trace speed hspeed G hG ω hnoise s hs2
    have hu := learner_input speed hspeed G hG ω hω hs.1
    have herr := learner_full_III_error (mindActivity (F.state s))
      (fun j ↦ mindTrace (F.state s) j ()) (fun j ↦ mindValue (F.state s) j b ())
      (F.data.reward (F.input s) b) (learnerKappa b) (learnerEta speed b)
      hc.1 hc.2.1 hc.2.2 (fun j ↦ hcap s hs j b) (hu.2.2 b) (learner_kappa_bound b)
      (by rw [abs_of_nonneg (learner_eta_bounds hsreal b).1];
          exact (learner_eta_bounds hsreal b).2) i
    have hD : D s = mindTrace (F.state s) i () * learnerEta speed b *
        (F.data.reward (F.input s) b + ∑ j,
          (tiny * (mindActivity (F.state s) j - mindTrace (F.state s) j ()) -
            mindTrace (F.state s) j ()) * mindValue (F.state s) j b ()) :=
      learner_native_III speed hspeed G hG ω s i b
    have hfe : f s = D s -
        (if i = 1 then learnerEta speed b * (learnerKappa b - v s) else 0) := by
      dsimp only [f, R', a, e]
      split_ifs <;> ring
    rw [hfe, hD]
    exact herr
  apply learner_damping_error e ξ (fun _ ↦ a) f ht he hξ he0 hξ0 hi
    (fun _ _ ↦ ha) hf (fun s hs ↦ hnoise s ⟨hs.1, hs.2.trans ht.2⟩ c)
  intro s hs
  have hd := physicalGlobal_increment F c rfl hs.1 hs.2
  have hRi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u (_ : u ∈ uIcc s t) ↦ learner_value_deriv (speed : ℝ) u i b)
    (hR'.intervalIntegrable s t)
  rw [hid, intervalIntegral.integral_sub (hiD hs.1 hs.2) (hR'.intervalIntegrable _ _)]
  change (∫ u in s..t, R' u) = R t - R s at hRi
  change v t - v s = (∫ u in s..t, D u) + (ξ t - ξ s) at hd
  dsimp only [e]
  linarith

theorem learner_value_path (speed : ℚ) (hspeed : 0 < speed) (hs1 : speed ≤ 1)
    (G : EquationGround Ω (Coord 5)) (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (learnerExperiment speed hspeed G hG).own.data.toPhysicalNoiseData.Good ω)
    (hnoise : ∀ t ∈ Icc (0 : ℝ) 2, ∀ c,
      |((learnerExperiment speed hspeed G hG).supportHistory ω).driver t.toNNReal c| ≤ tiny) :
    ∀ t ∈ Icc (0 : ℝ) 2, ∀ i b,
      |mindValue (((learnerExperiment speed hspeed G hG).supportHistory ω).state t) i b () -
        learnerValueRef speed t i b| < 10000 * tiny := by
  let E := learnerExperiment speed hspeed G hG
  let F := E.supportHistory ω
  have hstart : F.state 0 = (E.start.state ω).val := physicalGlobal_state_zero F
  have hsreal : (0 : ℝ) ≤ speed := by exact_mod_cast hspeed.le
  have hsmall : 10000 * tiny < 1 := by norm_num [tiny]
  have hc (p : Fin 5 × Fin 2) : Continuous (fun t : ℝ≥0 ↦
      |mindValue (F.state t) p.1 p.2 ()|) := by
    exact (((continuous_apply _).comp F.state.continuous).comp continuous_subtype_val).abs
  have hb := continuous_prefix_barrier (T := 2)
    (fun t (p : Fin 5 × Fin 2) ↦ |mindValue (F.state t) p.1 p.2 ()|) (fun _ ↦ 2) hc
    (fun p ↦ by
      rw [show ((0 : ℝ≥0) : ℝ) = 0 from rfl, hstart]
      change |((learnerValues p.1 p.2 : ℚ) : ℝ)| ≤ 2
      unfold learnerValues
      split_ifs <;> norm_num) ?_
  · intro t ht i b
    apply learner_value_prefix speed hspeed hs1 G hG ω hω hnoise ht
    intro s hs j c
    have hh := (hb s.toNNReal (by
      simpa using Real.toNNReal_le_toNNReal (hs.2.trans ht.2)) (j, c)).le
    simpa only [Real.coe_toNNReal s hs.1] using hh
  intro t ht hclosed s hs p
  have hs2 : (s : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨s.coe_nonneg, by exact_mod_cast hs.trans ht⟩
  have he := learner_value_prefix speed hspeed hs1 G hG ω hω hnoise hs2 (fun u hu j b ↦ by
    have hh := hclosed u.toNNReal (by
      simpa using Real.toNNReal_le_toNNReal (hu.2.trans (show (s : ℝ) ≤ t from hs))) (j, b)
    simpa only [Real.coe_toNNReal u hu.1] using hh) p.1 p.2
  have hR := learner_value_bounds hsreal s.coe_nonneg p.1 p.2
  have hh := abs_add_le (mindValue (F.state s) p.1 p.2 () - learnerValueRef speed s p.1 p.2)
    (learnerValueRef speed s p.1 p.2)
  simp only [sub_add_cancel] at hh
  linarith

end
end MindFormal.TaskPreparations
