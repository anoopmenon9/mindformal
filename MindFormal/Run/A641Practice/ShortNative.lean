import MindFormal.Run.OwnLoading
import MindFormal.Run.SupportHistory
import MindFormal.Run.A640Settings.ShortCorridor

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- A full original-noise bill from global primitive loading bounds. The
support history is the constructed mind's own history, including its actual
input, pulse, reflected activities, signed writers and deterministic traces. -/
theorem global_driver_event (E : StateExperiment Ω N n T Λ J) {H : ℝ≥0}
    (hH : H≤E.horizon) (b L : CoordinateIndex (Fin N) n T Λ → ℝ)
    (hb : ∀ c,0<b c)
    (hL : ∀ z : InstanceArguments N n T Λ,∀ c,∑ j,(E.mind.amplitude z c j)^2≤(L c)^2) :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-min 1 (∑ c∈Finset.univ.filter (fun c ↦ L c≠0),
        2*Real.exp (-((b c)^2/(2*(L c)^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ z∈good,E.own.data.toPhysicalNoiseData.Good z ∧
        ∀ t∈Icc (0:ℝ) H,∀ c,|(E.supportHistory z).driver t.toNNReal c|<b c := by
  let := E.ground.probability
  obtain ⟨good,hgm,_,hgg,hgp,hnoise⟩ := E.own_allowance_event hH b L hb univ
    MeasurableSet.univ (εu:=0) (by simp)
  refine ⟨good,hgm,by simpa only [zero_add] using hgp,?_⟩
  intro z hz
  refine ⟨hgg z hz,?_⟩
  have hn := hnoise z hz H le_rfl (Eventually.of_forall (fun _ _ c ↦ hL _ c))
  intro t ht c
  exact hn t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2) c

/-- The full reference provides a positive original-driver allowance for
any requested state tolerance. It is independent of the noise amplitude.
Only mode agreement is a consumer proof: no actual-state corridor is input. -/
theorem reference_driver_tolerance {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (hd : PhysicalCoefficientRegularity d) (U δ : ℝ)
    (hδ : 0<δ) :
    ∃ b,0<b ∧ A640Settings.referencePrice R hd U b<1 ∧
      A640Settings.referencePrice R hd U b<δ := by
  let E := Real.exp (2*A640Settings.referenceConstant R hd U*(H:ℝ))
  let b := min 1 δ/(4*E)
  have hE : 0<E := Real.exp_pos _
  have hb : 0<b := div_pos (lt_min (by norm_num) hδ) (mul_pos (by norm_num) hE)
  have he : A640Settings.referencePrice R hd U b=min 1 δ/2 := by
    unfold A640Settings.referencePrice
    change 2*(min 1 δ/(4*E))*E=min 1 δ/2
    field_simp
    ring
  refine ⟨b,hb,?_,?_⟩
  · rw [he];linarith [min_le_left (1:ℝ) δ]
  · rw [he];linarith [min_le_right (1:ℝ) δ]

end
end MindFormal.A641Practice
