import MindFormal.Run.A699Shared.NativeQuadrature
import MindFormal.Run.ReceiptTiming.ActualTransport
import MindFormal.Tools.A699Shared.ChronologicalTransport
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ReceiptTiming
open scoped NNReal Topology

variable {N n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ] {H : ℝ≥0}
  {d : MindDriftData (Fin N) n V Λ}

omit [Fintype V] in
theorem axis_content_drift (kind : Fin n) (haxis : ∀ r, d.response r kind = r kind)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n V Λ) (horizon : V) (i : Fin N) :
    assembledDrift d u q s (.inr (.inr (.inl (i, kind, horizon)))) =
      matrixApply (actualContentMatrix d (fun _ ↦ s) kind horizon 0)
        (contentValues (fun _ ↦ s) kind horizon 0) i +
      actualContentForcing d (fun _ ↦ u) (fun _ ↦ s) kind 0 i := by
  change d.presence (mindTrace s i) * d.η kind *
    d.response (assembledResidual d u s horizon) kind = _
  rw [haxis]
  exact (full_content_drift (d.η kind) (d.τ horizon) (d.reward u kind)
    (fun i ↦ d.presence (mindTrace s i)) (assembledPresenceRate d s)
    (fun i ↦ mindValue s i kind horizon) i).trans (add_comm _ _)

theorem reference_value_equation (R : LearningReference d H) (kind : Fin n)
    (horizon : V) (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) (i : Fin N) :
    contentValues (R.path.IccExtend H.coe_nonneg) kind horizon t i -
      contentValues (R.path.IccExtend H.coe_nonneg) kind horizon 0 i =
      ∫ s in (0 : ℝ)..t, learningForcing d H.coe_nonneg R.input R.mode R.path s
        (.inr (.inr (.inl (i, kind, horizon)))) := by
  let c : CoordinateIndex (Fin N) n V Λ := .inr (.inr (.inl (i, kind, horizon)))
  have he := learningReference_coordinate R ⟨t, ht⟩ c
  have ht' : R.path.IccExtend H.coe_nonneg t = R.path ⟨t, ht⟩ :=
    Set.IccExtend_val H.coe_nonneg R.path ⟨t, ht⟩
  have h0 : R.path.IccExtend H.coe_nonneg 0 = R.start.val :=
    (Set.IccExtend_val H.coe_nonneg R.path ⟨0, le_rfl, H.coe_nonneg⟩).trans
      (learningReference_initial R)
  simp only [c, mindFloor, Sum.elim_inr, Sum.elim_inl, Bool.false_eq_true, ite_false,
    add_zero] at he
  unfold contentValues mindValue
  rw [ht', h0, he]
  ring

theorem reference_bank_forcing_integrable (R : LearningReference d H)
    (hd : PhysicalCoefficientRegularity d) (kind : Fin n)
    (haxis : ∀ r, d.response r kind = r kind) (horizon : V) (i : Fin N) :
    IntervalIntegrable (fun t ↦ actualContentForcing d R.input
      (R.path.IccExtend H.coe_nonneg) kind t i) volume 0 H := by
  let s := R.path.IccExtend H.coe_nonneg
  have hL := actualContentMatrix_continuous d hd s s.continuous
    (fun _ ↦ R.physical _) kind horizon
  have hv : Continuous (contentValues s kind horizon) := by
    unfold contentValues mindValue
    fun_prop
  have hlv : Continuous (fun t ↦ matrixApply (actualContentMatrix d s kind horizon t)
      (contentValues s kind horizon t) i) := by
    unfold matrixApply
    fun_prop
  let proj : MindState (Fin N) n V Λ →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (.inr (.inr (.inl (i, kind, horizon))))
  have hb : IntervalIntegrable (fun t ↦ learningForcing d H.coe_nonneg
      R.input R.mode R.path t (.inr (.inr (.inl (i, kind, horizon))))) volume 0 H :=
    ⟨proj.integrable_comp R.integrable.1, proj.integrable_comp R.integrable.2⟩
  have he (t : ℝ) : learningForcing d H.coe_nonneg R.input R.mode R.path t
      (.inr (.inr (.inl (i, kind, horizon)))) =
      matrixApply (actualContentMatrix d s kind horizon t) (contentValues s kind horizon t) i +
        actualContentForcing d R.input s kind t i :=
    axis_content_drift kind haxis _ _ _ _ i
  have hh := hb.sub (hlv.intervalIntegrable 0 H)
  simpa only [he, add_sub_cancel_left] using hh

/-- H4 on a full reference path, using its own D4 presence and presence
derivative. Only the chosen scalar response axis is assumed to be the
identity. The full off-diagonal content coupling is retained. -/
theorem reference_bank_transport (R : LearningReference d H)
    (hd : PhysicalCoefficientRegularity d) (kind : Fin n)
    (haxis : ∀ r, d.response r kind = r kind) (horizon : V) :
    ∃ F : FundamentalPair H
        (actualContentMatrix d (R.path.IccExtend H.coe_nonneg) kind horizon),
      contentValues (R.path.IccExtend H.coe_nonneg) kind horizon H =
        chronologicalPropagator F H 0
          (contentValues (R.path.IccExtend H.coe_nonneg) kind horizon 0) +
        fun i ↦ ∫ t in (0 : ℝ)..(H : ℝ), chronologicalPropagator F H t
          (actualContentForcing d R.input (R.path.IccExtend H.coe_nonneg) kind t) i := by
  let s := R.path.IccExtend H.coe_nonneg
  have hL := actualContentMatrix_continuous d hd s s.continuous
    (fun _ ↦ R.physical _) kind horizon
  let F := Classical.choice (fundamental_pair_exists H.coe_nonneg _ hL)
  refine ⟨F, chronological_transport H.coe_nonneg F hL _ _ ?_
    (reference_bank_forcing_integrable R hd kind haxis horizon) ?_⟩
  · unfold contentValues mindValue
    fun_prop
  · intro t ht i
    rw [reference_value_equation R kind horizon t ht i]
    apply intervalIntegral.integral_congr
    intro r _
    exact axis_content_drift kind haxis _ _ _ _ i

end
end MindFormal.A699Shared
