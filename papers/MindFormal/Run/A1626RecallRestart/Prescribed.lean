/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A914PrimitiveLaw.PrimitiveLaw
import MindFormal.Run.A784CutWellPosed.Step
set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-! Identify a prescribed stretch of an actual experiment through its closed endpoint.
The comparison uses the native equations, the actual receipts and both entering clocks. -/

namespace MindFormal.A1626RecallRestart
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GroupsWorld.PrimitiveGroup
  A784CutWellPosed A914PrimitiveLaw
open scoped NNReal Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  {v : GroupInput A N} (hv : Admissible (fun a ↦ (E.observed.member a).sensed) (fun _ ↦ v))

/-- An auxiliary world which gives the prescribed value before the end and the actual
progressive receipt thereafter, on the original probability space. -/
private def comparisonWorld (L : ℝ≥0) :
    PrimitiveWorld μ ℱ (fun a ↦ (E.observed.member a).sensed) where
  emit t _ ω := if t < L then v else E.observed.input t ω
  joint := Measurable.ite (measurableSet_lt measurable_fst measurable_const)
    measurable_const ((measurable_progressive_joint E.observed.input_progressive).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  progressive H := by
    have hp := (E.observed.input_progressive H).measurable
    let : MeasurableSpace Ω := ℱ H
    exact Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp measurable_fst)
      measurable_const) measurable_const (hp.comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  common_bound := by
    filter_upwards [E.observed.input_locallyBounded] with ω h _ H
    obtain ⟨U, hU⟩ := h H
    refine ⟨max ‖v‖ U, (norm_nonneg _).trans (le_max_left _ _), fun t ht ↦ ?_⟩
    split_ifs
    · exact le_max_left _ _
    · exact (hU _ ht).trans (le_max_right _ _)
  nonnegative t _ ω := by split_ifs; exacts [hv.nonnegative t, E.observed.input_nonnegative t ω]
  off_sensed t _ ω a i hi := by
    split_ifs
    · exact hv.off_sensed t a i hi
    · exact E.observed.input_sensed t ω a i hi

variable [ℱ.IsRightContinuous] (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

/-- Native pathwise uniqueness identifies a fixed input until the next boundary. The receipt
can change at the boundary itself. Continuity supplies the endpoint before reading its clocks. -/
theorem prescribed_paths (floor : A674GeneralNoise.FloorOnly E) (L : ℝ≥0)
    (hin : ∀ᵐ ω ∂μ, ∀ t < L, E.observed.input t ω = v) :
    ∀ᵐ ω ∂μ, ∀ a t, t ≤ L → E.observed.path a t ω =
      (programRun hnull E hv).observed.path a t ω := by
  let G := startGroup E (comparisonWorld E hv L)
  have hM : Matches G E :=
    { floor := floor, member := fun _ ↦ rfl, release := fun _ ↦ rfl, pulse := fun _ ↦ rfl
      start := .of_forall fun _ _ ↦ rfl
      world := by
        filter_upwards [hin] with ω h H t _
        change E.observed.input t ω = if t < L then v else E.observed.input t ω
        split_ifs with ht
        · exact h t ht
        · rfl }
  have he := A876FoundationsRepair.native_unique (asNative hnull hM)
    (canonicalRun hnull G) hnull
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ L) with hL | hL
  · subst L
    filter_upwards [runOf_initial hnull _ _ (programBound_spec hv)] with ω h a t ht
    rw [nonpos_iff_eq_zero.mp ht]
    exact (h a).symm
  · have hshort (S : ℝ≥0) (hlt : S < L) :
        ∀ᵐ ω ∂μ, ∀ a t, t ≤ S → E.observed.path a t ω =
          (programRun hnull E hv).observed.path a t ω := by
      have hc := canonical_cross (G := G) (W := programWorld hv) hnull (S := S)
        (fun t ht _ _ ↦ ite_eq_left (ht.trans_lt hlt))
        (canonicalRun_identifies (hB := hB) hnull _) (canonicalRun_identifies hnull _)
      filter_upwards [he, hc] with ω h₁ h₂ a t ht using (h₁ a t).trans (h₂ a t ht)
    have hm (m : ℕ) := hshort (L - 1 / ((m : ℝ≥0) + 1))
      (tsub_lt_self hL (by positivity))
    filter_upwards [ae_all_iff.mpr hm] with ω hω a t ht
    have hsub : Iio L ⊆ {u | E.observed.path a u ω =
        (programRun hnull E hv).observed.path a u ω} := by
      intro u hu
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < L - u by
        have : (u : ℝ) < L := hu
        linarith)
      apply hω m a u
      apply le_tsub_of_add_le_right
      have h1 : ((1 / ((m : ℝ≥0) + 1) : ℝ≥0) : ℝ) = 1 / ((m : ℝ) + 1) := by push_cast; ring
      exact_mod_cast (show ((u + 1 / ((m : ℝ≥0) + 1) : ℝ≥0) : ℝ) ≤ L by push_cast; linarith)
    have hcl := isClosed_eq (E.observed.continuous a ω)
      ((programRun hnull E hv).observed.continuous a ω)
    exact hcl.closure_subset_iff.mpr hsub ((closure_Iio' ⟨0, hL⟩ : closure (Iio L) = Iic L) ▸ ht)

end
end MindFormal.A1626RecallRestart
