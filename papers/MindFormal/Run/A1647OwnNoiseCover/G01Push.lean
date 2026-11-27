/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1647OwnNoiseCover.G01Rows
import MindFormal.Tools.GroupsWorld.RowHorizon

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1647OwnNoiseCover.G01

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
  A771GlobalWellPosed
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
  {G : EquationGround Ω J} {I : EquationInstance N n T Λ J}
  (S : EquationStart G N n T Λ) (A : InstanceAdmission I)
  (hG : CompletedEquationGround G) (U : ConstructedWorld I G)

local instance : IsProbabilityMeasure G.μ := G.probability

abbrev initial (ω : Ω) := (S.state ω).val

abbrev free (k : ℕ) :=
  levelFree (M := level S A hG U k)
    (continuousPath S A hG U) (adaptedPath S A hG U) (initial S)

abbrev localPush (k : ℕ) :=
  levelPush (M := level S A hG U k)
    (continuousPath S A hG U) (adaptedPath S A hG U) (initial S)

theorem path_initial : ∀ᵐ ω ∂G.μ, path S A hG U 0 ω = initial S ω :=
  ((globalRun_isOwnRun S A hG U).solves 0 0).1

theorem localPush_adapted (k : ℕ) : StronglyAdapted G.filtration (localPush S A hG U k) := by
  intro t
  have hstart : StronglyMeasurable[G.filtration t] (initial S) :=
    S.measurable.stronglyMeasurable.mono (G.filtration.mono bot_le)
  have hd := stronglyAdapted_driftPath (localDrift_predictable S A hG U k) k
  have hm (c : CoordinateIndex (Fin N) n T Λ) : StronglyMeasurable[G.filtration t]
      (itoVecCont G.brownian k (wholeRow S A hG U k c) t) := by
    exact (itoVecCont_martingale (basis G) k _).stronglyAdapted t
  have hv : Measurable[G.filtration t] (fun ω c ↦
      itoVecCont G.brownian k (wholeRow S A hG U k c) t ω) := by
    let : MeasurableSpace Ω := G.filtration t
    exact Measurable.of_eval fun c ↦ (hm c).measurable
  have hms := hv.stronglyMeasurable
  exact (adaptedPath S A hG U t).sub ((hstart.add (hd t)).add hms)

/-- On an overlap the free paths use the same actual time sections of the
drift and every source loading. Hence their native floor pushes agree. -/
theorem localPush_overlap (k l : ℕ) (hkl : k ≤ l) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ≥0, t ≤ cutoff S A hG U k ω → t ≤ cutoff S A hG U l ω →
      localPush S A hG U k t ω = localPush S A hG U l t ω := by
  have hKL : (k : ℝ≥0) ≤ l := by exact_mod_cast hkl
  let g := fun c ↦ wholeRow S A hG U k c
  let f := fun c ↦ wholeRow S A hG U l c
  let a := fun c j ↦ horizonRestrict hKL (f c j)
  have ha := A699Shared.original_row_sections
    (ae_all_iff.mpr fun c : CoordinateIndex (Fin N) n T Λ ↦
      ae_all_iff.mpr fun j : J ↦ horizonRestrict_ae hKL (f c j))
  have hhor := ae_all_iff.mpr fun c ↦ itoVecCont_horizon (basis G) hKL (f c)
  have hloc := ae_all_iff.mpr fun c ↦ itoVecCont_eq_of_ae_eq (basis G) (a c) (g c)
  filter_upwards [coefficients_native S A hG U k, coefficients_native S A hG U l,
    ha, hhor, hloc] with ω hk hl ha hh hloc t htk htl
  have htK := htk.trans (cutoff_le S A hG U k ω)
  have htL := htl.trans (cutoff_le S A hG U l ω)
  have he : ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 t),
      localDrift S A hG U k (s, ω) = localDrift S A hG U l (s, ω) ∧
        ∀ c j, a c j (s, ω) = g c j (s, ω) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right htK) hk,
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right htL) hl,
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right htK) ha,
      ae_restrict_mem measurableSet_Ioc] with s hk hl ha hs
    obtain ⟨hdk, hrk⟩ := hk (hs.2.trans htk)
    obtain ⟨hdl, hrl⟩ := hl (hs.2.trans htl)
    exact ⟨hdk.trans hdl.symm, fun c j ↦ (ha c j).trans ((hrl c j).trans (hrk c j).symm)⟩
  have hd : driftPath (localDrift S A hG U k) k t ω =
      driftPath (localDrift S A hG U l) l t ω := by
    rw [driftPath, driftPath, min_eq_left htK, min_eq_left htL]
    exact integral_congr_ae (he.mono fun _ h ↦ h.1)
  have hr (c : CoordinateIndex (Fin N) n T Λ) :
      itoVecCont G.brownian k (g c) t ω = itoVecCont G.brownian l (f c) t ω := by
    rw [← hh c t htK]
    exact (hloc c t htK ((ae_restrict_iff' measurableSet_Ioc).mp
      (he.mono fun _ h j ↦ h.2 c j)) t le_rfl).symm
  change path S A hG U t ω - (initial S ω +
    driftPath (localDrift S A hG U k) k t ω + (fun c ↦ itoVecCont G.brownian k (g c) t ω)) =
    path S A hG U t ω - (initial S ω +
    driftPath (localDrift S A hG U l) l t ω + (fun c ↦ itoVecCont G.brownian l (f c) t ω))
  rw [hd, funext hr]

theorem pushes_agree :
    ∀ᵐ ω ∂G.μ, ∀ k l : ℕ, ∀ t : ℝ≥0, t ≤ cutoff S A hG U k ω → t ≤ cutoff S A hG U l ω →
      localPush S A hG U k t ω = localPush S A hG U l t ω := by
  have h (k l : ℕ) : ∀ᵐ ω ∂G.μ, ∀ t : ℝ≥0, t ≤ cutoff S A hG U k ω →
      t ≤ cutoff S A hG U l ω → localPush S A hG U k t ω = localPush S A hG U l t ω := by
    rcases le_total k l with hkl | hlk
    · exact localPush_overlap S A hG U k l hkl
    · filter_upwards [localPush_overlap S A hG U l k hlk] with ω h t hk hl
      exact (h t hl hk).symm
  exact ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (h k)

variable [G.filtration.IsRightContinuous]

private def reached (t : ℝ≥0) (k : ℕ) : Set Ω := {ω | t ≤ cutoff S A hG U k ω}

private def coversOrExceptional (t : ℝ≥0) (ω : Ω) (k : ℕ) : Prop :=
  ω ∈ reached S A hG U t k ∨ ¬ ∃ l, ω ∈ reached S A hG U t l

omit [G.filtration.IsRightContinuous] in
private theorem coversOrExceptional_exists (t : ℝ≥0) (ω : Ω) :
    ∃ k, coversOrExceptional S A hG U t ω k := by
  by_cases h : ∃ k, ω ∈ reached S A hG U t k
  · obtain ⟨k, hk⟩ := h
    exact ⟨k, Or.inl hk⟩
  · exact ⟨0, Or.inr h⟩

private theorem coversOrExceptional_measurable (t : ℝ≥0) (k : ℕ) :
    MeasurableSet[G.filtration t] {ω | coversOrExceptional S A hG U t ω k} := by
  have hm (j : ℕ) : MeasurableSet[G.filtration t] (reached S A hG U t j) := by
    simpa only [reached, WithTop.coe_le_coe] using (cutoff_stopping S A hG U j).measurableSet_ge t
  convert (hm k).union (MeasurableSet.iUnion hm).compl using 1
  ext ω
  simp [coversOrExceptional]

open Classical in
private def rawPush (t : ℝ≥0) (ω : Ω) : MindState (Fin N) n T Λ :=
  localPush S A hG U (Nat.find (coversOrExceptional_exists S A hG U t ω)) t ω

private theorem rawPush_adapted : StronglyAdapted G.filtration (rawPush S A hG U) := by
  classical
  intro t
  have hf (k : ℕ) : Measurable[G.filtration t] (localPush S A hG U k t) :=
    (localPush_adapted S A hG U k t).measurable
  have hp := coversOrExceptional_measurable S A hG U t
  have he := coversOrExceptional_exists S A hG U t
  let : MeasurableSpace Ω := G.filtration t
  exact (Measurable.find hf hp he).stronglyMeasurable

omit [G.filtration.IsRightContinuous] in
private theorem rawPush_local :
    ∀ᵐ ω ∂G.μ, ∀ k : ℕ, ∀ t ≤ cutoff S A hG U k ω,
      rawPush S A hG U t ω = localPush S A hG U k t ω := by
  classical
  filter_upwards [pushes_agree S A hG U] with ω h k t ht
  have hi := (Nat.find_spec (coversOrExceptional_exists S A hG U t ω)).resolve_right
    (fun hn ↦ hn ⟨k, ht⟩)
  exact h _ k t hi ht

omit [G.filtration.IsRightContinuous] in
private theorem rawPush_continuous :
    ∀ᵐ ω ∂G.μ, Continuous fun t ↦ rawPush S A hG U t ω := by
  have hfree (k : ℕ) : ∀ᵐ ω ∂G.μ, Continuous fun t ↦ free S A hG U k t ω :=
    (coeff S A hG U k).continuous_freePath (basis G) (initial S) (stateClass S A hG U k)
  filter_upwards [rawPush_local S A hG U, coverage S A hG U, ae_all_iff.mpr hfree]
    with ω hl hc hf
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨k, hk⟩ := hc (t + 1)
  have h₀ : Continuous (fun u ↦ localPush S A hG U k u ω) :=
    (continuousPath S A hG U ω).sub (hf k)
  refine h₀.continuousAt.congr ?_
  filter_upwards [gt_mem_nhds (show t < cutoff S A hG U k ω from
    (lt_add_of_pos_right t zero_lt_one).trans_le hk)] with u hu
  exact (hl k u hu.le).symm

/-- One continuous adapted push agrees with every G01 level on its own window. -/
def push := contVersion (rawPush S A hG U)

theorem push_adapted : StronglyAdapted G.filtration (push S A hG U) :=
  contVersion_adapted hG (rawPush_adapted S A hG U) (rawPush_continuous S A hG U)

omit [G.filtration.IsRightContinuous] in
theorem push_continuous (ω : Ω) : Continuous fun t ↦ push S A hG U t ω :=
  contVersion_continuous _ ω

omit [G.filtration.IsRightContinuous] in
theorem push_local :
    ∀ᵐ ω ∂G.μ, ∀ k : ℕ, ∀ t ≤ cutoff S A hG U k ω,
      push S A hG U t ω = localPush S A hG U k t ω := by
  filter_upwards [rawPush_continuous S A hG U, rawPush_local S A hG U] with ω hc hl k t ht
  exact (contVersion_eq hc t).trans (hl k t ht)

end
end MindFormal.A1647OwnNoiseCover.G01
