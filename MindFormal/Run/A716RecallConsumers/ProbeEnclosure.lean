/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.ProbeEvent
import MindFormal.Run.A641Awareness.Activity
import MindFormal.Tools.A716RecallConsumers.ProbeDisplacement

/-! Actual I, II and carried D4 imply every complete raw-input row enclosure. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

namespace ProbeData
variable (C : ProbeData E a H)

def δW : ℝ := C.δ₀ + C.KW * H + ‖fun ij ↦ C.varpi (.inl ij)‖
def δx (i : Fin (N a)) : ℝ := C.δ₀ +
  max (C.xstar i + C.δ₀) (1 - (E.observed.member a).activity.g) *
    (1 - Real.exp (-(E.observed.member a).activity.ν * H)) + 2 * C.varpi (.inr i)
def δr (l : Λ a) : ℝ := C.δ₀ + min (C.R l) ((E.observed.member a).rate l * C.R l * H)
def Istar (i : Fin (N a)) : ℝ := C.drive i + C.coefficients.residueConstant +
  (∑ l, C.coefficients.residueWeight l * C.rstar i l) +
  ∑ j, C.Wstar i j * C.xstar j
def δI (i : Fin (N a)) : ℝ :=
  (∑ l, |C.coefficients.residueWeight l| * C.δr l) +
  (∑ j, |C.Wstar i j| * C.δx j) + C.δW * ∑ j, (C.xstar j + C.δx j)
def δT : ℝ := min (1 - (E.observed.member a).activity.g)
  ((1 / (E.observed.member a).activity.σ) * ∑ j, C.δI j)

theorem δW_nonneg : 0 ≤ C.δW := by
  exact add_nonneg (add_nonneg C.δ₀_nonneg (mul_nonneg C.KW_nonneg H.coe_nonneg))
    (norm_nonneg _)

theorem δx_nonneg (i : Fin (N a)) : 0 ≤ C.δx i := by
  have hg := (E.observed.member a).activity.g_lt_one
  have hν := (E.observed.member a).activity.ν_pos
  have he : Real.exp (-(E.observed.member a).activity.ν * H) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [H.coe_nonneg])
  exact add_nonneg (add_nonneg C.δ₀_nonneg
    (mul_nonneg ((sub_nonneg.mpr hg.le).trans (le_max_right _ _)) (sub_nonneg.mpr he)))
      (mul_nonneg (by norm_num) (C.varpi_pos (.inr i)).le)

theorem δr_nonneg (l : Λ a) : 0 ≤ C.δr l := add_nonneg C.δ₀_nonneg
  (le_min (C.R_nonneg l) (mul_nonneg
    (mul_nonneg ((E.admitted a).rate_positive l).le (C.R_nonneg l)) H.coe_nonneg))

theorem δI_nonneg (i : Fin (N a)) : 0 ≤ C.δI i :=
  add_nonneg (add_nonneg
    (Finset.sum_nonneg fun l _ ↦ mul_nonneg (abs_nonneg _) (C.δr_nonneg l))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (C.δx_nonneg j)))
    (mul_nonneg C.δW_nonneg (Finset.sum_nonneg fun j _ ↦
      add_nonneg (C.xstar_nonneg j) (C.δx_nonneg j)))

variable [Countable J]

/-- This is an internally constructed original-noise event, with the full
source errors as conclusions. Correlation between rows is unrestricted. -/
theorem input_event :
    ∃ good : Set Ω, MeasurableSet good ∧ μ.real goodᶜ ≤ C.εenv ∧
      (∀ ω ∈ good, ∀ i, |activity E.observed a 0 ω i - C.xstar i| ≤ C.δ₀) ∧
      ∀ᵐ ω ∂μ, ω ∈ good → ∀ t ≤ H,
        (∀ i j, |mindRelation (E.observed.path a t ω) i j - C.Wstar i j| ≤ C.δW) ∧
        (∀ i, |activity E.observed a t ω i - C.xstar i| ≤ C.δx i) ∧
        (∀ i l, |mindTrace (E.observed.path a t ω) i l - C.rstar i l| ≤ C.δr l) ∧
        ∀ i, |A699Shared.completeRawInput E a t ω i - C.Istar i| ≤ C.δI i := by
  obtain ⟨good, hgm, hgs, hmass, hg⟩ := C.native_event
  have hmass' : μ.real goodᶜ ≤ C.εenv := by
    rw [measureReal_compl hgm, probReal_univ]
    linarith
  refine ⟨good, hgm, hmass', (fun ω hω ↦ C.initial_x ω (hgs hω)), ?_⟩
  have hscalar := ae_all_iff.mpr (fun i : Fin (N a) ↦ A641Awareness.native_activity E a H i
    (by rw [C.lower]; rfl) (C.upper _))
  filter_upwards [hscalar] with ω hscalar hω
  let G := Classical.choice (hg ω hω).1
  have hbox (t : ℝ≥0) (ht : t ≤ H) := ((hg ω hω).2.2 t ht).1
  have hnoise (c) (t : ℝ≥0) (ht : t ≤ H) := ((hg ω hω).2.2 t ht).2 c
  have hW (t : ℝ≥0) (ht : t ≤ H) (i j : Fin (N a)) :
      |mindRelation (E.observed.path a t ω) i j - C.Wstar i j| ≤ C.δW := by
    let tH : HorizonTime (H : ℝ) := ⟨t, t.coe_nonneg, ht⟩
    have hf (s : HorizonTime (H : ℝ)) (_hs : s ≤ tH) :
        |writer E a ω s.val.toNNReal (.inl (i,j))| ≤ C.KW := by
      have hsH : s.val.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr s.property.2
      change |assembledDrift (E.observed.member a).drift (E.observed.input _ ω a)
        (E.observed.rawMode _ ω a) (E.observed.path a _ ω) (.inl (i,j))| ≤ _
      rw [C.input _ hsH ω, C.mode_zero]
      exact C.drift_bound _ (G.physical _) (hbox _ hsH) i j
    have hd := normal_displacement H.coe_nonneg (G.dynamics (.inl (i,j))) C.KW_nonneg
      (C.varpi_pos (.inl (i,j))).le tH hf (by
        intro s _
        rw [G.noise_zero, sub_zero, G.noise_actual]
        exact hnoise (.inl (i,j)) _ (Real.toNNReal_le_iff_le_coe.mpr s.property.2))
    have hlo : (E.normal.range a).lower (.inl (i,j)) = none := by rw [C.lower]; rfl
    rw [hlo, C.upper] at hd
    simp only [reflectionFactor, and_self, ite_true, one_mul, nativeCoordinate,
      tH, ContinuousMap.coe_mk, Real.toNNReal_coe, Real.toNNReal_zero] at hd
    change |mindRelation (E.observed.path a t ω) i j - mindRelation (E.observed.path a 0 ω) i j| ≤
      (t : ℝ) * C.KW + C.varpi (.inl (i,j)) at hd
    have hh := norm_sub_le_norm_sub_add_norm_sub (mindRelation (E.observed.path a t ω) i j)
      (mindRelation (E.observed.path a 0 ω) i j) (C.Wstar i j)
    simp only [Real.norm_eq_abs] at hh
    have hn := norm_le_pi_norm (fun ij ↦ C.varpi (.inl ij)) (i,j)
    change |C.varpi (.inl (i,j))| ≤ _ at hn
    have htime := mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ H from ht) C.KW_nonneg
    unfold δW
    linarith [C.initial_W ω (hgs hω) i j, le_abs_self (C.varpi (.inl (i,j)))]
  have hx (t : ℝ≥0) (ht : t ≤ H) (i : Fin (N a)) :
      |activity E.observed a t ω i - C.xstar i| ≤ C.δx i := by
    obtain ⟨x,w,f,hx,hw,hf,hd,hw0⟩ := hscalar i
    let T : ℝ → ℝ := fun s ↦ target E.observed a s.toNNReal ω i
    have he := activity_displacement (ε := C.δ₀) (xstar := C.xstar i)
      (b := C.varpi (.inr i)) H.coe_nonneg (E.observed.member a).activity.ν_pos
      (sub_nonneg.mpr (E.observed.member a).activity.g_lt_one.le) (C.varpi_pos (.inr i)).le
      x w f T hd (by
        intro s
        have hs : (s : ℝ).toNNReal = (⟨s, s.property.1⟩ : ℝ≥0) := by
          apply NNReal.eq
          exact Real.coe_toNNReal _ s.property.1
        simpa only [T, hs] using hf s)
      (by rw [hx]; exact C.initial_x ω (hgs hω) i)
      (by intro s; exact ⟨(assembledTarget_bounds (E.observed.member a).drift _ _ _ i).1,
        (assembledTarget_bounds (E.observed.member a).drift _ _ _ i).2.le⟩)
      ⟨t, t.coe_nonneg, ht⟩ (by
        intro s _
        rw [hw0, sub_zero, hw]
        exact hnoise (.inr i) _ (show (⟨s, s.property.1⟩ : ℝ≥0) ≤ H from s.property.2))
    rw [hx] at he
    exact he
  have hr (t : ℝ≥0) (ht : t ≤ H) (i : Fin (N a)) (l : Λ a) :
      |mindTrace (E.observed.path a t ω) i l - C.rstar i l| ≤ C.δr l := by
    let x : ℝ → ℝ := fun s ↦ activity E.observed a s.toNNReal ω i
    have hc : Continuous x := (activity_continuous E.observed a ω i).comp continuous_real_toNNReal
    have he := trace_displacement ((E.admitted a).rate_positive l) t.coe_nonneg
      (show (t : ℝ) ≤ H from ht) (C.R_nonneg l) ((G.physical 0).2 i l)
      ((hbox 0 bot_le).2.2 i l) (C.initial_r ω (hgs hω) i l) x (hc.intervalIntegrable _ _)
      (by intro s hs; exact ⟨(G.physical s.toNNReal).1 i,
        ((hbox s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans ht))).1 i).trans
          (le_max_left _ _)⟩)
    have hconv : mindTrace (E.observed.path a t ω) i l =
        expConv ((E.observed.member a).rate l) (mindTrace (E.observed.path a 0 ω) i l) x t := by
      rw [G.traces, expConv_eq]
      rfl
    rwa [← hconv] at he
  intro t ht
  refine ⟨hW t ht, hx t ht, hr t ht, ?_⟩
  intro i
  rw [native_raw_input E a C.coefficients t ω (C.mode_zero t ω) i, C.input t ht ω]
  exact affine_raw_input_error (C.drive i) C.coefficients.residueConstant
    C.coefficients.residueWeight (mindTrace (E.observed.path a t ω) i) (C.rstar i) C.δr
    (mindRelation (E.observed.path a t ω) i) (C.Wstar i)
    (mindActivity (E.observed.path a t ω)) C.xstar C.δx C.δW_nonneg C.xstar_nonneg
    (hr t ht i) (hW t ht i) (hx t ht)

end ProbeData
end
end MindFormal.A716RecallConsumers
