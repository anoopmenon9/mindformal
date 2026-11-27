/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.SupportHistory
import MindFormal.Equations.A946ReadAlgebra.Accounts
set_option linter.style.header false

namespace MindFormal.A946ReadAlgebra
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Five actual support increments, evaluated on the full native state,
world input, focus and value banks. No learning term is held fixed. -/
def nativeAccount (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N)
    (k : Fin 5) (t : ℝ) : ℝ :=
  let G := E.supportHistory ω
  account G.data (G.input t) (G.pulse t) (G.state t) i k

def nativeCharge (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (t : ℝ) : ℝ :=
  let G := E.supportHistory ω
  competitorCharge G.data (G.input t) (G.pulse t) (G.state t) i

/-- Complete balance in ordinary time-convolution form. Both the original
cumulative innovation and the minimal zero-floor correction occur inside
and outside the convolution, giving their exact damped by-parts effects.
All five increments are included before convolution, with no integrability
assumption on separate bookkeeping terms. -/
def balance (E : StateExperiment Ω N n T Λ J) (ω : Ω) (bar t : ℝ) (i : Fin N) : ℝ :=
  let G := E.supportHistory ω
  expConv G.data.activity.ν (G.x 0 i)
    (fun s ↦ (∑ k : Fin 5, nativeAccount E ω i k s) - nativeCharge E ω i s -
      (G.driver s.toNNReal (.inr (.inl i)) + G.realPush s i)) t +
    G.driver t.toNNReal (.inr (.inl i)) + G.realPush t i - bar

theorem native_accounts (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i : Fin N) (t : ℝ) :
    (∑ k : Fin 5, nativeAccount E ω i k t) - nativeCharge E ω i t =
      (E.supportHistory ω).target i t :=
  accounts_telescope _ _ _ _ _

theorem native_charge_nonneg (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i : Fin N) (t : ℝ) : 0 ≤ nativeCharge E ω i t :=
  competitorCharge_nonneg _ _ _ _ _

theorem balance_eq (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (bar t : ℝ) (ht : 0 ≤ t) (i : Fin N) :
    balance E ω bar t i = (E.supportHistory ω).x t i - bar := by
  unfold balance
  simp_rw [native_accounts]
  have h := E.support_integrating_factor ω i t ht
  dsimp only at h
  rw [h]
  simp only [StateExperiment.supportInnovation, add_assoc]

theorem absent_iff (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (bar t : ℝ) (ht : 0 ≤ t) (i : Fin N) :
    i ∉ E.aware ω t bar ↔ balance E ω bar t i < 0 := by
  rw [balance_eq E ω bar t ht i]
  change ¬ bar ≤ (E.supportHistory ω).x t i ↔ _
  exact not_le.trans sub_neg.symm

theorem aware_iff (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (bar t : ℝ) (ht : 0 ≤ t) (i : Fin N) :
    i ∈ E.aware ω t bar ↔ 0 ≤ balance E ω bar t i := by
  rw [balance_eq E ω bar t ht i]
  change bar ≤ (E.supportHistory ω).x t i ↔ 0 ≤ (E.supportHistory ω).x t i - bar
  exact sub_nonneg.symm

theorem balance_continuousOn (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (bar : ℝ) (i : Fin N) {a b : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (fun t ↦ balance E ω bar t i) (Icc a b) := by
  have hx : Continuous (fun t ↦ (E.supportHistory ω).x t i - bar) := by
    change Continuous (fun t ↦ (E.supportHistory ω).state t (.inr (.inl i)) - bar)
    exact ((continuous_apply _).comp (E.supportHistory ω).state.continuous).sub continuous_const
  exact hx.continuousOn.congr (fun t ht ↦ balance_eq E ω bar t (ha.trans ht.1) i)

theorem absent_interval_iff_max (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (bar : ℝ) (i : Fin N) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∃ u ∈ Icc a b, (∀ t ∈ Icc a b, balance E ω bar t i ≤ balance E ω bar u i) ∧
      ((∀ t ∈ Icc a b, i ∉ E.aware ω t bar) ↔ balance E ω bar u i < 0) := by
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    (balance_continuousOn E ω bar i ha)
  refine ⟨u, hu, hmax, ?_⟩
  constructor
  · intro h
    exact (absent_iff E ω bar u (ha.trans hu.1) i).mp (h u hu)
  · intro h t ht
    exact (absent_iff E ω bar t (ha.trans ht.1) i).mpr ((hmax ht).trans_lt h)

theorem zero_bar_aware (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) :
    E.aware ω t 0 = univ := by
  ext i
  simp only [StateExperiment.aware, mem_ofPred_eq, mem_univ, iff_true]
  exact ((E.supportHistory ω).realPath t).property.1 i

theorem upper_bar_no_target (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t bar : ℝ) (hbar : 1 - (E.supportHistory ω).data.activity.g ≤ bar) :
    ∀ i, (E.supportHistory ω).target i t < bar := by
  intro i
  exact (normalizedTarget_bounds _ _ _ i (E.supportHistory ω).data.activity.σ_pos
    (E.supportHistory ω).data.activity.g_pos (E.supportHistory ω).data.activity.g_lt_one
    (fun _ ↦ (E.supportHistory ω).data.transform.nonneg _)).2.trans_le hbar

end
end MindFormal.A946ReadAlgebra
