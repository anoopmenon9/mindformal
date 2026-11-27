/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.ScoreCorridor
import MindFormal.Run.A630NativeMargins.Selections
import MindFormal.Tools.A881NativeBudgets.Convolution
import MindFormal.Tools.A946ScalarBridge.EventDiscrepancy

set_option linter.style.header false

namespace MindFormal.A946ScalarBridge
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal

/-- (10) uses only the universal target range, the identical entering
activity, and the actual innovation. Its reference may keep changing
inputs and all deterministic writers. -/
theorem native_coarse_corridor {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (i : Fin N) {t b : ℝ} (ht : 0 ≤ t)
    (R : ℝ → ℝ) (hi : IntervalIntegrable R volume 0 t)
    (range : ∀ s ∈ Icc 0 t, 0 ≤ R s ∧ R s ≤ 1 - G.data.activity.g)
    (noise : ∀ s ∈ Icc 0 t, |G.driver s.toNNReal (.inr (.inl i))| ≤ b) :
    |mindActivity (G.state t) i -
      expConv G.data.activity.ν (mindActivity (G.state 0) i) R t| ≤
      2 * b + (1 - G.data.activity.g) * (1 - Real.exp (-G.data.activity.ν * t)) := by
  have hm := G.activity_near_targetConv i noise t ⟨ht, le_rfl⟩
  have hc := A881NativeBudgets.expConv_sharp_error G.data.activity.ν_pos ht
    (G.target_integrable i ht) hi
    (show |mindActivity (G.state 0) i - mindActivity (G.state 0) i| ≤ 0 by simp)
    (fun s hs ↦ show |G.target i s - R s| ≤ 1 - G.data.activity.g from by
      rw [abs_le]
      have ha := G.target_bounds i s
      have hb := range s hs
      constructor <;> linarith)
  simp only [zero_mul, zero_add] at hc
  exact (abs_sub_le _ (G.targetConv i t) _).trans (add_le_add hm hc)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- Current qualifications and the current strict score leader imply the
actual native mark at a certified release. An earlier threshold crossing
is never used as a locked-in label. Earlier searches must establish the
release equality supplied here. -/
theorem native_release_margin
    (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool) (k : ℕ) (w : Fin (N a))
    {t Eg Es : ℝ} (ht : t ≤ H) (release : r.nativeRelease H ω a c k = t)
    (guard score : Fin (N a) → ℝ)
    (guard_error : |r.nativeGuard H ω a c t w - guard w| ≤ Eg)
    (score_error : ∀ i, |r.nativeScore H ω a c t i - score i| ≤ Es)
    (qualification : Eg < guard w)
    (lead : ∀ j, j ≠ w → 2 * Es < score w - score j) :
    (r.records H ω a c).val.val k = (t, Sum.inl w) := by
  have hqual : 0 ≤ r.nativeGuard H ω a c t w := by
    have he := (abs_le.mp guard_error).1
    linarith
  have margin : r.RaceMargin H ω a c k w t t := by
    refine ⟨release.le, ht, ?_, hqual, ?_⟩
    · intro s hs hst
      rw [release] at hs
      exact (not_lt_of_ge hs hst).elim
    · intro s hs j hj _
      have he : s = t := le_antisymm hs.2 hs.1
      subst s
      refine ⟨hqual, ?_⟩
      have hw := (abs_le.mp (score_error w)).1
      have hje := (abs_le.mp (score_error j)).2
      have hl := lead j hj
      linarith
  obtain ⟨s, hs, mark⟩ := margin.native_mark
  have he : s = t := le_antisymm hs.2 hs.1
  simpa only [he] using mark

omit [Fintype A] [∀ a, Fintype (V a)] in
/-- The common-event signed-margin transfer (11), including all four
path sensitivities. The event mass is unconditional; no independence
or future event agreement enters this step. -/
theorem bridge_margin_transfer [IsProbabilityMeasure μ] {H : ℝ≥0} {K : Type*}
    (actual reference : Ω → A630NativeMargins.MarginView (N := N) (n := n) (V := V) H)
    (good : Set Ω) {failure ex ev eo ey : ℝ}
    (mass : 1 - failure ≤ μ.real good)
    (hx : 0 ≤ ex) (hv : 0 ≤ ev) (ho : 0 ≤ eo) (hy : 0 ≤ ey)
    (corridor : ∀ ω ∈ good,
      A630NativeMargins.ViewClose (actual ω) (reference ω) ex ev eo ey)
    (F : K → A630NativeMargins.MarginView (N := N) (n := n) (V := V) H → ℝ)
    (Lx Lv Lo Ly : K → ℝ)
    (sensitivity : ∀ k, A630NativeMargins.MarginSensitivity
      (F k) (Lx k) (Lv k) (Lo k) (Ly k))
    (margins : ∀ ω ∈ good, ∀ k,
      Lx k * ex + Lv k * ev + Lo k * eo + Ly k * ey < F k (reference ω)) :
    1 - failure ≤ μ.real {ω | ∀ k, 0 < F k (actual ω)} :=
  A630NativeMargins.margin_on_common_corridor actual reference good mass hx hv ho hy
    corridor F Lx Lv Lo Ly sensitivity margins

end
end MindFormal.A946ScalarBridge
