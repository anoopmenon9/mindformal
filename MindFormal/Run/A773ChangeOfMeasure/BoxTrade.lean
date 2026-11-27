import MindFormal.Run.A773ChangeOfMeasure.AddTrade
import MindFormal.Run.A695LearningValue.PrimitiveCongruence

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The box events of CC1.5, pathwise.

On one realization: the auxiliary run `G` and its first exit `t_R` from the
open box of radius `R` (`exit`, the first time its full state has norm at
least `R`), and the original mind `F` driven by sources corrected by the
integral of the control stopped at `t_R`. Then the corrected original run
stays in the box through `H` exactly when the auxiliary run does, and then
the two paths agree on `[0,H]` (`box_event_trade`). Before the exit the
substitution is `global_add_trade`; at the exit both have norm `R`. -/

namespace MindFormal.A773ChangeOfMeasure
noncomputable section
open Set MeasureTheory AccessibleOutcome A695LearningValue
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal BigOperators

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- A point of the compact horizon `[0,H]`. -/
def hpt (H t : ℝ≥0) (ht : t ≤ H) : HorizonTime (H : ℝ) :=
  ⟨t, Set.mem_Icc.mpr ⟨t.coe_nonneg, by exact_mod_cast ht⟩⟩

theorem nativeCompactPath_hpt (G : PhysicalGlobalData N n T Λ) (H t : ℝ≥0) (ht : t ≤ H) :
    nativeCompactPath G H (hpt H t ht) = (G.path t).val :=
  nativeCompactPath_eval G H _

/-- The original mind's run on a shorter horizon is the restriction of its
run on the longer horizon. -/
theorem finitePath_prefix (F : FinitePathSystem N n T Λ (Noisy N n T)) {a H : ℝ≥0}
    (haH : a ≤ H) (w : CompactSources H (Noisy N n T)) :
    F.path a (fun j ↦ (w j).comp ⟨Set.inclusion (Icc_subset_Icc_right haH),
      continuous_inclusion _⟩) (hpt a a le_rfl) =
      F.path H w (hpt H a haH) := by
  set a' : HorizonTime (H : ℝ) := hpt H a haH
  have hpre := (physical_coupled_horizon (F.finite H w) a').1
  have he : (F.finite H w).prefix a' = F.finite a (fun j ↦ (w j).comp
      ⟨Set.inclusion (Icc_subset_Icc_right haH), continuous_inclusion _⟩) := by
    apply physical_coupling_ext
    · rfl
    · rfl
    · ext t c
      rfl
    · rfl
    · rfl
    · rfl
    · rfl
  have h := congrArg (fun x : C(HorizonTime (a : ℝ), PhysicalState N n T Λ) ↦
    x (hpt a a le_rfl)) hpre
  rw [he] at h
  exact h.symm

/-- The box events of CC1.5 on one realization. -/
theorem box_event_trade (G : PhysicalGlobalData N n T Λ)
    (F : FinitePathSystem N n T Λ (Noisy N n T)) (H : ℝ≥0)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (U R : ℝ≥0)
    (u : ℝ≥0 → Fin N → ℝ)
    (hd : G.data = auxData F.data) (hs : G.start = F.start)
    (hp : G.pause = F.pause) (hr : G.reads = F.reads)
    (hu : ∀ t : ℝ≥0, t ≤ H → ∀ h, F.program.read ((t : ℝ≥0), h) = u t)
    (hv : ∀ t : ℝ≥0, t ≤ H → ∀ h, G.read (t : ℝ≥0) h = u t)
    (hU : ∀ t : ℝ≥0, t ≤ H → ‖u t‖ ≤ U)
    (hload : ∀ z : Noisy N n T → ℝ, ∀ c,
      (∑ j, F.matrix c j * z j) = fullLoading (Λ := Λ) L z c)
    (b : Noisy N n T → ℝ≥0 → ℝ) (hb : ∀ j, b j 0 = 0)
    (hdriver : ∀ t ≤ H, G.driver t = fullLoading L (fun j ↦ b j t))
    (exit : WithTop ℝ≥0)
    (hexit : ∀ S : ℝ≥0, exit ≤ S ↔ ∃ t ≤ S, (R : ℝ) ≤ ‖(G.path t).val‖)
    (w : CompactSources H (Noisy N n T))
    (hw : ∀ j t, w j t = b j t - ∫ s in Ioc 0 (t : ℝ≥0),
      (if (s : WithTop ℝ≥0) ≤ exit then globalAddControl G F.data L U R u s j else 0)
        ∂timeMeasure)
    (hi : IntervalIntegrable
      (fun s : ℝ ↦ globalAddControl G F.data L U R u s.toNNReal) volume 0 (H : ℝ))
    (D : Set C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ)) :
    (physicalPathValue (F.path H w) ∈ D ∧ ‖physicalPathValue (F.path H w)‖ < R) ↔
      (nativeCompactPath G H ∈ D ∧ ‖nativeCompactPath G H‖ < R) := by
  have h0 : (0 : ℝ) ≤ H := H.coe_nonneg
  -- both paths start at the common start
  have hF0 : physicalPathValue (F.path H w) (hpt H 0 bot_le) = F.start.val :=
    (physical_coupled_solution (F.finite H w)).1.1
  have hG0 : nativeCompactPath G H (hpt H 0 bot_le) = F.start.val := by
    rw [← hs]
    exact (physical_coupled_solution (G.toFinite H)).1.1
  -- case: the start is outside the open box
  by_cases hstart : (R : ℝ) ≤ ‖F.start.val‖
  · have h1 : ¬ ‖physicalPathValue (F.path H w)‖ < R := by
      intro h
      have := (physicalPathValue (F.path H w)).norm_coe_le_norm (hpt H 0 bot_le)
      rw [hF0] at this
      linarith
    have h2 : ¬ ‖nativeCompactPath G H‖ < R := by
      intro h
      have := (nativeCompactPath G H).norm_coe_le_norm (hpt H 0 bot_le)
      rw [hG0] at this
      linarith
    exact ⟨fun h ↦ absurd h.2 h1, fun h ↦ absurd h.2 h2⟩
  push Not at hstart
  -- the substitution on a horizon before the exit
  have htrade : ∀ a : ℝ≥0, ∀ haH : a ≤ H, (∀ s : ℝ≥0, s ≤ a → (s : WithTop ℝ≥0) ≤ exit) →
      ‖nativeCompactPath G a‖ ≤ R →
      nativeCompactPath G a = physicalPathValue (F.path a (fun j ↦ (w j).comp
        ⟨Set.inclusion (Icc_subset_Icc_right haH), continuous_inclusion _⟩)) := by
    intro a haH hcut hR
    refine (global_add_trade G F a L U R u hd hs hp hr
      (fun t ht h ↦ hu t (ht.trans haH) h) (fun t ht h ↦ hv t (ht.trans haH) h)
      (fun t ht ↦ hU t (ht.trans haH)) hload b hb
      (fun t ht ↦ hdriver t (ht.trans haH)) _ ?_ ?_ hR).2
    · intro j t
      change w j _ = _
      rw [hw j]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs' ↦ ?_
      have hst : s ≤ a := hs'.2.trans t.property.2
      simp only [hcut s hst, ite_true]
    · exact hi.mono_set (by
        rw [uIcc_of_le a.coe_nonneg, uIcc_of_le h0]
        exact Icc_subset_Icc le_rfl (by exact_mod_cast haH))
  by_cases hin : ‖nativeCompactPath G H‖ < R
  · -- the auxiliary run stays in the box through H
    have hcut : ∀ s : ℝ≥0, s ≤ H → (s : WithTop ℝ≥0) ≤ exit := by
      intro s hsH
      by_contra hc
      push Not at hc
      obtain ⟨t, hts, ht⟩ := (hexit s).mp hc.le
      have hle := (nativeCompactPath G H).norm_coe_le_norm (hpt H t (hts.trans hsH))
      rw [nativeCompactPath_hpt] at hle
      linarith
    have he := htrade H le_rfl hcut hin.le
    have hw' : (fun j ↦ (w j).comp ⟨Set.inclusion (Icc_subset_Icc_right (le_refl H)),
        continuous_inclusion _⟩) = w := by
      funext j
      ext t
      rfl
    rw [hw'] at he
    rw [← he]
  · -- the auxiliary run leaves the box by H; both runs reach norm R there
    push Not at hin
    have hRpos : (0 : ℝ) < R := lt_of_le_of_lt (norm_nonneg _) hstart
    obtain ⟨t₀, ht₀⟩ : ∃ t₀ : HorizonTime (H : ℝ), (R : ℝ) ≤ ‖nativeCompactPath G H t₀‖ := by
      by_contra hc
      push Not at hc
      have := (ContinuousMap.norm_lt_iff _ hRpos).mpr hc
      linarith
    have hexH : exit ≤ H := (hexit H).mpr ⟨⟨t₀, t₀.property.1⟩, by exact_mod_cast t₀.property.2,
      by rw [← nativeCompactPath_eval]; exact ht₀⟩
    obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, exit = a := ⟨exit.untop (ne_top_of_le_ne_top
      WithTop.coe_ne_top hexH), (WithTop.coe_untop _ _).symm⟩
    have haH : a ≤ H := by rw [ha] at hexH; exact_mod_cast hexH
    have hbefore : ∀ s : ℝ≥0, s < a → ‖(G.path s).val‖ < R := by
      intro s hs
      by_contra hc
      push Not at hc
      have := (hexit s).mpr ⟨s, le_rfl, hc⟩
      rw [ha] at this
      exact absurd (WithTop.coe_le_coe.mp this) (not_le.mpr hs)
    have hat : (R : ℝ) ≤ ‖(G.path a).val‖ := by
      obtain ⟨t, hta, ht⟩ := (hexit a).mp (by rw [ha])
      rcases lt_or_eq_of_le hta with hlt | heq
      · exact absurd ht (not_le.mpr (hbefore t hlt))
      · rwa [heq] at ht
    have hapos : 0 < a := by
      by_contra hc
      push Not at hc
      have ha0 : a = 0 := le_antisymm hc bot_le
      rw [ha0] at hat
      have hG0' : (G.path 0).val = F.start.val := by
        have := hG0
        rw [nativeCompactPath_eval] at this
        exact this
      rw [hG0'] at hat
      linarith
    have hcont : Continuous (fun s : ℝ≥0 ↦ ‖(G.path s).val‖) :=
      continuous_norm.comp (continuous_subtype_val.comp G.path.continuous)
    have hatle : ‖(G.path a).val‖ ≤ R := by
      have hlim : Filter.Tendsto (fun s : ℝ≥0 ↦ ‖(G.path s).val‖) (nhdsWithin a (Iio a))
          (nhds ‖(G.path a).val‖) := hcont.continuousAt.continuousWithinAt.tendsto
      have : (nhdsWithin a (Iio a)).NeBot := by
        apply mem_closure_iff_nhdsWithin_neBot.mp
        rw [closure_Iio' (show (Iio a).Nonempty from ⟨0, hapos⟩)]
        exact Set.self_mem_Iic
      exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs ↦
        (hbefore s hs).le)
    have hRa : ‖nativeCompactPath G a‖ ≤ R := by
      refine (ContinuousMap.norm_le _ (NNReal.coe_nonneg R)).mpr fun t ↦ ?_
      rw [nativeCompactPath_eval]
      rcases lt_or_eq_of_le (show (⟨t, t.property.1⟩ : ℝ≥0) ≤ a from t.property.2) with hlt | heq
      · exact (hbefore _ hlt).le
      · rw [heq]; exact hatle
    have hcut : ∀ s : ℝ≥0, s ≤ a → (s : WithTop ℝ≥0) ≤ exit := fun s hs ↦ by
      rw [ha]; exact_mod_cast hs
    have he := htrade a haH hcut hRa
    have hval : ‖physicalPathValue (F.path H w) (hpt H a haH)‖ =
        ‖(G.path a).val‖ := by
      have h1 := congrArg (fun x : C(HorizonTime (a : ℝ), MindState (Fin N) n T Λ) ↦
        x (hpt a a le_rfl)) he
      rw [nativeCompactPath_hpt] at h1
      have h2 := finitePath_prefix F haH w
      change ‖(F.path H w (hpt H a haH)).val‖ = _
      rw [← h2]
      change ‖(physicalPathValue (F.path a _)) (hpt a a le_rfl)‖ = _
      rw [← h1]
    have hFout : ¬ ‖physicalPathValue (F.path H w)‖ < R := by
      intro h
      have := (physicalPathValue (F.path H w)).norm_coe_le_norm
        (hpt H a haH)
      rw [hval] at this
      linarith
    exact ⟨fun h ↦ absurd h.2 hFout, fun h ↦ absurd h.2 (not_lt.mpr hin)⟩

end
end MindFormal.A773ChangeOfMeasure
