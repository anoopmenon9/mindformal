/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Chapters.Unplaced.A1029AttentionTiming.WearBound
import MindFormal.Run.ChapterBundles
set_option linter.style.header false

/-! Paper 2, attention timing, (14)–(17) on the actual run, from any origin `a ≥ 0`, for one
scalar value element at one horizon with identity response. Nothing is deleted: the primary
delivery and every other content's prediction form the forcing `Ω`. -/

namespace MindFormal.A1029AttentionTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N : ℕ} {Λ : Type*} [Fintype Λ]

/-- Presence `C_i = c(r_i)` on the run. -/
def pres (G : PhysicalGlobalData N 1 Unit Λ) (i : Fin N) (s : ℝ) : ℝ :=
  G.data.presence (mindTrace (G.state s) i)

/-- Its rate `Ċ_i`, read through D4. -/
def presRate (G : PhysicalGlobalData N 1 Unit Λ) (i : Fin N) (s : ℝ) : ℝ :=
  assembledPresenceRate G.data (G.state s) i

/-- The scalar value `v_i`. -/
def val (G : PhysicalGlobalData N 1 Unit Λ) (i : Fin N) (s : ℝ) : ℝ :=
  mindValue (G.state s) i 0 ()

/-- (14): `Ω_i = κ(u_B) + Σ_{j≠i} (Ċ_j − C_j/τ) v_j`, the rest of the common value error. -/
def otherForcing (G : PhysicalGlobalData N 1 Unit Λ) (i : Fin N) (s : ℝ) : ℝ :=
  G.data.reward (G.input s) 0 +
    ∑ j ∈ Finset.univ.erase i, (presRate G j s - pres G j s / G.data.τ ()) * val G j s

/-- The raw value innovation of content `i` after the origin `a`. -/
def valInnov (G : PhysicalGlobalData N 1 Unit Λ) (i : Fin N) (a s : ℝ) : ℝ :=
  G.driver (a + s).toNNReal (.inr (.inr (.inl (i, 0, ())))) -
    G.driver a.toNNReal (.inr (.inr (.inl (i, 0, ()))))

/-- (15) pointwise: with identity response, III's drift for `v_i` is
`η(C_iĊ_i − C_i²/τ)v_i + ηC_iΩ_i`. -/
theorem value_drift_split (G : PhysicalGlobalData N 1 Unit Λ)
    (hresp : ∀ δ, G.data.response δ = δ) (i : Fin N) (s : ℝ) :
    assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inr (.inr (.inl (i, 0, ())))) =
      G.data.η 0 * pres G i s * (presRate G i s - pres G i s / G.data.τ ()) * val G i s +
        G.data.η 0 * pres G i s * otherForcing G i s := by
  simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, hresp, assembledResidual, otherForcing,
    pres, presRate, val]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring

theorem valInnov_continuous (G : PhysicalGlobalData N 1 Unit Λ) (i : Fin N) (a : ℝ) :
    Continuous (valInnov G i a) :=
  ((continuous_apply _).comp (G.driver.continuous.comp
    (continuous_real_toNNReal.comp (continuous_const.add continuous_id)))).sub continuous_const

theorem val_continuous (G : PhysicalGlobalData N 1 Unit Λ) (i : Fin N) :
    Continuous (val G i) := by
  change Continuous fun s ↦ G.state s (.inr (.inr (.inl (i, 0, ()))))
  exact (continuous_apply _).comp G.state.continuous

/-- (15) on a window: `v_i(a + s) = v_i(a) + ∫₀^s (ηC(Ċ − C/τ)v + ηCΩ) + ξ^v`. -/
theorem value_window (G : PhysicalGlobalData N 1 Unit Λ) (hresp : ∀ δ, G.data.response δ = δ)
    (i : Fin N) {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    val G i (a + s) = val G i a +
      (∫ u in (0 : ℝ)..s, (G.data.η 0 * pres G i (a + u) *
        (presRate G i (a + u) - pres G i (a + u) / G.data.τ ()) * val G i (a + u) +
          G.data.η 0 * pres G i (a + u) * otherForcing G i (a + u))) + valInnov G i a s := by
  have e1 := physicalGlobal_coordinate_equation G (a + s) (by linarith)
    (.inr (.inr (.inl (i, 0, ()))))
  have e0 := physicalGlobal_coordinate_equation G a ha (.inr (.inr (.inl (i, 0, ()))))
  simp only [add_zero] at e1 e0
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (physicalGlobal_drift_coordinate_integrable G (.inr (.inr (.inl (i, 0, ())))) le_rfl ha)
    (physicalGlobal_drift_coordinate_integrable G (.inr (.inr (.inl (i, 0, ()))))
      ha (by linarith : a ≤ a + s))
  have hshift : (∫ u in (0 : ℝ)..s, (G.data.η 0 * pres G i (a + u) *
      (presRate G i (a + u) - pres G i (a + u) / G.data.τ ()) * val G i (a + u) +
        G.data.η 0 * pres G i (a + u) * otherForcing G i (a + u))) =
      ∫ u in a..a + s, assembledDrift G.data (G.input u) (G.pulse u) (G.state u)
        (.inr (.inr (.inl (i, 0, ())))) := by
    have hc := intervalIntegral.integral_comp_add_left (a := 0) (b := s)
      (fun u ↦ assembledDrift G.data (G.input u) (G.pulse u) (G.state u)
        (.inr (.inr (.inl (i, 0, ()))))) a
    rw [add_zero] at hc
    rw [← hc]
    apply intervalIntegral.integral_congr
    intro u _
    simp only [value_drift_split G hresp]
  have hv1 : val G i (a + s) = G.state (a + s) (.inr (.inr (.inl (i, 0, ())))) := rfl
  have hv0 : val G i a = G.state a (.inr (.inr (.inl (i, 0, ())))) := rfl
  rw [hshift, hv1, hv0, e1, e0]
  unfold valInnov
  linarith

/-- The presence along the run has derivative `Ċ` at every positive time. -/
theorem pres_hasDerivAt (G : PhysicalGlobalData N 1 Unit Λ)
    (hc : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt G.data.presence
      (presenceDifferential G.data r) {r | 0 ≤ r} r) (i : Fin N) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (pres G i) (presRate G i s) s := by
  have hr : HasDerivAt (fun u ↦ mindTrace (G.state u) i)
      (fun l ↦ G.data.rate l * (mindActivity (G.state s) i - mindTrace (G.state s) i l)) s :=
    hasDerivAt_pi.mpr fun l ↦
      (physicalGlobal_trace_derivative G s hs.le i l).hasDerivAt (Ici_mem_nhds hs)
  have hnn (u : ℝ) : 0 ≤ mindTrace (G.state u) i := fun l ↦ (G.realPath u).property.2 i l
  have hmaps : MapsTo (fun u ↦ mindTrace (G.state u) i) univ {r | 0 ≤ r} := fun u _ ↦ hnn u
  have hp := (hc _ (hnn s)).comp_hasDerivWithinAt s hr.hasDerivWithinAt hmaps
  rw [hasDerivWithinAt_univ] at hp
  convert hp using 1
  · rfl
  simp only [presenceDifferential, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, presRate, assembledPresenceRate]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem pres_continuous (G : PhysicalGlobalData N 1 Unit Λ)
    (hc : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt G.data.presence
      (presenceDifferential G.data r) {r | 0 ≤ r} r) (i : Fin N) : Continuous (pres G i) := by
  have hcont : ContinuousOn G.data.presence {r | 0 ≤ r} := fun r hr ↦
    (hc r hr).continuousWithinAt
  have htr : Continuous fun u ↦ mindTrace (G.state u) i := by
    refine continuous_pi fun l ↦ ?_
    change Continuous fun u ↦ G.state u (.inr (.inr (.inr (i, l))))
    exact (continuous_apply _).comp G.state.continuous
  exact hcont.comp_continuous htr fun u l ↦ (G.realPath u).property.2 i l

/-- **(16)–(17) on the run.** On a window from origin `a`, with presence `C_i ≤ C₊` and the
transformed value innovation `N_i = ∫ e^{−ηC_i²/2} dξ^v` within `h_v`:
`|v_i(a + t)| ≤ e^{η(C₊² − C_i(a)²)/2}|v_i(a)| e^{−(η/τ)∫C_i²} + e^{ηC₊²/2}(η∫C_i|Ω_i| + 2h_v)`,
with `Ω_i` the primary delivery plus every other content's prediction. -/
theorem value_wear_run (G : PhysicalGlobalData N 1 Unit Λ) (hresp : ∀ δ, G.data.response δ = δ)
    (hc : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt G.data.presence
      (presenceDifferential G.data r) {r | 0 ≤ r} r)
    (hp0 : ∀ r : Λ → ℝ, 0 ≤ r → 0 ≤ G.data.presence r)
    (hη : 0 < G.data.η 0) (hτ : 0 < G.data.τ ()) (i : Fin N) {a t Cp hv : ℝ} (ha : 0 ≤ a)
    (ht : 0 ≤ t) (hCp : ∀ s ∈ Icc 0 t, pres G i (a + s) ≤ Cp)
    (hN : ∀ s ∈ Icc 0 t, |valueInnovation (G.data.η 0) (fun u ↦ pres G i (a + u))
      (fun u ↦ presRate G i (a + u)) (valInnov G i a) s| ≤ hv) :
    |val G i (a + t)| ≤ Real.exp (G.data.η 0 * (Cp ^ 2 - pres G i a ^ 2) / 2) * |val G i a| *
        Real.exp (-(G.data.η 0 / G.data.τ ()) * ∫ s in (0 : ℝ)..t, pres G i (a + s) ^ 2) +
      Real.exp (G.data.η 0 * Cp ^ 2 / 2) *
        (G.data.η 0 * (∫ s in (0 : ℝ)..t, pres G i (a + s) * |otherForcing G i (a + s)|) +
          2 * hv) := by
  set η := G.data.η 0
  set τ := G.data.τ ()
  have hpc : Continuous (fun u ↦ pres G i (a + u)) :=
    (pres_continuous G hc i).comp (continuous_const.add continuous_id)
  have hpdc : Continuous (fun u ↦ presRate G i (a + u)) :=
    (actual_presence_rate_continuous G i).comp (continuous_const.add continuous_id)
  have hderiv : ∀ s, 0 < s → HasDerivAt (fun u ↦ pres G i (a + u)) (presRate G i (a + s)) s := by
    intro s hs
    exact HasDerivAt.comp_const_add a s (pres_hasDerivAt G hc i (by linarith : 0 < a + s))
  have hvc : Continuous (fun u ↦ val G i (a + u)) :=
    (val_continuous G i).comp (continuous_const.add continuous_id)
  have hpnn : ∀ s, 0 ≤ pres G i s := fun s ↦ hp0 _ fun l ↦ (G.realPath s).property.2 i l
  -- the forcing is integrable: the drift minus its continuous wear part
  have hF : IntervalIntegrable (fun u ↦ η * pres G i (a + u) * otherForcing G i (a + u))
      volume 0 t := by
    have hd := (physicalGlobal_drift_coordinate_integrable G (.inr (.inr (.inl (i, 0, ()))))
      ha (by linarith : a ≤ a + t)).comp_add_left a
    simp only [sub_self, add_sub_cancel_left] at hd
    have hw : IntervalIntegrable (fun u ↦ η * pres G i (a + u) *
        (presRate G i (a + u) - pres G i (a + u) / τ) * val G i (a + u)) volume 0 t :=
      (((continuous_const.mul hpc).mul (hpdc.sub (hpc.div_const τ))).mul hvc).intervalIntegrable _ _
    refine (hd.sub hw).congr ?_
    intro u _
    simp only [value_drift_split G hresp]
    ring
  have hb := value_wear_bound (η := η) (τ := τ) (pp := Cp) (b := hv) hη hτ ht
    (fun u ↦ pres G i (a + u)) (fun u ↦ presRate G i (a + u)) (fun u ↦ val G i (a + u))
    (valInnov G i a) (fun u ↦ η * pres G i (a + u) * otherForcing G i (a + u)) hpc hpdc hderiv
    hvc (valInnov_continuous G i a) hF
    (fun s hs ↦ by
      rw [add_zero]
      exact value_window G hresp i ha hs.1) (fun s _ ↦ hpnn _) hCp hN
  simp only [add_zero] at hb
  have habs : (∫ s in (0 : ℝ)..t, |η * pres G i (a + s) * otherForcing G i (a + s)|) =
      η * ∫ s in (0 : ℝ)..t, pres G i (a + s) * |otherForcing G i (a + s)| := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    simp only
    rw [abs_mul, abs_mul, abs_of_pos hη, abs_of_nonneg (hpnn _)]
    ring
  rw [habs] at hb
  exact hb

end
end MindFormal.A1029AttentionTiming
