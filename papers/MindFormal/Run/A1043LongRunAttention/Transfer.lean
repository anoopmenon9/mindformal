/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1029AttentionTiming.MomentIto
import MindFormal.Tools.A1043LongRunAttention.Reference
set_option linter.style.header false

/-! Paper 2, long-run attention, (28)–(29): the reference read along the run's own native pulse,
and its transfer to the actual learner. The run's focus pulse of a content is the visits' pulse
of its own native selections, which are at least `ρ` apart. Over any window, the actual activity
lies within the full target discrepancy `ε(1 − e^{−νt})` and the raw-noise margins `2h` (below)
and `4h` (above) of the reference along that pulse; nothing is frozen and no schedule is derived.
On a constant-noise run the noise margins hold with the explicit Gaussian excursion chance. -/

namespace MindFormal.A1043LongRunAttention
noncomputable section
open Set MeasureTheory A1029AttentionTiming
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The native selection times of content `i`. -/
def selVisits (G : PhysicalGlobalData N n T Λ) (i : Fin N) : Set ℝ :=
  {u | ∃ k, G.event true k = some (u, i)}

theorem selVisits_countable (G : PhysicalGlobalData N n T Λ) (i : Fin N) :
    (selVisits G i).Countable := by
  have : selVisits G i ⊆ Set.range (fun k ↦ ((G.event true k).map Prod.fst).getD 0) := by
    rintro u ⟨k, hk⟩; exact ⟨k, by simp [hk]⟩
  exact (Set.countable_range _).mono this

theorem selVisits_nonneg (G : PhysicalGlobalData N n T Λ) (i : Fin N) :
    ∀ υ ∈ selVisits G i, 0 ≤ υ := by
  rintro υ ⟨k, hk⟩; exact event_time_nonneg G hk

/-- Native selections of one content are at least the pause apart. -/
theorem selVisits_separated (G : PhysicalGlobalData N n T Λ) (i : Fin N) :
    ∀ υ ∈ selVisits G i, ∀ υ' ∈ selVisits G i, υ ≠ υ' → G.pause true ≤ |υ - υ'| := by
  rintro υ ⟨k, hk⟩ υ' ⟨k', hk'⟩ hne
  set H : ℝ≥0 := (max υ υ').toNNReal
  have h1 := native_of_event G hk (H := H) ((le_max_left _ _).trans (Real.le_coe_toNNReal _))
  have h2 := native_of_event G hk' (H := H) ((le_max_right _ _).trans (Real.le_coe_toNNReal _))
  rcases lt_trichotomy k k' with h | h | h
  · have := native_event_separated _ h h1 h2
    rw [abs_sub_comm, abs_of_pos (by linarith [G.pause_pos true])]; linarith
  · subst h; rw [hk] at hk'; exact absurd (Prod.mk.inj (Option.some.inj hk')).1 hne
  · have := native_event_separated _ h h2 h1
    rw [abs_of_pos (by linarith [G.pause_pos true])]; linarith

/-- **The run's pulse is the visits' pulse of its own selections.** -/
theorem run_pulse_eq (G : PhysicalGlobalData N n T Λ) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    G.pulse t i = visitPulse (G.pause true) (selVisits G i) t := by
  have hH : t = ((t.toNNReal : ℝ≥0) : ℝ) := (Real.coe_toNNReal t ht).symm
  have hiff : (∃ n s, ((G.native t true).search n).event = some (s, i) ∧ s ≤ t ∧
      t < s + G.pause true) ↔ ∃ υ ∈ selVisits G i, υ ≤ t ∧ t < υ + G.pause true := by
    constructor
    · rintro ⟨k, s, he, hs, hst⟩
      rw [hH] at he
      exact ⟨s, ⟨k, event_of_native G he⟩, hs, hst⟩
    · rintro ⟨s, ⟨k, he⟩, hs, hst⟩
      refine ⟨k, s, ?_, hs, hst⟩
      have := native_of_event G he (H := t.toNNReal) (hs.trans (Real.le_coe_toNNReal t))
      rwa [← hH] at this
  unfold PhysicalGlobalData.pulse nativeFocusPulse visitPulse
  by_cases h : ∃ υ ∈ selVisits G i, υ ≤ t ∧ t < υ + G.pause true
  · have h' := hiff.mpr h
    simp only [h, h', ↓reduceIte]
  · have h' := mt hiff.mp h
    simp only [h, h', ↓reduceIte]

/-- The reference target along the run's own pulse is interval integrable. -/
theorem pulse_target_integrable (G : PhysicalGlobalData N n T Λ) (i : Fin N) (Toff Tatt : ℝ)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    IntervalIntegrable (fun u ↦ Toff + (Tatt - Toff) * G.pulse (a + u) i) volume 0 r := by
  have hf := (target_integrable (ρ := G.pause true) (selVisits_countable G i) Toff Tatt a
    (a + r)).comp_add_left a
  simp only [add_sub_cancel_left, sub_self] at hf
  refine hf.congr ?_
  rw [uIoc_of_le hr]
  intro u hu
  simp only
  rw [run_pulse_eq G i (by linarith [hu.1])]

/-- **The transfer (28).** Over any window from `a`, with the actual target within `ε` of the
reference target along the run's own pulse and the raw innovation within `h`, the actual activity
is enclosed by the reference: `x̄ − ε(1 − e^{−νr}) − 2h ≤ x ≤ x̄ + ε(1 − e^{−νr}) + 4h`. -/
theorem pulse_transfer (G : PhysicalGlobalData N n T Λ) (i : Fin N) {a r Toff Tatt ε h : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r)
    (henv : ∀ u ∈ Ioc 0 r, |G.target i (a + u) - (Toff + (Tatt - Toff) * G.pulse (a + u) i)| ≤ ε)
    (hξ : ∀ u ∈ Icc 0 r, |innov G i a u| ≤ h) :
    expConv G.data.activity.ν (mindActivity (G.state a) i)
          (fun u ↦ Toff + (Tatt - Toff) * G.pulse (a + u) i) r -
        ε * (1 - Real.exp (-G.data.activity.ν * r)) - 2 * h ≤ mindActivity (G.state (a + r)) i ∧
      mindActivity (G.state (a + r)) i ≤
        expConv G.data.activity.ν (mindActivity (G.state a) i)
          (fun u ↦ Toff + (Tatt - Toff) * G.pulse (a + u) i) r +
        ε * (1 - Real.exp (-G.data.activity.ν * r)) + 4 * h := by
  set ν := G.data.activity.ν
  have hν : 0 < ν := G.data.activity.ν_pos
  obtain ⟨hlo, hup⟩ := window_envelope G i ha hr hξ
  have hdiff := expConv_sub_le (ν := ν) (x₀ := mindActivity (G.state a) i)
    (xb₀ := mindActivity (G.state a) i) (d₀ := 0) hν hr (shifted_target_integrable G i ha hr)
    (pulse_target_integrable G i Toff Tatt ha hr) (by simp)
  have hT := shifted_target_integrable G i ha hr
  have hTb := pulse_target_integrable G i Toff Tatt ha hr
  have hker : Continuous fun w ↦ Real.exp (-ν * (r - w)) := by fun_prop
  have hint : ν * ∫ w in (0 : ℝ)..r, Real.exp (-ν * (r - w)) *
      |G.target i (a + w) - (Toff + (Tatt - Toff) * G.pulse (a + w) i)| ≤
        ε * (1 - Real.exp (-ν * r)) := by
    have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hr
      (((hT.sub hTb).abs).continuousOn_mul hker.continuousOn)
      ((by fun_prop : Continuous fun w ↦ Real.exp (-ν * (r - w)) * ε).intervalIntegrable 0 r)
      (fun w hw ↦ mul_le_mul_of_nonneg_left (henv w ⟨hw.1, hw.2.le⟩) (Real.exp_pos _).le)
    rw [intervalIntegral.integral_mul_const] at hmono
    have hk := expKernel_integral hν r
    have := mul_le_mul_of_nonneg_left hmono hν.le
    calc _ ≤ ν * ((∫ w in (0 : ℝ)..r, Real.exp (-ν * (r - w))) * ε) := this
      _ = ε * (ν * ∫ w in (0 : ℝ)..r, Real.exp (-ν * (r - w))) := by ring
      _ = _ := by rw [hk]
  have hd' : |expConv ν (mindActivity (G.state a) i) (fun u ↦ G.target i (a + u)) r -
      expConv ν (mindActivity (G.state a) i)
        (fun u ↦ Toff + (Tatt - Toff) * G.pulse (a + u) i) r| ≤
        ε * (1 - Real.exp (-ν * r)) := le_trans hdiff (by rw [zero_add]; exact hint)
  have hd := abs_le.mp hd'
  change max (expConv ν (mindActivity (G.state a) i) (fun u ↦ G.target i (a + u)) r - 2 * h) 0 ≤
    _ at hlo
  change _ ≤ expConv ν (mindActivity (G.state a) i) (fun u ↦ G.target i (a + u)) r + 4 * h at hup
  have hl := (le_max_left _ _).trans hlo
  constructor <;> linarith [hd.1, hd.2]

variable {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J]

/-- **The finite certificate and its chance (28)–(29).** On a constant-noise run, from every
origin `s` through `H > 0`: on every event `Env` on which each content's actual target
stays within `ε_i` of its reference target along its own pulse, and which fails with chance at
most `ε_T`, every content's activity stays within `ε_i(1 − e^{−νr})` and the noise margins `2h_i`,
`4h_i` of its reference, with chance at least `1 − ε_T − 2Σ_i exp(−h_i²/(2G_i²H))`. -/
theorem certificate_chance (E : AdmittedExperiment Ω N n T Λ J) (s H : ℝ≥0) (hH : 0 < H)
    (Toff Tatt ε h : Fin N → ℝ) (hh : ∀ i, 0 < h i) {Env : Set Ω}
    (henv : ∀ ω ∈ Env, ∀ i, ∀ u ∈ Ioc 0 (H : ℝ),
      |(E.data.toPhysicalNoiseData.globalData ω).target i (s + u) - (Toff i + (Tatt i - Toff i) *
        (E.data.toPhysicalNoiseData.globalData ω).pulse (s + u) i)| ≤ ε i)
    {εT : ℝ} (hεT : E.ground.μ.real Envᶜ ≤ εT) :
    1 - εT - ∑ i, 2 * Real.exp (-(h i ^ 2 / (2 * loadNormSq (actRow E i) * H))) ≤
      E.ground.μ.real {ω | ∀ i, ∀ r ∈ Icc (0 : ℝ) H,
        expConv E.mind.drift.activity.ν
            (mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state s) i)
            (fun u ↦ Toff i + (Tatt i - Toff i) *
              (E.data.toPhysicalNoiseData.globalData ω).pulse (s + u) i) r -
          ε i * (1 - Real.exp (-E.mind.drift.activity.ν * r)) - 2 * h i ≤
            mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state (s + r)) i ∧
        mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state (s + r)) i ≤
          expConv E.mind.drift.activity.ν
            (mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state s) i)
            (fun u ↦ Toff i + (Tatt i - Toff i) *
              (E.data.toPhysicalNoiseData.globalData ω).pulse (s + u) i) r +
          ε i * (1 - Real.exp (-E.mind.drift.activity.ν * r)) + 4 * h i} := by
  have hw := window_excursion E s H hH (c := id) h (fun i ↦ Real.sqrt (loadNormSq (actRow E i)))
    hh (fun i ↦ le_rfl)
  simp only [id, Real.sq_sqrt (loadNormSq_nonneg _)] at hw
  set Exc := {ω | ∀ i, ∀ r ∈ Icc (0 : ℝ) H,
    |innov (E.data.toPhysicalNoiseData.globalData ω) i s r| < h i}
  have hsub : Env ∩ Exc ⊆ {ω | ∀ i, ∀ r ∈ Icc (0 : ℝ) H,
      expConv E.mind.drift.activity.ν
            (mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state s) i)
            (fun u ↦ Toff i + (Tatt i - Toff i) *
              (E.data.toPhysicalNoiseData.globalData ω).pulse (s + u) i) r -
          ε i * (1 - Real.exp (-E.mind.drift.activity.ν * r)) - 2 * h i ≤
            mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state (s + r)) i ∧
        mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state (s + r)) i ≤
          expConv E.mind.drift.activity.ν
            (mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state s) i)
            (fun u ↦ Toff i + (Tatt i - Toff i) *
              (E.data.toPhysicalNoiseData.globalData ω).pulse (s + u) i) r +
          ε i * (1 - Real.exp (-E.mind.drift.activity.ν * r)) + 4 * h i} := by
    rintro ω ⟨hω, hx⟩ i r hr
    exact pulse_transfer _ i s.coe_nonneg hr.1 (fun u hu ↦ henv ω hω i u
      ⟨hu.1, hu.2.trans hr.2⟩) (fun u hu ↦ (hx i u ⟨hu.1, hu.2.trans hr.2⟩).le)
  have hcov : Exc ⊆ (Env ∩ Exc) ∪ Envᶜ := by
    intro ω hω
    by_cases h' : ω ∈ Env
    · exact Or.inl ⟨h', hω⟩
    · exact Or.inr h'
  have h1 : E.ground.μ.real Exc ≤ E.ground.μ.real (Env ∩ Exc) + E.ground.μ.real Envᶜ :=
    (measureReal_mono hcov (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have h2 := measureReal_mono hsub (measure_ne_top E.ground.μ _)
  linarith

end
end MindFormal.A1043LongRunAttention
