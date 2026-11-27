import MindFormal.Chapters.Ch13.ProspectTransfer
import MindFormal.Chapters.Ch13.ProspectReadTests
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.DescribedChoice
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

def binaryKeep {N : ℕ} (port : Fin 2 ↪o Fin N) (j : Fin N) : Bool :=
  decide (j = port 0 ∨ j = port 1)

def binaryScore {N : ℕ} (port : Fin 2 ↪o Fin N) (score : Fin 2 → ℝ) (j : Fin N) : ℝ :=
  if j = port 0 then score 0 else score 1

theorem binaryScore_port {N : ℕ} (port : Fin 2 ↪o Fin N) (score : Fin 2 → ℝ) (i : Fin 2) :
    binaryScore port score (port i) = score i := by
  fin_cases i <;> simp [binaryScore, port.injective.eq_iff]

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The complete unequal-target binary product comparison. All targets
come from the same full reference pool; native score envelopes and the event
bill are derived by the existing transfer. -/
theorem binary_native_general {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    (B : OwnBox E H) (C : LoadComparison B) (R : OutputComparison C)
    (port : Fin 2 ↪o Fin N)
    (hH : H ≤ E.horizon) (hcell : C.cells = 1)
    (hstart : ∀ i, C.start (port i) = 0)
    (ex0 dT ev0 L bridge : ℝ) (hex : 0 ≤ ex0) (hdT : 0 ≤ dT)
    (hev : 0 ≤ ev0) (hL : 0 ≤ L) (hbridge : 0 ≤ bridge)
    (hbx : 0 ≤ B.ϖx) (hbv : 0 ≤ B.ϖv)
    (h_enter : ∀ i, C.startError (port i) ≤ ex0)
    (h_errors : ∀ j, 0 ≤ C.error 0 j)
    (h_support : ∀ i, (C.error 0 (port i) + ∑ j, C.error 0 j) / E.mind.activity.σ ≤ dT)
    (h_value : ∀ i b a, R.initialError (port i) b a ≤ ev0)
    (h_activity_read : ∀ i, R.activityModulus (port i) ≤ 1)
    (h_value_read : ∀ i, (∑ b, ∑ a, R.valueModulus (port i) b a) ≤ L)
    (score : Fin 2 → ℝ) (offset χ : ℝ)
    (h_encoding : ∀ i, ∀ t ∈ Icc (0 : ℝ) H,
      |physicalReadReal E.mind.reads.output (C.reference (port i) t) (R.value (port i)) -
        (C.reference (port i) t + offset + χ * score i)| ≤ bridge)
    (h_outside : ∀ s0 ∈ B.starts, ∀ s : PhysicalState N n T Λ,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s.val →
      ∀ j, E.mind.reads.outputs j = true → j ≠ port 0 → j ≠ port 1 →
        E.mind.reads.scores false s j < E.mind.reads.actionBar)
    (h_outputs : ∀ i, E.mind.reads.outputs (port i) = true)
    (w : Fin 2)
    (h_margin : ∀ i, ex0 + dT + 4 * B.ϖx + L * (ev0 + B.Kv * H + B.ϖv) + bridge <
      E.mind.reads.actionBar - (offset + χ * score i))
    (h_pairs : ∀ j, j ≠ w → 0 < normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) (port j) →
      (E.mind.reads.actionBar - (offset + χ * score w) + (ex0 + dT + 4 * B.ϖx + L * (ev0 + B.Kv * H + B.ϖv) + bridge)) *
        (normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) (port j)) <
      (E.mind.reads.actionBar - (offset + χ * score j) - (ex0 + dT + 4 * B.ϖx + L * (ev0 + B.Kv * H + B.ϖv) + bridge)) *
        (normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) (port w)))
    (h_deadline : E.mind.reads.actionBar - (offset + χ * score w) +
      (ex0 + dT + 4 * B.ϖx + L * (ev0 + B.Kv * H + B.ϖv) + bridge) ≤
      referenceActivity E.mind.activity.ν
        (normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) (port w)) 0 H) :
    1 - B.errorProbability ≤ E.ground.μ.real
      {ω | ∃ t ∈ Icc (0 : ℝ) H, E.supportRecord H false 0 ω = (t, Sum.inl (port w))} := by
  have kept (j : Fin N) (hj : binaryKeep port j = true) : ∃ i, j = port i := by
    simp only [binaryKeep, decide_eq_true_eq] at hj
    rcases hj with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  apply Prospect.moving_prospect_transfer B C R (binaryKeep port) hH hcell
    (fun j hj ↦ by obtain ⟨i, rfl⟩ := kept j hj; exact hstart i)
    ex0 dT ev0 L bridge hex hdT hev hL hbridge hbx hbv
    (fun j hj ↦ by obtain ⟨i, rfl⟩ := kept j hj; exact h_enter i) h_errors
    (fun j hj ↦ by obtain ⟨i, rfl⟩ := kept j hj; exact h_support i)
    (fun j hj ↦ by obtain ⟨i, rfl⟩ := kept j hj; exact h_value i)
    (fun j hj ↦ by obtain ⟨i, rfl⟩ := kept j hj; exact h_activity_read i)
    (fun j hj ↦ by obtain ⟨i, rfl⟩ := kept j hj; exact h_value_read i)
    (binaryScore port score) offset χ
  · intro j hj t ht
    obtain ⟨i, rfl⟩ := kept j hj
    simpa only [binaryScore_port] using h_encoding i t ht
  · intro s0 hs0 s hs j hj hk
    have hn : j ≠ port 0 ∧ j ≠ port 1 := by simpa [binaryKeep] using hk
    exact h_outside s0 hs0 s hs j hj hn.1 hn.2
  · exact h_outputs w
  · fin_cases w <;> simp [binaryKeep]
  · intro j hj
    obtain ⟨i, rfl⟩ := kept j hj
    simpa only [binaryScore_port] using h_margin i
  · simpa only [binaryScore_port] using h_deadline
  · intro j hj _ hk ht
    obtain ⟨i, rfl⟩ := kept j hk
    have hi : i ≠ w := fun h ↦ hj (congrArg port h)
    simpa only [binaryScore_port] using h_pairs i hi ht

/-- The equal-target specialization derives its product margins from the
complete score difference rather than assuming them. -/
theorem binary_native {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    (B : OwnBox E H) (C : LoadComparison B) (R : OutputComparison C)
    (port : Fin 2 ↪o Fin N)
    (hH : H ≤ E.horizon) (hcell : C.cells = 1)
    (hstart : ∀ i, C.start (port i) = 0)
    (ex0 dT ev0 L bridge : ℝ) (hex : 0 ≤ ex0) (hdT : 0 ≤ dT)
    (hev : 0 ≤ ev0) (hL : 0 ≤ L) (hbridge : 0 ≤ bridge)
    (hbx : 0 ≤ B.ϖx) (hbv : 0 ≤ B.ϖv)
    (h_enter : ∀ i, C.startError (port i) ≤ ex0)
    (h_errors : ∀ j, 0 ≤ C.error 0 j)
    (h_support : ∀ i, (C.error 0 (port i) + ∑ j, C.error 0 j) / E.mind.activity.σ ≤ dT)
    (h_value : ∀ i b a, R.initialError (port i) b a ≤ ev0)
    (h_activity_read : ∀ i, R.activityModulus (port i) ≤ 1)
    (h_value_read : ∀ i, (∑ b, ∑ a, R.valueModulus (port i) b a) ≤ L)
    (score : Fin 2 → ℝ) (offset χ target : ℝ) (hT : 0 < target)
    (h_targets : ∀ i, normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) (port i) = target)
    (h_encoding : ∀ i, ∀ t ∈ Icc (0 : ℝ) H,
      |physicalReadReal E.mind.reads.output (C.reference (port i) t) (R.value (port i)) -
        (C.reference (port i) t + offset + χ * score i)| ≤ bridge)
    (h_outside : ∀ s0 ∈ B.starts, ∀ s : PhysicalState N n T Λ,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s.val →
      ∀ j, E.mind.reads.outputs j = true → j ≠ port 0 → j ≠ port 1 →
        E.mind.reads.scores false s j < E.mind.reads.actionBar)
    (h_outputs : ∀ i, E.mind.reads.outputs (port i) = true)
    (w : Fin 2)
    (h_margin : ∀ i, ex0 + dT + 4 * B.ϖx + L * (ev0 + B.Kv * H + B.ϖv) + bridge <
      E.mind.reads.actionBar - (offset + χ * score i))
    (h_gap : ∀ j, j ≠ w →
      2 * (ex0 + dT + 4 * B.ϖx + L * (ev0 + B.Kv * H + B.ϖv) + bridge) <
        χ * (score w - score j))
    (h_deadline : E.mind.reads.actionBar - (offset + χ * score w) +
      (ex0 + dT + 4 * B.ϖx + L * (ev0 + B.Kv * H + B.ϖv) + bridge) ≤
      referenceActivity E.mind.activity.ν target 0 H) :
    1 - B.errorProbability ≤ E.ground.μ.real
      {ω | ∃ t ∈ Icc (0 : ℝ) H, E.supportRecord H false 0 ω = (t, Sum.inl (port w))} := by
  apply binary_native_general B C R port hH hcell hstart ex0 dT ev0 L bridge hex hdT hev hL
    hbridge hbx hbv h_enter h_errors h_support h_value h_activity_read h_value_read
    score offset χ h_encoding h_outside h_outputs w h_margin
  · intro j hj _
    simp only [h_targets]
    have hg := h_gap j hj
    nlinarith
  · simpa only [h_targets] using h_deadline

/-- The complete FR1.2 scores retain independently calibrated description
contributions on both programmes in both frames. -/
def framingScore (G L : ℝ → ℝ) (wg wl population : ℝ)
    (description : Bool → Fin 2 → ℝ) (frame : Bool) (i : Fin 2) : ℝ :=
  Prospect.framingScore G L wg wl population frame i + description frame i

def framingGap (G L : ℝ → ℝ) (wg wl population : ℝ)
    (description : Bool → Fin 2 → ℝ) (frame : Bool) : ℝ :=
  if frame then L (2 * population / 3) - wl * L population + description true 1 - description true 0
  else G (population / 3) - wg * G population + description false 0 - description false 1

theorem framing_gap_eq (G L : ℝ → ℝ) (wg wl population : ℝ)
    (description : Bool → Fin 2 → ℝ) (frame : Bool) :
    framingScore G L wg wl population description frame (if frame then 1 else 0) -
      framingScore G L wg wl population description frame (if frame then 0 else 1) =
      framingGap G L wg wl population description frame := by
  cases frame <;> simp [framingScore, Prospect.framingScore, framingGap] <;> ring

end
end MindFormal.DescribedChoice
