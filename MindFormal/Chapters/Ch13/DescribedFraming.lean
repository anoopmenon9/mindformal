import MindFormal.Chapters.Ch13.DescribedRace
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.DescribedChoice
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- FR1.2--3: every original state-dependent experiment obeys the intended
frame's native first-choice probability. Complete description contributions,
all primitive enclosure errors and the raised-bar deadline are retained. -/
theorem framing_native {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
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
    (G Lcurve : ℝ → ℝ) (wg wl population : ℝ)
    (description : Bool → Fin 2 → ℝ) (frame : Bool)
    (score : Fin 2 → ℝ)
    (h_scores : score = framingScore G Lcurve wg wl population description frame)
    (offset χ : ℝ)
    (h_encoding : ∀ i, ∀ t ∈ Icc (0 : ℝ) H,
      |physicalReadReal E.mind.reads.output (C.reference (port i) t) (R.value (port i)) -
        (C.reference (port i) t + offset + χ * score i)| ≤ bridge)
    (h_outside : ∀ s0 ∈ B.starts, ∀ s : PhysicalState N n T Λ,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s.val →
      ∀ j, E.mind.reads.outputs j = true → j ≠ port 0 → j ≠ port 1 →
        E.mind.reads.scores false s j < E.mind.reads.actionBar)
    (h_outputs : ∀ i, E.mind.reads.outputs (port i) = true)
    (h_margin : ∀ i, ex0 + dT + 4 * B.ϖx + L * (ev0 + B.Kv * H + B.ϖv) + bridge <
      E.mind.reads.actionBar - (offset + χ * score i))
    (h_race :
      (∃ target : ℝ, 0 < target ∧ (∀ i, normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) (port i) = target) ∧
        2 * (ex0 + dT + 4 * B.ϖx + L * (ev0 + B.Kv * H + B.ϖv) + bridge) < χ * framingGap G Lcurve wg wl population description frame ∧
        E.mind.reads.actionBar - (offset + χ * score (if frame then 1 else 0)) + (ex0 + dT + 4 * B.ϖx + L * (ev0 + B.Kv * H + B.ϖv) + bridge) ≤
          referenceActivity E.mind.activity.ν target 0 H) ∨
      ((∀ j, j ≠ (if frame then 1 else 0) → 0 < normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) (port j) →
          (E.mind.reads.actionBar - (offset + χ * score (if frame then 1 else 0)) + (ex0 + dT + 4 * B.ϖx + L * (ev0 + B.Kv * H + B.ϖv) + bridge)) * (normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) (port j)) <
          (E.mind.reads.actionBar - (offset + χ * score j) - (ex0 + dT + 4 * B.ϖx + L * (ev0 + B.Kv * H + B.ϖv) + bridge)) * (normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) (port (if frame then 1 else 0)))) ∧
        E.mind.reads.actionBar - (offset + χ * score (if frame then 1 else 0)) + (ex0 + dT + 4 * B.ϖx + L * (ev0 + B.Kv * H + B.ϖv) + bridge) ≤
          referenceActivity E.mind.activity.ν (normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) (port (if frame then 1 else 0))) 0 H)) :
    1 - B.errorProbability ≤ E.ground.μ.real
      {ω | ∃ t ∈ Icc (0 : ℝ) H, E.supportRecord H false 0 ω = (t, Sum.inl (port (if frame then 1 else 0)))} := by
  rcases h_race with ⟨target, hT, h_targets, h_gap, h_deadline⟩ | ⟨h_pairs, h_deadline⟩
  · apply binary_native B C R port hH hcell hstart ex0 dT ev0 L bridge hex hdT hev hL
      hbridge hbx hbv h_enter h_errors h_support h_value h_activity_read h_value_read
      score offset χ target hT h_targets h_encoding h_outside h_outputs
      (if frame then 1 else 0) h_margin ?_ h_deadline
    intro j hj
    have hj' : j = (if frame then 0 else 1) := by
      cases frame <;> fin_cases j <;> simp_all
    subst j
    rw [h_scores, framing_gap_eq]
    exact h_gap
  · exact binary_native_general B C R port hH hcell hstart ex0 dT ev0 L bridge hex hdT hev hL
      hbridge hbx hbv h_enter h_errors h_support h_value h_activity_read h_value_read
      score offset χ h_encoding h_outside h_outputs (if frame then 1 else 0) h_margin
      h_pairs h_deadline

end
end MindFormal.DescribedChoice
