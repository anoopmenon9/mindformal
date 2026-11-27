import MindFormal.Chapters.Ch06.ResponsiveConsequences.Probability
import MindFormal.Chapters.Ch06.ResponsiveConsequences.Perturbation
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Hit events use the constructed activity and the existing raw awareness
clock, including a hit at the deadline. -/
theorem hit_measurable (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (i : Fin N) (α : ℝ) :
    MeasurableSet {ω | ∃ t ∈ Icc (0 : ℝ) H,
      α ≤ (E.supportHistory ω).state t (.inr (.inl i))} := by
  have he : {ω | ∃ t ∈ Icc (0 : ℝ) H, α ≤ (E.supportHistory ω).state t (.inr (.inl i))} =
      {ω | awarenessTime E.own.data.toPhysicalNoiseData i α ω ≤ H} := by
    ext ω
    exact (awarenessTime_le_iff _ _ _ _ _).symm
  rw [he]
  exact measurableSet_le (awarenessTime_measurable _ _ _) measurable_const

/-- SR8/SR12/SR13: a complete responsive certificate with a uniform positive
finite-deadline miss margin forces the own-noise hit probability to zero.
Returned-stream and entering failures are retained and must tend to zero. -/
theorem below_ceiling (E : ℝ → StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (hH0 : 0 < H) (hH : ∀ χ, 0 < χ → H ≤ (E χ).horizon)
    (R : ∀ χ, LearningReference (E χ).mind.drift H)
    (B : ℝ → Set (MindState (Fin N) n T Λ))
    (modes : ℝ → Ω → ℝ → Set ((Fin N → ℝ) × (Fin N → ℝ)))
    (L δ b A r : ℝ) (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hb : 0 < b) (hA : 0 ≤ A)
    (hroom : Page.completeError H L δ b A < r)
    (hbox : ∀ χ, 0 < χ → ∀ t, ∀ s, PhysicalMindState s → ‖s-(R χ).path t‖ ≤ r → s ∈ B χ)
    (Gd : CoordinateIndex (Fin N) n T Λ → ℝ)
    (stream : ℝ → Set Ω) (εstream εinit : ℝ → ℝ)
    (hεstream : Tendsto εstream (𝓝[>] 0) (𝓝 0))
    (hεinit : Tendsto εinit (𝓝[>] 0) (𝓝 0))
    (hstreamMass : ∀ χ, 0 < χ → (E χ).ground.μ.real (stream χ)ᶜ ≤ εstream χ)
    (hinitMass : ∀ χ, 0 < χ → (E χ).ground.μ.real
      {ω | δ < ‖((E χ).start.state ω).val-(R χ).start.val‖} ≤ εinit χ)
    (attained : ∀ χ, 0 < χ → ∀ ω ∈ stream χ, ∀ t ∈ Icc (0 : ℝ) H,
      (((E χ).supportHistory ω).input t,((E χ).supportHistory ω).pulse t) ∈ modes χ ω t)
    (lip : ∀ χ, 0 < χ → ∀ ω ∈ stream χ, ∀ t ∈ Icc (0 : ℝ) H,
      ∀ uq ∈ modes χ ω t, ∀ s ∈ B χ, PhysicalMindState s →
      ∀ z ∈ B χ, PhysicalMindState z →
      ‖assembledDrift (E χ).mind.drift uq.1 uq.2 s-
        assembledDrift (E χ).mind.drift uq.1 uq.2 z‖ ≤ L*‖s-z‖)
    (loading : ∀ χ, 0 < χ → ∀ ω ∈ stream χ, ∀ t ∈ Icc (0 : ℝ) H,
      ∀ uq ∈ modes χ ω t, ∀ s ∈ B χ, PhysicalMindState s → ∀ c,
      (∃ i l, c = .inr (.inr (.inr (i,l)))) ∨
        ∑ j, ((E χ).mind.amplitude (s,uq.1,uq.2) c j)^2 ≤ (χ*Gd c)^2)
    (budget : ∀ χ, 0 < χ → ∀ ω ∈ stream χ,
      (∫⁻ t in Ioc (0 : ℝ) H, ⨆ s : B χ, ENNReal.ofReal
        ‖assembledDrift (E χ).mind.drift (((E χ).supportHistory ω).input t)
          (((E χ).supportHistory ω).pulse t) s.val-
          assembledDrift (E χ).mind.drift ((R χ).input t) ((R χ).mode t) s.val‖) ≤
        ENNReal.ofReal A)
    (i : Fin N) (α : ℝ)
    (ceiling : ∀ χ, 0 < χ → ∀ t ∈ Icc (0 : ℝ) H, (R χ).target i t ≤ α)
    (start : ∀ χ, 0 < χ → (R χ).path.IccExtend H.property 0 (.inr (.inl i)) < α)
    (clearance : ∀ χ, 0 < χ → Page.completeError H L δ b A <
      (α-(R χ).path.IccExtend H.property 0 (.inr (.inl i))) *
        Real.exp (-(E χ).mind.drift.activity.ν*H)) :
    Tendsto (fun χ ↦ (E χ).ground.μ.real {ω | ∃ t ∈ Icc (0 : ℝ) H,
      α ≤ ((E χ).supportHistory ω).state t (.inr (.inl i))}) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun χ ↦ (E χ).ground.μ.real {ω | ∃ t ∈ Icc (0 : ℝ) H,
      α ≤ ((E χ).supportHistory ω).state t (.inr (.inl i))}ᶜ) (𝓝[>] 0) (𝓝 1) := by
  have price := ((complete_failure_limit (show 0 < (H : ℝ) from hH0) hb Gd).add hεstream).add hεinit
  have upper : ∀ χ, 0 < χ → (E χ).ground.μ.real {ω | ∃ t ∈ Icc (0 : ℝ) H,
      α ≤ ((E χ).supportHistory ω).state t (.inr (.inl i))} ≤
      Page.completeFailure H b (fun c ↦ χ*Gd c)+εstream χ+εinit χ := by
    intro χ hχ
    have h := (finite_probability (E χ) H (hH χ hχ) (R χ) (B χ) (modes χ)
      L δ b A r hL hδ hb hA hroom (hbox χ hχ) (fun c ↦ χ*Gd c)
      (stream χ) (εstream χ) (εinit χ) (hstreamMass χ hχ) (hinitMass χ hχ)
      (attained χ hχ) (lip χ hχ) (loading χ hχ) (budget χ hχ) i α).2.1
    apply (h ?_).trans (min_le_right _ _)
    intro t ht
    have hg := ceiling_gap (R χ) i α (start χ hχ) (ceiling χ hχ) t ht
    linarith [clearance χ hχ]
  have hit : Tendsto (fun χ ↦ (E χ).ground.μ.real {ω | ∃ t ∈ Icc (0 : ℝ) H,
      α ≤ ((E χ).supportHistory ω).state t (.inr (.inl i))}) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using price)
    · exact Eventually.of_forall fun _ ↦ measureReal_nonneg
    · filter_upwards [self_mem_nhdsWithin] with χ hχ
      exact upper χ hχ
  refine ⟨hit,?_⟩
  have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub hit
  apply (show Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) from by simpa using hh).congr
  intro χ
  let : IsProbabilityMeasure (E χ).ground.μ := (E χ).ground.probability
  have hc := probReal_add_probReal_compl (μ := (E χ).ground.μ) (hit_measurable (E χ) H i α)
  simp only [Set.mem_Icc] at hc ⊢
  linarith only [hc]

/-- SR9/SR12/SR13: a natively attained sustained complete target supplies
an explicit protected hit by the deadline, hence probability tending to one.
This is conditional on the entire responsive certificate, not existence of
an accessible branch or proximity across an unprotected discontinuity. -/
theorem sustained_hit (E : ℝ → StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (hH0 : 0 < H) (hH : ∀ χ, 0 < χ → H ≤ (E χ).horizon)
    (R : ∀ χ, LearningReference (E χ).mind.drift H)
    (B : ℝ → Set (MindState (Fin N) n T Λ))
    (modes : ℝ → Ω → ℝ → Set ((Fin N → ℝ) × (Fin N → ℝ)))
    (L δ b A r : ℝ) (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hb : 0 < b) (hA : 0 ≤ A)
    (hroom : Page.completeError H L δ b A < r)
    (hbox : ∀ χ, 0 < χ → ∀ t, ∀ s, PhysicalMindState s → ‖s-(R χ).path t‖ ≤ r → s ∈ B χ)
    (Gd : CoordinateIndex (Fin N) n T Λ → ℝ)
    (stream : ℝ → Set Ω) (εstream εinit : ℝ → ℝ)
    (hεstream : Tendsto εstream (𝓝[>] 0) (𝓝 0))
    (hεinit : Tendsto εinit (𝓝[>] 0) (𝓝 0))
    (hstreamMass : ∀ χ, 0 < χ → (E χ).ground.μ.real (stream χ)ᶜ ≤ εstream χ)
    (hinitMass : ∀ χ, 0 < χ → (E χ).ground.μ.real
      {ω | δ < ‖((E χ).start.state ω).val-(R χ).start.val‖} ≤ εinit χ)
    (attained : ∀ χ, 0 < χ → ∀ ω ∈ stream χ, ∀ t ∈ Icc (0 : ℝ) H,
      (((E χ).supportHistory ω).input t,((E χ).supportHistory ω).pulse t) ∈ modes χ ω t)
    (lip : ∀ χ, 0 < χ → ∀ ω ∈ stream χ, ∀ t ∈ Icc (0 : ℝ) H,
      ∀ uq ∈ modes χ ω t, ∀ s ∈ B χ, PhysicalMindState s →
      ∀ z ∈ B χ, PhysicalMindState z →
      ‖assembledDrift (E χ).mind.drift uq.1 uq.2 s-
        assembledDrift (E χ).mind.drift uq.1 uq.2 z‖ ≤ L*‖s-z‖)
    (loading : ∀ χ, 0 < χ → ∀ ω ∈ stream χ, ∀ t ∈ Icc (0 : ℝ) H,
      ∀ uq ∈ modes χ ω t, ∀ s ∈ B χ, PhysicalMindState s → ∀ c,
      (∃ i l, c = .inr (.inr (.inr (i,l)))) ∨
        ∑ j, ((E χ).mind.amplitude (s,uq.1,uq.2) c j)^2 ≤ (χ*Gd c)^2)
    (budget : ∀ χ, 0 < χ → ∀ ω ∈ stream χ,
      (∫⁻ t in Ioc (0 : ℝ) H, ⨆ s : B χ, ENNReal.ofReal
        ‖assembledDrift (E χ).mind.drift (((E χ).supportHistory ω).input t)
          (((E χ).supportHistory ω).pulse t) s.val-
          assembledDrift (E χ).mind.drift ((R χ).input t) ((R χ).mode t) s.val‖) ≤
        ENNReal.ofReal A)
    (i : Fin N) (α : ℝ)
    (access Tlow dx : ℝ) (haccess : 0 ≤ access) (hdx : 0 < dx)
    (hα : 0 ≤ α) (hT : α+dx < Tlow)
    (deadline : ∀ χ, 0 < χ →
      access+Real.log (Tlow/(Tlow-α-dx))/(E χ).mind.drift.activity.ν ≤ H)
    (sustained : ∀ χ, 0 < χ → ∀ t ∈ Ioc access
      (access+Real.log (Tlow/(Tlow-α-dx))/(E χ).mind.drift.activity.ν), Tlow ≤ (R χ).target i t)
    (clearance : Page.completeError H L δ b A ≤ dx) :
    Tendsto (fun χ ↦ (E χ).ground.μ.real {ω | ∃ t ∈ Icc (0 : ℝ) H,
      α ≤ ((E χ).supportHistory ω).state t (.inr (.inl i))}) (𝓝[>] 0) (𝓝 1) := by
  have price := ((complete_failure_limit (show 0 < (H : ℝ) from hH0) hb Gd).add hεstream).add hεinit
  have lower : ∀ χ, 0 < χ → 1-(Page.completeFailure H b (fun c ↦ χ*Gd c)+εstream χ+εinit χ) ≤
      (E χ).ground.μ.real {ω | ∃ t ∈ Icc (0 : ℝ) H,
        α ≤ ((E χ).supportHistory ω).state t (.inr (.inl i))} := by
    intro χ hχ
    have h := (finite_probability (E χ) H (hH χ hχ) (R χ) (B χ) (modes χ)
      L δ b A r hL hδ hb hA hroom (hbox χ hχ) (fun c ↦ χ*Gd c)
      (stream χ) (εstream χ) (εinit χ) (hstreamMass χ hχ) (hinitMass χ hχ)
      (attained χ hχ) (lip χ hχ) (loading χ hχ) (budget χ hχ) i α).2.2
    apply (le_max_right _ _).trans (h ?_)
    have he : Tlow-(α+dx) = Tlow-α-dx := by ring
    have hh := reference_arrival (R χ) i (Tlow := Tlow) (level := α+dx)
      haccess (by linarith) hT (by simpa only [he] using deadline χ hχ)
      (by simpa only [he] using sustained χ hχ)
    refine ⟨access+Real.log (Tlow/(Tlow-α-dx))/(E χ).mind.drift.activity.ν,
      ⟨?_,deadline χ hχ⟩,?_⟩
    · have hd : 0 < Tlow-α-dx := by linarith
      have hl : 0 ≤ Real.log (Tlow/(Tlow-α-dx)) :=
        Real.log_nonneg ((one_le_div hd).mpr (by linarith))
      exact add_nonneg haccess (div_nonneg hl (E χ).mind.drift.activity.ν_pos.le)
    · rw [he] at hh
      exact (show α+Page.completeError H L δ b A ≤ α+dx from by linarith only [clearance]).trans hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub price) tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with χ hχ
    exact lower χ hχ
  · exact Eventually.of_forall fun χ ↦ by
      let : IsProbabilityMeasure (E χ).ground.μ := (E χ).ground.probability
      exact measureReal_le_one

end
end MindFormal.ResponsiveConsequences
