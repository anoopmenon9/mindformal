import MindFormal.Chapters.Ch07.CoupledRecall
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The four named holds on the existing verified reference. Both II losses
remain in the exact neutral writer; only the leading coefficient omits them. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
namespace NeutralComparison
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {noise : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- Two equal unit paired study blocks and a subsequent cue-only probe.
The gap is measured between blocks, and delay after the second block. -/
def task (p gap delay probe : ℝ) (cue answer : Fin N) (t : ℝ) (i : Fin N) : ℝ :=
  if t ∈ Ioc 0 p ∪ Ioc (p+gap) (2*p+gap) then
    if i=cue ∨ i=answer then 1 else 0
  else if t ∈ Ioc (2*p+gap+delay) (2*p+gap+delay+probe) ∧ i=cue then 1 else 0

theorem writer (C : LearningRun Ω N n T Λ J noise) (z : Ω)
    (i j : Fin N) (V : Fin N → Fin n → T → ℝ) (b : ℝ → Fin N → ℝ) (m : ℝ)
    (h_gain : ∀ t ∈ Icc 0 (C.horizon : ℝ),
      currentGain C.data.toPhysicalNoiseData.data ((C.reference z).input t) (C.refState z t)=m)
    (h_value : ∀ t ∈ Icc 0 (C.horizon : ℝ), ∀ k, mindValue (C.refState z t) k=V k)
    (h_attention : ∀ t ∈ Icc 0 (C.horizon : ℝ), (C.reference z).mode t=0)
    (h_acts : ∀ t ∈ Icc 0 (C.horizon : ℝ), (C.reference z).input t=b t)
    (h_drive : ∀ u k, C.data.toPhysicalNoiseData.data.drive u 0 (V k)=u) :
    ∀ t ∈ Icc 0 (C.horizon : ℝ), C.refDrift z t (.inl (i,j))=
      m*((1-C.data.toPhysicalNoiseData.data.β)*C.refPresence z j t*
        (b t i-∑ l, mindRelation (C.refState z t) i l*C.refAct z l t)+
      C.data.toPhysicalNoiseData.data.β*C.refAct z i t*
        (C.refPresence z j t-mindRelation (C.refState z t) i j)) := by
  intro t ht
  change assembledDrift _ _ _ _ _ = _
  rw [relation_drift_eq,h_gain t ht]
  unfold structuralBracket
  rw [h_value t ht i,h_attention t ht,h_acts t ht]
  simp only [Pi.zero_apply,h_drive]
  rfl

/-- The same full writer in activity units and with its stated linear
positive presence. Time normalization and the presence calibration are used
in the identity, rather than left as unused comparison conditions. -/
theorem linear_writer (C : LearningRun Ω N n T Λ J noise) (z : Ω)
    (i j : Fin N) (V : Fin N → Fin n → T → ℝ) (b : ℝ → Fin N → ℝ) (m : ℝ)
    (weight : Λ → ℝ)
    (h_gain : ∀ t ∈ Icc 0 (C.horizon : ℝ),
      currentGain C.data.toPhysicalNoiseData.data ((C.reference z).input t) (C.refState z t)=m)
    (h_value : ∀ t ∈ Icc 0 (C.horizon : ℝ), ∀ k, mindValue (C.refState z t) k=V k)
    (h_attention : ∀ t ∈ Icc 0 (C.horizon : ℝ), (C.reference z).mode t=0)
    (h_acts : ∀ t ∈ Icc 0 (C.horizon : ℝ), (C.reference z).input t=b t)
    (h_drive : ∀ u k, C.data.toPhysicalNoiseData.data.drive u 0 (V k)=u)
    (h_units : C.data.toPhysicalNoiseData.data.activity.ν=1)
    (h_linear : ∀ r, C.data.toPhysicalNoiseData.data.presence r=∑ l, weight l*r l) :
    ∀ t ∈ Icc 0 (C.horizon : ℝ), C.refDrift z t (.inl (i,j))/
      C.data.toPhysicalNoiseData.data.activity.ν=
      m*((1-C.data.toPhysicalNoiseData.data.β)*(∑ l, weight l*mindTrace (C.refState z t) j l)*
        (b t i-∑ l, mindRelation (C.refState z t) i l*C.refAct z l t)+
      C.data.toPhysicalNoiseData.data.β*C.refAct z i t*
        ((∑ l, weight l*mindTrace (C.refState z t) j l)-mindRelation (C.refState z t) i j)) := by
  intro t ht
  rw [h_units,div_one,writer C z i j V b m h_gain h_value h_attention h_acts h_drive t ht]
  simp only [LearningRun.refPresence,h_linear]

end NeutralComparison
end
end MindFormal
