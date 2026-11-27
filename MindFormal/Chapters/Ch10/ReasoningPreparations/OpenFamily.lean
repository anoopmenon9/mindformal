import MindFormal.Chapters.Ch10.ReasoningPreparations.Family
import MindFormal.Chapters.Ch10.ReasoningPreparations.OpenFirst
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Logic.Reasoning
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- IL1.2 / VN1.6: the complete family of coefficient and native margin
conditions produces individual and joint completed records. Each arm keeps
its own horizon, rates, moving reference and own state-dependent loading. -/
theorem pending_open_family_events {A : Type*} [Fintype A]
    (E : A → StateExperiment Ω N n T Λ J)
    (H : A → ℝ≥0)
    (hH : ∀ a, (H a) ≤ (E a).horizon)
    (refData : A → MindDriftData (Fin N) n T Λ)
    (R : (a : A) → Ω → LearningReference (refData a) (H a))
    (stream : A → Set Ω)
    (allowance loading : A → CoordinateIndex (Fin N) n T Λ → ℝ)
    (mismatch : A → Ω → ℝ → ℝ)
    (failure e0 L delta clearance : A → ℝ)
    (ha : ∀ a, ∀ c, 0 < (allowance a) c)
    (hm : ∀ a, MeasurableSet (stream a))
    (hmass : ∀ a, 1-(failure a) ≤ (E a).ground.μ.real (stream a))
    (hstart : ∀ a, ∀ ω ∈ (stream a), ‖((E a).start.state ω).val-((R a) ω).start.val‖ ≤ (e0 a))
    (he0 : ∀ a, 0 ≤ (e0 a))
    (hL : ∀ a, 0 ≤ (L a))
    (hd : ∀ a, 0 ≤ (delta a))
    (hi_ : ∀ a, ∀ ω ∈ (stream a), IntervalIntegrable ((mismatch a) ω) volume 0 (H a))
    (hb : ∀ a, ∀ ω ∈ (stream a), ∀ t : HorizonTime ((H a) : ℝ),
      pendingAt (E a) (H a) 0 ω t → (∫ s in (0 : ℝ)..(t : ℝ),(mismatch a) ω s) ≤ (delta a))
    (drift : ∀ a, ∀ ω ∈ (stream a), ∀ t : HorizonTime ((H a) : ℝ), pendingAt (E a) (H a) 0 ω t →
      ∀ s, PhysicalMindState s → ‖s-((R a) ω).path t‖ ≤ (clearance a) →
      ‖assembledDrift (E a).mind.drift (((E a).supportHistory ω).input t)
          (((E a).supportHistory ω).pulse t) s-
        learningForcing (refData a) (H a).coe_nonneg ((R a) ω).input ((R a) ω).mode ((R a) ω).path t‖ ≤
          (L a)*‖s-((R a) ω).path t‖+(mismatch a) ω t)
    (amplitude : ∀ a, ∀ ω ∈ (stream a), ∀ t : HorizonTime ((H a) : ℝ), pendingAt (E a) (H a) 0 ω t →
      ∀ s, PhysicalMindState s → ‖s-((R a) ω).path t‖ ≤ (clearance a) → ∀ c,
      ∑ j, ((E a).mind.amplitude (s,((E a).supportHistory ω).input t,
        ((E a).supportHistory ω).pulse t) c j)^2 ≤ (loading a) c^2)
    (hroom : ∀ a, 2*((e0 a)+‖(allowance a)‖+(delta a))*Real.exp (2*(L a)*(H a)) < (clearance a))
    (modulus : A → Fin N → ℝ)
    (hmod : ∀ a, ∀ j, 0 ≤ (modulus a) j)
    (reads : ∀ a, ∀ ω ∈ (stream a), ∀ t : HorizonTime ((H a) : ℝ), pendingAt (E a) (H a) 0 ω t →
      ∀ s, ∀ hs : PhysicalMindState s, ‖s-((R a) ω).path t‖ ≤ (clearance a) → ∀ j,
      |(E a).mind.reads.guards false ⟨s,hs⟩ j-
        (E a).mind.reads.guards false ⟨((R a) ω).path t,((R a) ω).physical t⟩ j| ≤
          (modulus a) j*‖s-((R a) ω).path t‖)
    (lo hi : A → ℝ)
    (w : A → Fin N)
    (hlo : ∀ a, 0 ≤ (lo a))
    (hlh : ∀ a, (lo a) ≤ (hi a))
    (hhi : ∀ a, (hi a) ≤ (H a))
    (before : ∀ a, ∀ ω ∈ (stream a), ∀ t ∈ Icc (0:ℝ) (lo a), ∀ j,
      (E a).mind.reads.guards false (((R a) ω).realPath t) j+
        (modulus a) j*(2*((e0 a)+‖(allowance a)‖+(delta a))*Real.exp (2*(L a)*(H a))) < 0)
    (ready : ∀ a, ∀ ω ∈ (stream a),
      (modulus a) (w a)*(2*((e0 a)+‖(allowance a)‖+(delta a))*Real.exp (2*(L a)*(H a))) <
        (E a).mind.reads.guards false (((R a) ω).realPath (hi a)) (w a))
    (wrong : ∀ a, ∀ ω ∈ (stream a), ∀ t ∈ Icc (0:ℝ) (hi a), ∀ j, j ≠ (w a) →
      (E a).mind.reads.guards false (((R a) ω).realPath t) j+
        (modulus a) j*(2*((e0 a)+‖(allowance a)‖+(delta a))*Real.exp (2*(L a)*(H a))) < 0)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (same : ∀ a, (E a).ground.μ=μ) :
    ∃ good : A → Set Ω,
      (∀ a, MeasurableSet (good a)) ∧
      (∀ a, good a ⊆ stream a) ∧
      (∀ a, 1-min 1 (failure a+∑ c ∈ Finset.univ.filter (fun c ↦ loading a c ≠ 0),
        2*Real.exp (-(allowance a c^2/(2*loading a c^2*H a)))) ≤ μ.real (good a)) ∧
      (∀ a, ∀ ω ∈ good a, ∃ t ∈ Ioo (lo a) (hi a),
        (E a).supportRecord (H a) false 0 ω=(t,Sum.inl (w a))) ∧
      1-∑ a, min 1 (failure a+∑ c ∈ Finset.univ.filter (fun c ↦ loading a c ≠ 0),
        2*Real.exp (-(allowance a c^2/(2*loading a c^2*H a)))) ≤ μ.real (⋂ a,good a) := by
  have each (a : A) := pending_first_open_event (refData:=refData a) (E a) (H a) (hH a) (R a) (stream a) (allowance a) (loading a) (mismatch a) (failure a) (e0 a) (L a) (delta a) (clearance a) (ha a) (hm a) (hmass a) (hstart a) (he0 a) (hL a) (hd a) (hi_ a) (hb a) (drift a) (amplitude a) (hroom a) (modulus a) (hmod a) (reads a) (lo a) (hi a) (w a) (hlo a) (hlh a) (hhi a) (before a) (ready a) (wrong a)
  choose good hgm hsub hmass hrecords using each
  have hp (a : A) := hmass a
  simp only [same] at hp
  refine ⟨good,hgm,hsub,hp,hrecords,?_⟩
  exact MindFormal.ReasoningPreparations.finite_intersection_mass μ good hgm _ hp

end
end MindFormal.Logic.Reasoning
