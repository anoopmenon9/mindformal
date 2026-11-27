import MindFormal.Chapters.Ch10.ReasoningPreparations.Family
import MindFormal.Chapters.Ch10.ReasoningPreparations.BeliefReadout
import MindFormal.Example.ReasoningPreparations.FiniteProbability
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Logic.Reasoning
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-! VN1.6--7 with complete native records and the two separately priced arms. -/
theorem opposed_responses
    (E : Fin 2 → StateExperiment Ω N n T Λ J)
    (H : Fin 2 → ℝ≥0)
    (hH : ∀ a, (H a) ≤ (E a).horizon)
    (refData : Fin 2 → MindDriftData (Fin N) n T Λ)
    (R : (a : Fin 2) → Ω → LearningReference (refData a) (H a))
    (stream : Fin 2 → Set Ω)
    (allowance loading : Fin 2 → CoordinateIndex (Fin N) n T Λ → ℝ)
    (mismatch : Fin 2 → Ω → ℝ → ℝ)
    (failure e0 L delta clearance : Fin 2 → ℝ)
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
    (modulus : Fin 2 → Fin N → ℝ)
    (hmod : ∀ a, ∀ j, 0 ≤ (modulus a) j)
    (reads : ∀ a, ∀ ω ∈ (stream a), ∀ t : HorizonTime ((H a) : ℝ), pendingAt (E a) (H a) 0 ω t →
      ∀ s, ∀ hs : PhysicalMindState s, ‖s-((R a) ω).path t‖ ≤ (clearance a) → ∀ j,
      |(E a).mind.reads.guards false ⟨s,hs⟩ j-
        (E a).mind.reads.guards false ⟨((R a) ω).path t,((R a) ω).physical t⟩ j| ≤
          (modulus a) j*‖s-((R a) ω).path t‖)
    (lo hi : Fin 2 → ℝ)
    (w : Fin 2 → Fin N)
    (hlo : ∀ a, 0 ≤ (lo a))
    (hlh : ∀ a, (lo a) ≤ (hi a))
    (hhi : ∀ a, (hi a) ≤ (H a))
    (before : ∀ a, ∀ ω ∈ (stream a), ∀ t ∈ Ico (0:ℝ) (lo a), ∀ j,
      (E a).mind.reads.guards false (((R a) ω).realPath t) j+
        (modulus a) j*(2*((e0 a)+‖(allowance a)‖+(delta a))*Real.exp (2*(L a)*(H a))) < 0)
    (ready : ∀ a, ∀ ω ∈ (stream a),
      (modulus a) (w a)*(2*((e0 a)+‖(allowance a)‖+(delta a))*Real.exp (2*(L a)*(H a))) ≤
        (E a).mind.reads.guards false (((R a) ω).realPath (hi a)) (w a))
    (wrong : ∀ a, ∀ ω ∈ (stream a), ∀ t ∈ Icc (0:ℝ) (hi a), ∀ j, j ≠ (w a) →
      (E a).mind.reads.guards false (((R a) ω).realPath t) j+
        (modulus a) j*(2*((e0 a)+‖(allowance a)‖+(delta a))*Real.exp (2*(L a)*(H a))) < 0)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (same : ∀ a, (E a).ground.μ=μ)
    (opposed : w 0≠w 1) :
    let ε := fun a ↦ min 1 (failure a+∑ c ∈ Finset.univ.filter (fun c ↦ loading a c ≠ 0),
      2*Real.exp (-(allowance a c^2/(2*loading a c^2*H a))))
    let p := fun a ↦ μ.real (affirmative (E a) (H a) (w 0))
    1-ε 0-ε 1 ≤ p 0-p 1 ∧ (ε 0+ε 1<1 → p 1<p 0) ∧
    ∃ good : Set Ω,MeasurableSet good ∧ 1-(ε 0+ε 1) ≤ μ.real good ∧
      ∀ ω ∈ good,
        (∀ a,∃ t ∈ Icc (lo a) (hi a),(E a).supportRecord (H a) false 0 ω=(t,Sum.inl (w a))) ∧
        ((E 0).supportRecord (H 0) false 0 ω).2≠((E 1).supportRecord (H 1) false 0 ω).2 := by
  intro ε p
  obtain ⟨good,hgm,_,hp,records,joint⟩ := pending_family_events E H hH refData R stream allowance loading mismatch failure e0 L delta clearance ha hm hmass hstart he0 hL hd hi_ hb drift amplitude hroom modulus hmod reads lo hi w hlo hlh hhi before ready wrong μ same
  have labels a ω hω := congrArg Prod.snd (records a ω hω).choose_spec.2
  have h0 := (first_label_probability (E 0) (H 0) μ (good 0) (hgm 0) (ε 0)
    (hp 0) (w 0) (w 0) (labels 0)).1 rfl
  have h1 := (first_label_probability (E 1) (H 1) μ (good 1) (hgm 1) (ε 1)
    (hp 1) (w 0) (w 1) (labels 1)).2.1 (Ne.symm opposed)
  refine ⟨by dsimp [p]; linarith,fun h ↦ by dsimp [p]; linarith,
    ⋂ a,good a,MeasurableSet.iInter hgm,?_,?_⟩
  · simpa only [Fin.sum_univ_two] using joint
  · intro ω hω
    have hg a := mem_iInter.mp hω a
    refine ⟨fun a ↦ records a ω (hg a),?_⟩
    rw [labels 0 ω (hg 0),labels 1 ω (hg 1)]
    exact fun h ↦ opposed (Sum.inl.inj h)

end
end MindFormal.Logic.Reasoning
