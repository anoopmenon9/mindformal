import MindFormal.Chapters.Ch10.ReasoningPreparations.BeliefMoving
import MindFormal.Chapters.Ch10.ReasoningPreparations.BeliefReadout
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Logic.Reasoning
noncomputable section
open Set MeasureTheory MindFormal.ReasoningPreparations
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- VN1.5--VN1.7: completed original reports in every cell, strict loaded
latency cost, invalid false-endorsement reduction, all valid YES controls,
and one joint event. Every native event and probability is a conclusion. -/
theorem belief_full
    (E : Fin 8 → StateExperiment Ω N n T Λ J)
    (H : Fin 8 → ℝ≥0)
    (hH : ∀ a, (H a) ≤ (E a).horizon)
    (refData : Fin 8 → MindDriftData (Fin N) n T Λ)
    (R : (a : Fin 8) → Ω → LearningReference (refData a) (H a))
    (stream : Fin 8 → Set Ω)
    (allowance loading : Fin 8 → CoordinateIndex (Fin N) n T Λ → ℝ)
    (mismatch : Fin 8 → Ω → ℝ → ℝ)
    (failure e0 L delta clearance : Fin 8 → ℝ)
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
    (modulus : Fin 8 → Fin N → ℝ)
    (hmod : ∀ a, ∀ j, 0 ≤ (modulus a) j)
    (reads : ∀ a, ∀ ω ∈ (stream a), ∀ t : HorizonTime ((H a) : ℝ), pendingAt (E a) (H a) 0 ω t →
      ∀ s, ∀ hs : PhysicalMindState s, ‖s-((R a) ω).path t‖ ≤ (clearance a) → ∀ j,
      |(E a).mind.reads.guards false ⟨s,hs⟩ j-
        (E a).mind.reads.guards false ⟨((R a) ω).path t,((R a) ω).physical t⟩ j| ≤
          (modulus a) j*‖s-((R a) ω).path t‖)
    (report : Fin 2 → Fin N) (hinj : Function.Injective report)
    (ν : ℝ) (hν : 0<ν) (rates : ∀ a, (refData a).activity.ν=ν)
    (horizon : ∀ a, (beliefHi a:ℝ)/ν ≤ H a)
    (dx dT do_ : Fin 8 → ℝ) (offset : Fin 8 → Ω → ℝ → Fin 2 → ℝ)
    (entering : ∀ a, ∀ ω ∈ stream a, ∀ i,
      |((R a ω).realPath 0).val (.inr (.inl (report i)))-(beliefStart a i:ℝ)| ≤ dx a)
    (targets : ∀ a, ∀ ω ∈ stream a, ∀ t ∈ Ioc (0:ℝ) (H a), ∀ i,
      |(R a ω).target (report i) t-(beliefTarget a i:ℝ)| ≤ dT a)
    (offsets : ∀ a, ∀ ω ∈ stream a, ∀ t ∈ Icc (0:ℝ) (H a), ∀ i,
      |offset a ω t i| ≤ do_ a)
    (affine : ∀ a, ∀ ω ∈ stream a, ∀ t ∈ Icc (0:ℝ) (H a), ∀ i,
      (E a).mind.reads.guards false ((R a ω).realPath t) (report i)=
      ((R a ω).realPath t).val (.inr (.inl (report i)))+offset a ω t i-2/25)
    (scoreRoom : ∀ a i, max (dx a) (dT a)+do_ a+
      modulus a (report i)*(2*(e0 a+‖allowance a‖+delta a)*Real.exp (2*L a*H a))<3/1000)
    (others : ∀ a, ∀ ω ∈ stream a, ∀ t ∈ Icc (0:ℝ) ((beliefHi a:ℝ)/ν),
      ∀ j, (∀ i, j≠report i) →
      (E a).mind.reads.guards false ((R a ω).realPath t) j+
        modulus a j*(2*(e0 a+‖allowance a‖+delta a)*Real.exp (2*L a*H a))<0)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (same : ∀ a, (E a).ground.μ=μ) :
    let ε := fun a ↦ min 1 (failure a+∑ c ∈ Finset.univ.filter (fun c ↦ loading a c ≠ 0),
      2*Real.exp (-(allowance a c^2/(2*loading a c^2*H a))))
    let p := fun a ↦ μ.real (affirmative (E a) (H a) (report 0))
    report 0≠report 1 ∧
    (1-ε 0-ε 2≤p 0-p 2 ∧ |p 1-p 3|≤ε 1+ε 3 ∧
      1-(ε 0+ε 1+ε 2+ε 3)≤(p 0-p 2)-(p 1-p 3) ∧
      (ε 0+ε 1+ε 2+ε 3<1 → p 1-p 3<p 0-p 2) ∧
      (∀ a : Fin 8, 4≤a.val → 1-ε a≤p a)) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ ⋂ a,stream a ∧
      1-∑ a,ε a≤μ.real good ∧ ∀ ω ∈ good, ∃ time : Fin 8 → ℝ,
        (∀ a, time a ∈ Ioo ((beliefLo a:ℝ)/ν) ((beliefHi a:ℝ)/ν) ∧
          (E a).supportRecord (H a) false 0 ω=(time a,Sum.inl (report (beliefWinner a)))) ∧
        time 0<time 1 ∧ time 2<time 3 ∧ time 4<time 5 ∧ time 6<time 7 := by
  dsimp only
  obtain ⟨hne,good,hgm,hsub,hp,records,joint⟩ := belief_moving_events E H hH refData R stream allowance loading mismatch failure e0 L delta clearance ha hm hmass hstart he0 hL hd hi_ hb drift amplitude hroom modulus hmod reads report hinj ν hν rates horizon dx dT do_ offset entering targets offsets affine scoreRoom others μ same
  have probs := belief_probability_bounds E H report hinj μ good hgm _ hp (by
    intro a ω hω
    obtain ⟨t,_,he⟩ := records a ω hω
    exact congrArg Prod.snd he)
  refine ⟨hne,probs,⋂ a,good a,MeasurableSet.iInter hgm,?_,joint,?_⟩
  · intro ω hω
    exact mem_iInter.mpr (fun a ↦ hsub a (mem_iInter.mp hω a))
  · intro ω hω
    have allRecords (a : Fin 8) := records a ω (mem_iInter.mp hω a)
    choose time htime hrecords using allRecords
    exact ⟨time,fun a ↦ ⟨htime a,hrecords a⟩,belief_latency ν hν time htime⟩

end
end MindFormal.Logic.Reasoning
