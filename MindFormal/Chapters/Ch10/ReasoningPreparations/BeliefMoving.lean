import MindFormal.Chapters.Ch10.ReasoningPreparations.OpenFamily
import MindFormal.Chapters.Ch10.ReasoningPreparations.ReferenceScores
import MindFormal.Example.ReasoningPreparations.BeliefTables
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Logic.Reasoning
noncomputable section
open Set MeasureTheory MindFormal.ReasoningPreparations
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- All eight VN1 cells on original moving experiments. Complete target,
entering and value-offset enclosures imply the corner comparison; no winner,
actual-path estimate or probability is an input. -/
theorem belief_moving_events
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
    report 0≠report 1 ∧ ∃ good : Fin 8 → Set Ω,
      (∀ a, MeasurableSet (good a)) ∧ (∀ a, good a ⊆ stream a) ∧
      (∀ a, 1-min 1 (failure a+∑ c ∈ Finset.univ.filter (fun c ↦ loading a c ≠ 0),
        2*Real.exp (-(allowance a c^2/(2*loading a c^2*H a)))) ≤ μ.real (good a)) ∧
      (∀ a, ∀ ω ∈ good a, ∃ t ∈ Ioo ((beliefLo a:ℝ)/ν) ((beliefHi a:ℝ)/ν),
        (E a).supportRecord (H a) false 0 ω=(t,Sum.inl (report (beliefWinner a)))) ∧
      1-∑ a, min 1 (failure a+∑ c ∈ Finset.univ.filter (fun c ↦ loading a c ≠ 0),
        2*Real.exp (-(allowance a c^2/(2*loading a c^2*H a)))) ≤ μ.real (⋂ a,good a) := by
  refine ⟨fun h ↦ (by decide : (0:Fin 2)≠1) (hinj h),?_⟩
  have hlo (a : Fin 8) : (0:ℝ)≤(beliefLo a:ℝ)/ν :=
    div_nonneg (by exact_mod_cast (belief_data.2.1 a).1) hν.le
  have hlh (a : Fin 8) : (beliefLo a:ℝ)/ν≤(beliefHi a:ℝ)/ν :=
    div_le_div_of_nonneg_right (by exact_mod_cast (belief_data.2.1 a).2.1) hν.le
  have score (a : Fin 8) (ω : Ω) (hω : ω ∈ stream a)
      (t : ℝ) (ht : t ∈ Icc (0:ℝ) (H a)) (i : Fin 2) :
      |(E a).mind.reads.guards false ((R a ω).realPath t) (report i)-
        (beliefScore a (ν*t) i-2/25)| ≤ max (dx a) (dT a)+do_ a := by
    have hh := (reference_score_error (R a ω) (report i) ht (entering a ω hω i)
      (fun s hs ↦ targets a ω hω s ⟨hs.1,hs.2.trans ht.2⟩ i)
      (offset a ω t i) (offsets a ω hω t ht i)).2
    rw [affine a ω hω t ht i]
    rw [rates a,referenceActivity_rescale] at hh
    simpa only [LearningReference.realPath,beliefScore,sub_sub_sub_cancel_right] using hh
  apply pending_open_family_events E H hH refData R stream allowance loading mismatch
    failure e0 L delta clearance ha hm hmass hstart he0 hL hd hi_ hb drift amplitude hroom
    modulus hmod reads (fun a ↦ (beliefLo a:ℝ)/ν) (fun a ↦ (beliefHi a:ℝ)/ν)
    (fun a ↦ report (beliefWinner a)) hlo hlh horizon ?_ ?_ ?_ μ same
  · intro a ω hω t ht j
    by_cases hj : ∃ i, j=report i
    · obtain ⟨i,rfl⟩ := hj
      have hs := (abs_le.mp (score a ω hω t ⟨ht.1,ht.2.trans ((hlh a).trans (horizon a))⟩ i)).2
      have htν : ν*t≤(beliefLo a:ℝ) := by nlinarith [(le_div_iff₀ hν).mp ht.2]
      have hc := (belief_margins a).1 (ν*t) ⟨mul_nonneg hν.le ht.1,htν⟩ i
      linarith [scoreRoom a i]
    · exact others a ω hω t ⟨ht.1,ht.2.trans (hlh a)⟩ j (by simpa only [not_exists] using hj)
  · intro a ω hω
    have hs := (abs_le.mp (score a ω hω ((beliefHi a:ℝ)/ν)
      ⟨(hlo a).trans (hlh a),horizon a⟩ (beliefWinner a))).1
    have he : ν*((beliefHi a:ℝ)/ν)=(beliefHi a:ℝ) := by field_simp
    rw [he] at hs
    have hc := (belief_margins a).2.1
    linarith [scoreRoom a (beliefWinner a)]
  · intro a ω hω t ht j hjw
    by_cases hj : ∃ i, j=report i
    · obtain ⟨i,rfl⟩ := hj
      have hs := (abs_le.mp (score a ω hω t ⟨ht.1,ht.2.trans (horizon a)⟩ i)).2
      have htν : ν*t≤(beliefHi a:ℝ) := by nlinarith [(le_div_iff₀ hν).mp ht.2]
      have hc := (belief_margins a).2.2 (ν*t) ⟨mul_nonneg hν.le ht.1,htν⟩ i
        (fun h ↦ hjw (congrArg report h))
      linarith [scoreRoom a i]
    · exact others a ω hω t ht j (by simpa only [not_exists] using hj)

end
end MindFormal.Logic.Reasoning
