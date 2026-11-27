import MindFormal.Chapters.Ch07Concepts.GradedOddness.CalibratedNative
import MindFormal.Chapters.Ch07Concepts.GradedOddness.Features
import MindFormal.Chapters.Ch07Concepts.GradedOddness.Calibration
import MindFormal.Chapters.Ch07Concepts.GradedOddness.Means
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Concepts.GradedOddness
noncomputable section
open Set MeasureTheory MindFormal.Logic.Reasoning
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The sustained full-target aperture is integrated before applying the
common acquired rating scale. Neither an activity order nor a reference or
actual winner is supplied; the prepared raw input maximizers and complete
native margins are the source's separate calibration conditions. -/
theorem durable_native_ratings {A : Type*} [Finite A]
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
    (code : Fin N ⊕ Unit → ℝ) (range : ∀ o, code o ∈ Icc (1:ℝ) 7)
    (anchors : Fin 7 → ℝ) (ordered : StrictMono anchors)
    (K wr : ℝ) (hwr : 0<wr) (z : A → ℝ) (bin : A → Fin 7)
    (best : ∀ a j,K+wr*(2*anchors j*z a-(anchors j)^2) ≤
      K+wr*(2*anchors (bin a)*z a-(anchors (bin a))^2))
    (coded : ∀ a,code (Sum.inl (w a))=(bin a).val+1)
    (ωref : Ω) (category : Fin N) (t0 t : ℝ) (t0nonneg : 0≤t0) (duration : t0≤t)
    (apertures : ∀ a,t≤H a)
    (evocation : ∀ a,z a=(R a ωref).path.IccExtend (H a).coe_nonneg t (.inr (.inl category))) :
    ∀ a b (target0 target1 : ℝ) (k next : Fin 7),next.val=k.val+1 →
      (∀ s ∈ Ioc t0 t,(R a ωref).target category s≤target0) →
      (∀ s ∈ Ioc t0 t,target1≤(R b ωref).target category s) →
      referenceActivity (refData a).activity.ν target0
        ((R a ωref).path.IccExtend (H a).coe_nonneg t0 (.inr (.inl category))) (t-t0)<
          (anchors k+anchors next)/2 →
      (anchors k+anchors next)/2<referenceActivity (refData b).activity.ν target1
        ((R b ωref).path.IccExtend (H b).coe_nonneg t0 (.inr (.inl category))) (t-t0) →
      6*(min 1 (failure a+∑ c ∈ Finset.univ.filter (fun c ↦ loading a c ≠ 0),
      2*Real.exp (-(allowance a c^2/(2*loading a c^2*H a))))+
      min 1 (failure b+∑ c ∈ Finset.univ.filter (fun c ↦ loading b c ≠ 0),
      2*Real.exp (-(allowance b c^2/(2*loading b c^2*H b)))))<(bin b).val-(bin a).val →
      bin a<bin b ∧ (∫ ω,ratingRead (E a) (H a) code ω ∂μ)<
        (∫ ω,ratingRead (E b) (H b) code ω ∂μ) := by
  intro a b target0 target1 k next adjacent targets0 targets1 low high εgap
  have hu := (learningReference_activity_bounds (R a ωref) category t0nonneg duration
    (apertures a)).2 targets0
  have hl := (learningReference_activity_bounds (R b ωref) category t0nonneg duration
    (apertures b)).1 targets1
  apply calibrated_native_ratings E H hH refData R stream allowance loading mismatch failure
    e0 L delta clearance ha hm hmass hstart he0 hL hd hi_ hb drift amplitude hroom modulus
    hmod reads lo hi w hlo hlh hhi before ready wrong μ same code range anchors ordered
    K wr hwr z bin best coded a b k next adjacent
  · rw [evocation a]
    exact hu.trans_lt low
  · rw [evocation b]
    exact high.trans_le hl
  · exact εgap

end
end MindFormal.Concepts.GradedOddness
