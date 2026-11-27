import MindFormal.Chapters.Ch07Concepts.GradedOddness.RatingTransfer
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

/-- A common learned seven-bin scale plus complete moving native margins.
The maximizers are of the prepared raw receiver inputs; actual acts and
means are derived from the original experiments. One bin pays at most six
points times the two complete failure allowances. -/
theorem calibrated_native_ratings {A : Type*} [Finite A]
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
 :
    ∀ a b (k next : Fin 7),next.val=k.val+1 →
      z a<(anchors k+anchors next)/2 → (anchors k+anchors next)/2<z b →
      6*(min 1 (failure a+∑ c ∈ Finset.univ.filter (fun c ↦ loading a c ≠ 0),
      2*Real.exp (-(allowance a c^2/(2*loading a c^2*H a))))+
      min 1 (failure b+∑ c ∈ Finset.univ.filter (fun c ↦ loading b c ≠ 0),
      2*Real.exp (-(allowance b c^2/(2*loading b c^2*H b)))))<(bin b).val-(bin a).val →
      bin a<bin b ∧
      (∫ ω,ratingRead (E a) (H a) code ω ∂μ)<
        (∫ ω,ratingRead (E b) (H b) code ω ∂μ) := by
  classical
  let := Fintype.ofFinite A
  have htransfer := rating_transfer E H hH refData R stream allowance loading mismatch failure e0 L delta clearance ha hm hmass hstart he0 hL hd hi_ hb drift amplitude hroom modulus hmod reads lo hi w hlo hlh hhi before ready wrong μ same code range
  intro a b k next hadj hlo' hhi' εgap
  have hb' := calibrated_bins anchors ordered K wr (z a) (z b) hwr k next
    (bin a) (bin b) hadj hlo' hhi' (best a) (best b)
  refine ⟨hb',htransfer.2.1 a b ?_⟩
  rw [coded a,coded b]
  linarith [εgap]

end
end MindFormal.Concepts.GradedOddness
