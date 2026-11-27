import MindFormal.Run.A654StandardsWhole.Tracking
import MindFormal.Chapters.Ch17.A640Standards.MovingWorld

set_option linter.style.header false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- The by-parts form of the two signed Stieltjes terms. Cumulative
innovation and minimal activity reflection come from the same geometry.
The target may have jumps; no derivative has replaced its signed term. -/
def ExactTrackingIdentity {ω : Ω} (G : NativeGeometry E a H ω)
    (i : Fin (N a)) (χ : ℝ) (p : ℝ → ℝ) : Prop :=
  let c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) := .inr (.inl i)
  let T := fun s : ℝ ↦ target E.observed a s.toNNReal ω i
  let hx := (G.dynamics c).linearize (ν := (E.observed.member a).activity.ν) T (fun _ ↦ rfl)
  let cumulative := fun s ↦ (G.noise c).IccExtend H.coe_nonneg s+
    hx.lower.IccExtend H.coe_nonneg s
  likelihood E.observed a χ H ω i-p H =
    Real.exp (-(E.observed.member a).activity.ν*H)*
      (likelihood E.observed a χ 0 ω i-p 0)+
    (E.observed.member a).activity.ν*(∫ s in (0 : ℝ)..H,
      Real.exp (-(E.observed.member a).activity.ν*((H : ℝ)-s))*(T s/χ-p s))-
    A640Standards.MovingTarget.filtered (E.observed.member a).activity.ν H p+
    A640Standards.MovingTarget.filtered (E.observed.member a).activity.ν H cumulative/χ

/-- SM2.2--SM2.4 for one complete native experiment, entering history,
target, unit and horizon. Primitive all-mode full-state drift/energy and
stream bounds construct one measurable event, exclude the analytic stop,
and give both the exact identity (also for integrable jumping targets)
and the AC-target tracking estimate. Every scalar activity, signed W/v
innovation is charged once; zero energy costs zero. The physical floor
is zero, W/v are unbounded, and no mean innovation is silently centered. -/
@[clause "19.62" 3]
theorem result_19_62_3_L655 [Finite J]
    (C : OrdinaryCertificateData (E := E) a H) {χ : ℝ} (hχ : 0 < χ)
    (p : Fin (N a) → ℝ → ℝ) (εin εsupp u : Fin (N a) → ℝ)
    (hp : ∀ i, AbsolutelyContinuousOnInterval (p i) 0 H)
    (world : ∀ i, ∀ᵐ t ∂volume, t ∈ Icc (0 : ℝ) H → |deriv (p i) t| ≤ u i)
    (entering : ∀ ω ∈ C.stream, ∀ i,
      |activity E.observed a 0 ω i / χ - p i 0| ≤ εin i)
    (mismatch : ∀ t ≤ H, ∀ s : MindState (Fin (N a)) (n a) (V a) (Λ a), PhysicalMindState s →
      InCertificateBox C.X C.W C.v C.R s → ∀ input ∈ C.inputs t, 0 ≤ input →
      ∀ q : Fin (N a) → ℝ, (∀ j, q j ∈ ({0,1} : Set ℝ)) → ∀ i,
      |normalizedTarget (E.observed.member a).activity.σ (E.observed.member a).activity.g
        (assembledInputs (E.observed.member a).drift input q s) i/χ-p i t| ≤ εsupp i) :
    C.toCertificate.errorProbability = min 1 (C.failure +
      ∑ c, if C.cap c=0 then 0 else
        2*Real.exp (-(C.allowance c)^2/(2*C.cap c))) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ C.stream ∧
      1-C.toCertificate.errorProbability ≤ μ.real good ∧ ∀ ω ∈ good,
      ∃ G : NativeGeometry E a H ω,
        (H : WithTop ℝ≥0) < C.toCertificate.stop ω ∧
        (∀ t ≤ H, InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω) ∧
          ∀ c, |CountableScopeRepair.CompleteProjection.coordinateInnovation E a c t ω| <
            C.allowance c) ∧
        (∀ i (q : ℝ → ℝ), IntervalIntegrable q volume 0 H → ExactTrackingIdentity G i χ q) ∧
        (∀ i, |likelihood E.observed a χ H ω i-p i H| ≤
          Real.exp (-(E.observed.member a).activity.ν*H)*εin i+
          (1-Real.exp (-(E.observed.member a).activity.ν*H))*
            (εsupp i+u i/(E.observed.member a).activity.ν)+
          4*C.allowance (.inr (.inl i))/χ) := by
  let : Fintype J := Fintype.ofFinite J
  refine ⟨rfl,?_⟩
  obtain ⟨good,hm,hs,hprob,hg⟩ := C.toCertificate.native_event
  refine ⟨good,hm,hs,hprob,fun ω hω ↦ ?_⟩
  let G := Classical.choice (hg ω hω).1
  refine ⟨G,(hg ω hω).2.1,(hg ω hω).2.2,?_,?_⟩
  · intro i q hq
    exact A640Standards.result_identity_19_62_3_L641 G C i hχ q hq
  · exact tracking_on_geometry C G (hs hω)
      (fun t ht ↦ ((hg ω hω).2.2 t ht).1)
      (fun t ht ↦ ((hg ω hω).2.2 t ht).2) hχ p εin εsupp u hp world
      (entering ω (hs hω)) mismatch

end
end MindFormal.A654StandardsWhole
