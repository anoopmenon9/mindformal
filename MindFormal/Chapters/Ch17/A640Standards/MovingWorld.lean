import MindFormal.Chapters.Ch17.A640Standards.NativeEvents
import MindFormal.Tools.A640Standards.Tracking
import MindFormal.Tools.A640Standards.NormalHistory
import MindFormal.Run.GivenCompleteHistory.Projection
import MindFormal.Chapters.Ch17.A640Standards.Stationary

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- All-coordinate stopped bounds construct the event; the mismatch is
checked on the whole physical box, every focus mode and allowed return.
Neither a successful read nor a noise event is an input. -/
@[clause "19.62" 3]
theorem result_tracking_19_62_3_L641 [Finite J]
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
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ C.stream ∧
      1-C.toCertificate.errorProbability ≤ μ.real good ∧ ∀ ω ∈ good,
      (H : WithTop ℝ≥0) < C.toCertificate.stop ω ∧
      (∀ t ≤ H, InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) ∧
      ∀ i, |likelihood E.observed a χ H ω i-p i H| ≤
        Real.exp (-(E.observed.member a).activity.ν*H)*εin i+
        (1-Real.exp (-(E.observed.member a).activity.ν*H))*
          (εsupp i+u i/(E.observed.member a).activity.ν)+
        4*C.allowance (.inr (.inl i))/χ := by
  let : Fintype J := Fintype.ofFinite J
  obtain ⟨good,hm,hs,hpGood,hg⟩ := C.toCertificate.native_event
  refine ⟨good,hm,hs,hpGood,fun ω hω ↦ ?_⟩
  let G := Classical.choice (hg ω hω).1
  have hbox := fun t ht ↦ ((hg ω hω).2.2 t ht).1
  refine ⟨(hg ω hω).2.1,hbox,fun i ↦ ?_⟩
  let c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) := .inr (.inl i)
  let T := fun s : ℝ ↦ target E.observed a s.toNNReal ω i
  have he (s : HorizonTime (H : ℝ)) : writer E a ω s.val.toNNReal c =
      (E.observed.member a).activity.ν*(T s-nativeCoordinate E a H ω c s) := rfl
  have hx := (G.dynamics c).linearize T he
  have hT := (G.dynamics c).target_integrable (E.observed.member a).activity.ν_pos.ne' T he
  rw [C.activity_lower i,C.activity_upper i] at hx
  have hb := MovingTarget.ordinary_tracking (εin := εin i) (εsupp := εsupp i) (u := u i)
    (E.observed.member a).activity.ν_pos hχ
    H.coe_nonneg (C.allowance_pos c).le (nativeCoordinate E a H ω c) (G.noise c) T
    (p i) hx hT (fun s ↦ (assembledTarget_bounds (E.observed.member a).drift
      (E.observed.input s.toNNReal ω a) (E.observed.rawMode s.toNNReal ω a)
      (E.observed.path a s.toNNReal ω) i).1) (hp i)
    (by simpa [nativeCoordinate,c,activity,mindActivity] using entering ω (hs hω) i)
    (Filter.Eventually.of_forall (fun s hmem ↦ by
      have ht := Real.toNNReal_le_iff_le_coe.mpr hmem.2
      have hh := mismatch s.toNNReal ht (E.observed.path a s.toNNReal ω)
        (G.physical s.toNNReal) (hbox s.toNNReal ht) (E.observed.input s.toNNReal ω a)
        (C.input_envelope ω (hs hω) s.toNNReal ht)
        (E.observed.input_nonnegative s.toNNReal ω a)
        (E.observed.rawMode s.toNNReal ω a) (E.observed.rawMode_binary s.toNNReal ω a) i
      simpa only [T,target,support,Real.coe_toNNReal _ hmem.1] using hh)) (world i) (by
      intro t
      rw [G.noise_zero,G.noise_actual,sub_zero]
      exact (((hg ω hω).2.2 t.val.toNNReal
        (Real.toNNReal_le_iff_le_coe.mpr t.property.2)).2 c).le)
  simpa only [nativeCoordinate,c,ContinuousMap.coe_mk,Real.toNNReal_coe,
    likelihood,activity,mindActivity] using hb

/-- SM2.2, before pricing the noise: the final filtered term contains
the original innovation and actual floor, including target jumps. -/
@[clause "19.62" 3]
theorem result_identity_19_62_3_L641 {ω : Ω}
    (G : NativeGeometry E a H ω) (C : OrdinaryCertificateData (E := E) a H)
    (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ) (p : ℝ → ℝ)
    (hp : IntervalIntegrable p volume 0 H) :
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
      MovingTarget.filtered (E.observed.member a).activity.ν H p+
      MovingTarget.filtered (E.observed.member a).activity.ν H cumulative/χ := by
  dsimp only
  let c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) := .inr (.inl i)
  let T := fun s : ℝ ↦ target E.observed a s.toNNReal ω i
  have he (s : HorizonTime (H : ℝ)) : writer E a ω s.val.toNNReal c =
      (E.observed.member a).activity.ν*(T s-nativeCoordinate E a H ω c s) := rfl
  let hx := (G.dynamics c).linearize (ν := (E.observed.member a).activity.ν) T he
  have hT := (G.dynamics c).target_integrable (E.observed.member a).activity.ν_pos.ne' T he
  have hh := MovingTarget.normal_identity (E.observed.member a).activity.ν_pos hχ.ne'
    H.coe_nonneg _ _ T p _ _ hx (C.activity_upper i) hT hp
  simpa only [T,hx,G.noise_zero,sub_zero,nativeCoordinate,c,ContinuousMap.coe_mk,
    Real.toNNReal_coe,Real.toNNReal_zero,likelihood,activity,mindActivity] using hh

end
end MindFormal.A640Standards
