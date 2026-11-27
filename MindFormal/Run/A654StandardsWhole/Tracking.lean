import MindFormal.Run.CalibrationTransfer.Ordinary
import MindFormal.Tools.A640Standards.Tracking

set_option linter.style.header false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {ω : Ω}

/-- Tracking on any realization of the coefficient-derived event. This
adapter lets several consumers use its geometry without paying for a
second event or assuming the enclosure it is meant to prove. -/
theorem tracking_on_geometry
    (C : OrdinaryCertificateData (E := E) a H) (G : NativeGeometry E a H ω)
    (hω : ω ∈ C.stream)
    (hbox : ∀ t ≤ H, InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω))
    (hnoise : ∀ t ≤ H, ∀ c,
      |CountableScopeRepair.CompleteProjection.coordinateInnovation E a c t ω| < C.allowance c)
    {χ : ℝ} (hχ : 0 < χ) (p : Fin (N a) → ℝ → ℝ)
    (εin εsupp u : Fin (N a) → ℝ)
    (hp : ∀ i, AbsolutelyContinuousOnInterval (p i) 0 H)
    (world : ∀ i, ∀ᵐ t ∂volume, t ∈ Icc (0 : ℝ) H → |deriv (p i) t| ≤ u i)
    (entering : ∀ i, |activity E.observed a 0 ω i / χ - p i 0| ≤ εin i)
    (mismatch : ∀ t ≤ H, ∀ s : MindState (Fin (N a)) (n a) (V a) (Λ a), PhysicalMindState s →
      InCertificateBox C.X C.W C.v C.R s → ∀ input ∈ C.inputs t, 0 ≤ input →
      ∀ q : Fin (N a) → ℝ, (∀ j, q j ∈ ({0,1} : Set ℝ)) → ∀ i,
      |normalizedTarget (E.observed.member a).activity.σ (E.observed.member a).activity.g
        (assembledInputs (E.observed.member a).drift input q s) i/χ-p i t| ≤ εsupp i) :
    ∀ i, |likelihood E.observed a χ H ω i-p i H| ≤
      Real.exp (-(E.observed.member a).activity.ν*H)*εin i+
      (1-Real.exp (-(E.observed.member a).activity.ν*H))*
        (εsupp i+u i/(E.observed.member a).activity.ν)+
      4*C.allowance (.inr (.inl i))/χ := by
  intro i
  let c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) := .inr (.inl i)
  let T := fun s : ℝ ↦ target E.observed a s.toNNReal ω i
  have he (s : HorizonTime (H : ℝ)) : writer E a ω s.val.toNNReal c =
      (E.observed.member a).activity.ν*(T s-nativeCoordinate E a H ω c s) := rfl
  have hx := (G.dynamics c).linearize T he
  have hT := (G.dynamics c).target_integrable (E.observed.member a).activity.ν_pos.ne' T he
  rw [C.activity_lower i,C.activity_upper i] at hx
  have hb := A640Standards.MovingTarget.ordinary_tracking
    (εin := εin i) (εsupp := εsupp i) (u := u i)
    (E.observed.member a).activity.ν_pos hχ H.coe_nonneg (C.allowance_pos c).le
    (nativeCoordinate E a H ω c) (G.noise c) T (p i) hx hT
    (fun s ↦ (assembledTarget_bounds (E.observed.member a).drift
      (E.observed.input s.toNNReal ω a) (E.observed.rawMode s.toNNReal ω a)
      (E.observed.path a s.toNNReal ω) i).1) (hp i)
    (by simpa [nativeCoordinate,c,activity,mindActivity] using entering i)
    (Filter.Eventually.of_forall (fun s hmem ↦ by
      have ht := Real.toNNReal_le_iff_le_coe.mpr hmem.2
      have hh := mismatch s.toNNReal ht (E.observed.path a s.toNNReal ω)
        (G.physical s.toNNReal) (hbox s.toNNReal ht) (E.observed.input s.toNNReal ω a)
        (C.input_envelope ω hω s.toNNReal ht) (E.observed.input_nonnegative s.toNNReal ω a)
        (E.observed.rawMode s.toNNReal ω a) (E.observed.rawMode_binary s.toNNReal ω a) i
      simpa only [T,target,support,Real.coe_toNNReal _ hmem.1] using hh)) (world i)
    (by
      intro t
      rw [G.noise_zero,G.noise_actual,sub_zero]
      exact (hnoise t.val.toNNReal (Real.toNNReal_le_iff_le_coe.mpr t.property.2) c).le)
  simpa only [nativeCoordinate,c,ContinuousMap.coe_mk,Real.toNNReal_coe,
    likelihood,activity,mindActivity] using hb

end
end MindFormal.A654StandardsWhole
