import MindTag
import MindFormal.Run.A640SharedReports.Functional

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open scoped NNReal BigOperators
variable {Ω A J:Type*} [mΩ:MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n:A→ℕ} {V Λ:A→Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ:Measure Ω} [IsProbabilityMeasure μ] {ℱ:Filtration ℝ≥0 mΩ}
  {B:J→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  {E:CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB} {a:A} {H:ℝ≥0}

/-- RM1.3. P: the complete ordinary native continuation. H: precisely the
physical zero activity floors and absent upper faces. Steps: none. C: the
exact accumulated-support/original-innovation reflected functional, all
ports and all times on one full-measure event. Its running supremum is
minimal; no W/v cap, artificial boundary or selected winner is introduced. -/
@[clause "19.27" 6]
theorem result_19_27_6_L642
    (hlo:∀ i,(E.normal.range a).lower (.inr (.inl i))=some 0)
    (hup:∀ i,(E.normal.range a).upper (.inr (.inl i))=none) :
    ∀ᵐ ω ∂μ,∀ i,∃ ξ:C(HorizonTime (H:ℝ),ℝ),
      (∀ t,ξ t=CountableScopeRepair.CompleteProjection.coordinateInnovation E a
        (.inr (.inl i)) t.val.toNNReal ω) ∧
      ∃ hT:IntervalIntegrable (fun s ↦ target E.observed a s.toNNReal ω i) volume 0 H,
        nativeCoordinate E a H ω (.inr (.inl i))=
          ReflectedOU.decay (E.observed.member a).activity.ν
            (floorReflection (ReflectedOU.lift H.coe_nonneg (E.observed.member a).activity.ν
              (supportDriver H.coe_nonneg (E.observed.member a).activity.ν
                (mindActivity (E.observed.path a 0 ω) i)
                (fun s ↦ target E.observed a s.toNNReal ω i) hT ξ))) := native_activity_functional hlo hup

/-- RM1.4. P: the full moving native experiment, all complete row bounds and
all original innovations. H: primitive support rectangles (piecewise is a
special case), integrability, entering state and strict box closure. Steps:
none. C: the joint all-time exponential corridor with the full original
union bill. Inputs, modes, traces, preparation and returns stay in C. -/
@[clause "19.27" 8]
theorem result_19_27_8_L642 (C:OrdinaryCertificateData (E:=E) a H)
    (lo hi:ℝ→Fin (N a)→ℝ) (startLo startHi:Fin (N a)→ℝ)
    (hlo:∀ s i,0 ≤ lo s i) (hstart0:∀ i,0 ≤ startLo i)
    (hstart:∀ ω∈C.stream,∀ i,startLo i ≤ mindActivity (E.observed.path a 0 ω) i ∧
      mindActivity (E.observed.path a 0 ω) i ≤ startHi i)
    (hbound:∀ ω∈C.stream,
      (∀ t ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) →
      ∀ t:HorizonTime (H:ℝ),∀ i,lo t i ≤ support E.observed a t.val.toNNReal ω i ∧
        support E.observed a t.val.toNNReal ω i ≤ hi t i)
    (hLi:∀ i,IntervalIntegrable (fun s ↦ targetLo (E.observed.member a).activity.σ
      (E.observed.member a).activity.g (lo s) (hi s) i) volume 0 H)
    (hUi:∀ i,IntervalIntegrable (fun s ↦ targetHi (E.observed.member a).activity.σ
      (E.observed.member a).activity.g (lo s) (hi s) i) volume 0 H) :
    ∃ good:Set Ω,MeasurableSet good ∧ good⊆C.stream ∧
      1-C.toCertificate.errorProbability ≤ μ.real good ∧
      ∀ ω∈good,(∀ t ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) ∧
      ∀ t:HorizonTime (H:ℝ),∀ i,
        max (expConv (E.observed.member a).activity.ν (startLo i)
          (fun s ↦ targetLo (E.observed.member a).activity.σ
            (E.observed.member a).activity.g (lo s) (hi s) i) t-
          4*C.allowance (.inr (.inl i))) 0 ≤
          mindActivity (E.observed.path a t.val.toNNReal ω) i ∧
        mindActivity (E.observed.path a t.val.toNNReal ω) i ≤
          expConv (E.observed.member a).activity.ν (startHi i)
            (fun s ↦ targetHi (E.observed.member a).activity.σ
              (E.observed.member a).activity.g (lo s) (hi s) i) t+
            4*C.allowance (.inr (.inl i)) := native_rectangle_enclosure C lo hi startLo startHi hlo hstart0 hstart hbound hLi hUi

/-- RM1.4 exact monotone rectangle: own extrema pair with every rival's
opposite extrema. The positive-part corner and positive floor are retained. -/
@[clause "19.27" 7]
theorem result_19_27_7_L642 {C:Type*} [Fintype C] (z lo hi:C→ℝ) {σ g:ℝ}
    (hσ:0<σ) (hlo:∀ i,0 ≤ lo i) (hz:∀ i,lo i ≤ z i ∧ z i ≤ hi i) (i:C) :
    targetLo σ g lo hi i ≤ normalizedTarget σ g z i ∧
      normalizedTarget σ g z i ≤ targetHi σ g lo hi i := target_rectangle z lo hi hσ hlo hz i

end
end MindFormal.A640SharedReports
