import MindFormal.Run.A630TwoRaces.Depth
import MindFormal.Chapters.Ch03.A630TwoRaces.Quiet
import MindTag
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair FiniteData
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {P : Prefix.Parameters E a H}

/-- 03.20.17. P: the full held-bank reference constructed inside a complete
finite experiment. H: the source's rest, zero-direct-drive, nonpositive-
residue and incoming-depth conditions, with the primitive transform bound;
the full original finite certificate and verified native pulse bounds.
C: the displayed finite-sum depth cost, plus the separate live pulse and
complete feedback/writer/noise allowance. Gamma is the maximum positive
initial row sum times Lpsi/sigma, including the empty pool. -/
@[clause "03.20" 17]
theorem result_03_20_17_L633 (C : FiniteData P) (D : C.RouteData) (U : PulseControl P) :
    (∀ t ∈ Icc 0 (H : ℝ), ∀ i,
      C.reference t i ≤ (1 - (E.observed.member a).activity.g) * C.routeGain ^ D.depth i *
        (1 - Real.exp (-(E.observed.member a).activity.ν * t) *
          ∑ m ∈ Finset.range (D.depth i + 1),
            ((E.observed.member a).activity.ν * t) ^ m / m.factorial)) ∧
    (∀ ω (G : CertifiedPath P ω) (t : ℝ≥0), t ≤ H →
      (t : WithTop ℝ≥0) ≤ P.endTime ω → ∀ i,
      mindActivity (E.observed.path a t ω) i ≤
        (1 - (E.observed.member a).activity.g) * C.routeGain ^ D.depth i *
          depthKernel (E.observed.member a).activity.ν (D.depth i) t +
            directPulse G.realization.path (unfocusedTarget G.realization.path) i t +
              C.Ex U.bound) := by
  have href := C.reference_depth D C.routeGain_nonneg C.routeGain_row
  refine ⟨?_, ?_⟩
  · intro t ht i
    simpa only [depthKernel, expSeries_sum] using href t ht i
  · intro ω G t ht htu i
    have he := (abs_le.mp (C.activity_estimate G U.bound.coe_nonneg
      (U.bounded ω G) t ht htu i)).2
    have hb := href t ⟨t.coe_nonneg, by exact_mod_cast ht⟩ i
    linarith

/-- 03.20.18. P: an actual sharp realization with empty entering focus
records. H: whenever the first native focus is attained and a direct target
increment stays constant through a subsequent segment. C: that increment
adds the exact one-stage exponential response. The focus guard is attained
(awareness and attention qualification); no pulse time or awareness is
assigned, and this direct contribution does not replace the depth cost or
the existing-relation feedback allowance proved separately above. -/
@[clause "03.20" 18]
theorem result_03_20_18_L633 {ω : Ω} (R : SharpRealization E a ω)
    (hr : E.observed.release a ω true = 0)
    (hrem : ∀ i, E.observed.pulseRemaining a ω i = 0)
    (F : ℝ) (j : Fin (N a)) :
    (firstSearch E.observed H ω a true hr).event = some (F, j) →
      0 ≤ E.observed.nativeGuard H ω a true F j ∧
      ∀ (i : Fin (N a)) (t d : ℝ), F ≤ t →
        (∀ s ∈ Ioo F t, R.path.target i s - unfocusedTarget R.path i s = d) →
        directPulse R.path (unfocusedTarget R.path) i t =
          d * (1 - Real.exp (-R.path.data.activity.ν * (t - F))) := by
  intro hit
  exact ⟨((firstSearch E.observed H ω a true hr).attained F j hit).2.2,
    fun i _ _ ht hc ↦ native_direct_segment R hr hrem hit i ht hc⟩

/-- 03.20.32. P/H: the complete route and finite-run conditions and the
strict zero-pulse qualification margins, together with the deterministic
native no-focus certificate. C: the same original probability event gives
the first act and absence of focus, while the live depth estimate retains
its finite-sum cost and the zero direct contribution. Every other stream,
writer, score, feedback and clearance premise is retained. -/
@[clause "03.20" 32]
theorem result_03_20_32_L633 [Finite J] (C : FiniteData P) (D : C.RouteData)
    (Q : Prefix.Noise P) {Yx Yv Lv : ℝ} (hYx : 0 ≤ Yx) (hYv : 0 ≤ Yv)
    (hY : AttentionControl P Yx Yv) (hq : C.QuietMargins Yx Yv)
    (hLv : 0 ≤ Lv) (hO : OutputValueControl P Lv) (w : Fin (N a))
    (hout : (E.observed.member a).reads.outputs w = true)
    (hdeadline : (E.observed.member a).reads.actionBar < C.lowerScore 0 Lv 0 H w)
    (hrivals : ∀ t ∈ Icc 0 (H : ℝ), ∀ j, j ≠ w →
      (E.observed.member a).reads.outputs j = true →
        C.upperScore 0 Lv 0 t j < (E.observed.member a).reads.actionBar) :
    (∃ good : Set Ω, MeasurableSet good ∧ 1 - Q.failure ≤ μ.real good ∧
      ∀ ω ∈ good, ω ∈ C.winner w ∧ Nonempty (CertifiedPath P ω) ∧
        ∀ t ≤ H, (t : WithTop ℝ≥0) ≤ P.endTime ω →
          (t : WithTop ℝ≥0) < firstQualification E.observed a true ω) ∧
    (∀ ω (_G : CertifiedPath P ω) (t : ℝ≥0), t ≤ H →
      (t : WithTop ℝ≥0) ≤ P.endTime ω → ∀ i,
        mindActivity (E.observed.path a t ω) i ≤
          (1 - (E.observed.member a).activity.g) * C.routeGain ^ D.depth i *
            depthKernel (E.observed.member a).activity.ν (D.depth i) t + C.Ex 0) := by
  refine ⟨result_03_20_21_L633 C Q hYx hYv hY hq hLv hO w hout hdeadline hrivals, ?_⟩
  intro ω G t ht htu i
  have he := (result_03_20_17_L633 C D (C.quietControl hYx hYv hY hq)).2 ω G t ht htu i
  rw [C.quiet_pulse G hYx hYv hY hq t ht htu i, add_zero] at he
  exact he

end
end MindFormal.A630TwoRaces
