import MindFormal.Run.A641Practice.WriterCovariance

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A666Repairs
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableScopeRepair.CompleteProjection A617Market A641Practice
open scoped NNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Only the integral at the stated horizon is used. Integrability is
in StationaryCoordinate; no assertion about other innovation times. -/
theorem horizon_innovation_rate (H : ℝ≥0) (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (hz : (∫ ω, coordinateInnovation E a c H ω ∂μ)=0) :
    innovationRate E (fun _ ↦ H) a c=0 := by
  rw [innovationRate,hz,zero_div]

theorem horizon_covariance (H : ℝ≥0) (a : A) (i j : Fin (N a))
    (hp : PhysicalRange E) (hs : StationaryCoordinate E (fun _ ↦ H) a (.inl (i,j)))
    (hg : 0 < occupation (μ:=μ) (fun _ ↦ H) (completeGain E a))
    (hz : (∫ ω, coordinateInnovation E a (.inl (i,j)) H ω ∂μ)=0) :
    occupation (μ:=μ) (fun _ ↦ H) (completeBracket E a i j)=
      -occupationCovariance (μ:=μ) (fun _ ↦ H) (completeGain E a) (completeBracket E a i j)/
        occupation (μ:=μ) (fun _ ↦ H) (completeGain E a) := by
  have hb := relation_covariance E (fun _ ↦ H) a i j hp hs hg
  simpa only [horizon_innovation_rate E H a (.inl (i,j)) hz,add_zero] using hb

/-- Centered full II, all III kinds/horizons, D4 and the sole physical
activity regulator. Means are time occupation, not encounter sampling. -/
def CenteredBalances (H : ℝ≥0) : Prop :=
  (∀ a i j, occupation (μ:=μ) (fun _ ↦ H)
    (fun t ω ↦ completeGain E a t ω*completeBracket E a i j t ω)=0) ∧
  (∀ a i b v, occupation (μ:=μ) (fun _ ↦ H) (completeLesson E a i b v)=0) ∧
  (∀ a i l, occupation (μ:=μ) (fun _ ↦ H) (fun t ω ↦ mindActivity (E.observed.path a t ω) i)=
    occupation (μ:=μ) (fun _ ↦ H) (fun t ω ↦ mindTrace (E.observed.path a t ω) i l)) ∧
  (∀ a i, (E.observed.member a).drift.activity.ν*
    (occupation (μ:=μ) (fun _ ↦ H) (activityTarget E a i)-
      occupation (μ:=μ) (fun _ ↦ H) (fun t ω ↦ mindActivity (E.observed.path a t ω) i))+
      (∫ ω, E.observed.push a H ω (.inr (.inl i)) ∂μ)/(H:ℝ)=0) ∧
  (∀ a i, 0 ≤ (∫ ω, E.observed.push a H ω (.inr (.inl i)) ∂μ)/(H:ℝ))

theorem centered_balances [Finite J] (H : ℝ≥0) (hH : 0 < H) (hp : PhysicalRange E)
    (hs : ∀ a c, StationaryCoordinate E (fun _ ↦ H) a c)
    (hz : ∀ a c, (∫ ω, coordinateInnovation E a c H ω ∂μ)=0)
    (hx : ∀ a i, OccupationIntegrable (μ:=μ) (fun _ ↦ H)
      (fun t ω ↦ mindActivity (E.observed.path a t ω) i))
    (hr : ∀ a i l, OccupationIntegrable (μ:=μ) (fun _ ↦ H)
      (fun t ω ↦ mindTrace (E.observed.path a t ω) i l))
    (hT : ∀ a i, OccupationIntegrable (μ:=μ) (fun _ ↦ H) (activityTarget E a i)) :
    CenteredBalances E H := by
  have hb := complete_balances E (fun _ ↦ H) hp hs hx hr hT
  have hmass : durationMean (μ:=μ) (fun _ : Ω ↦ H)=(H:ℝ) := by
    simp [durationMean]
  have hH' : 0 < (H:ℝ) := hH
  refine ⟨?_,?_,hb.2.2.1,?_,?_⟩
  · intro a i j
    simpa only [horizon_innovation_rate E H a _ (hz a _),add_zero] using hb.1 a i j
  · intro a i b v
    have hh := hb.2.1 a i b v
    rw [horizon_innovation_rate E H a _ (hz a _),add_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left ((E.admitted a).learning_positive b).ne'
  · intro a i
    have hh := hb.2.2.2 a i
    simpa only [horizon_innovation_rate E H a _ (hz a _),add_zero,pushRate,hmass] using hh
  · intro a i
    have hh := pushRate_nonnegative E (fun _ ↦ H) (hmass.symm ▸ hH') a
      (.inr (.inl i)) (hp a _).2
    simpa only [pushRate,hmass] using hh

end
end MindFormal.A666Repairs
