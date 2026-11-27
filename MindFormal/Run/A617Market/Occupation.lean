import MindFormal.Run.A595Trade.CompleteIto
import MindFormal.Tools.ConditionalMomentClosure
import MindFormal.Tools.StationaryWriterRows.Moments

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Occupation on a complete native encounter, with a possibly random,
unbounded finite duration. Actual innovation means are retained. A zero
mean may be used only after its martingale/unstopping justification. -/
namespace MindFormal.A617Market
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld ItoFiltration
open CountableScopeRepair.CompleteProjection
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def durationMean (τ : Ω → ℝ≥0) : ℝ := ∫ ω, (τ ω : ℝ) ∂μ

def occupation (τ : Ω → ℝ≥0) (f : ℝ≥0 → Ω → ℝ) : ℝ :=
  (∫ ω, ∫ s in Ioc 0 (τ ω), f s ω ∂timeMeasure ∂μ)/durationMean (μ := μ) τ

def pushRate (τ : Ω → ℝ≥0) (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) : ℝ :=
  (∫ ω, E.observed.push a (τ ω) ω c ∂μ)/durationMean (μ := μ) τ

def innovationRate (τ : Ω → ℝ≥0) (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) : ℝ :=
  (∫ ω, coordinateInnovation E a c (τ ω) ω ∂μ)/durationMean (μ := μ) τ

structure StationaryCoordinate (τ : Ω → ℝ≥0) (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) : Prop where
  initial : Integrable (fun ω ↦ E.observed.path a 0 ω c) μ
  drift : Integrable (fun ω ↦ ∫ s in Ioc 0 (τ ω), writer E a s ω c ∂timeMeasure) μ
  push : Integrable (fun ω ↦ E.observed.push a (τ ω) ω c) μ
  innovation : Integrable (fun ω ↦ coordinateInnovation E a c (τ ω) ω) μ
  law : IdentDistrib (fun ω ↦ E.observed.path a (τ ω) ω c)
    (fun ω ↦ E.observed.path a 0 ω c) μ μ

structure OccupationIntegrable (τ : Ω → ℝ≥0) (f : ℝ≥0 → Ω → ℝ) : Prop where
  time : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ f s ω) (Ioc 0 (τ ω)) timeMeasure
  outer : Integrable (fun ω ↦ ∫ s in Ioc 0 (τ ω), f s ω ∂timeMeasure) μ

omit [IsProbabilityMeasure μ] in
theorem occupation_sub (τ : Ω → ℝ≥0) (f g : ℝ≥0 → Ω → ℝ)
    (hf : OccupationIntegrable (μ := μ) τ f) (hg : OccupationIntegrable (μ := μ) τ g) :
    occupation (μ := μ) τ (fun s ω ↦ f s ω-g s ω)=
      occupation (μ := μ) τ f-occupation (μ := μ) τ g := by
  unfold occupation
  have he : (fun ω ↦ ∫ s in Ioc 0 (τ ω), f s ω-g s ω ∂timeMeasure)=ᵐ[μ]
      fun ω ↦ (∫ s in Ioc 0 (τ ω), f s ω ∂timeMeasure)-
        (∫ s in Ioc 0 (τ ω), g s ω ∂timeMeasure) := by
    filter_upwards [hf.time,hg.time] with ω hf hg
    exact integral_sub hf hg
  rw [integral_congr_ae he,integral_sub hf.outer hg.outer,sub_div]

omit [IsProbabilityMeasure μ] in
theorem occupation_const_mul (τ : Ω → ℝ≥0) (f : ℝ≥0 → Ω → ℝ) (c : ℝ) :
    occupation (μ := μ) τ (fun s ω ↦ c*f s ω)=c*occupation (μ := μ) τ f := by
  simp only [occupation,integral_const_mul]
  ring

omit [Countable J] in
/-- No equality of drift means is a hypothesis. Equal laws refer to the
actual complete encounter's incoming and outgoing coordinate. -/
theorem occupation_balance (τ : Ω → ℝ≥0) (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (h0 : Integrable (fun ω ↦ E.observed.path a 0 ω c) μ)
    (hd : Integrable (fun ω ↦ ∫ s in Ioc 0 (τ ω), writer E a s ω c ∂timeMeasure) μ)
    (hp : Integrable (fun ω ↦ E.observed.push a (τ ω) ω c) μ)
    (hi : Integrable (fun ω ↦ coordinateInnovation E a c (τ ω) ω) μ)
    (stationary : IdentDistrib (fun ω ↦ E.observed.path a (τ ω) ω c)
      (fun ω ↦ E.observed.path a 0 ω c) μ μ) :
    occupation (μ := μ) τ (fun s ω ↦ writer E a s ω c)+pushRate E τ a c+
      innovationRate E τ a c=0 := by
  have he : (fun ω ↦ E.observed.path a (τ ω) ω c)=ᵐ[μ]
      fun ω ↦ E.observed.path a 0 ω c+
        (∫ s in Ioc 0 (τ ω), writer E a s ω c ∂timeMeasure)+
        E.observed.push a (τ ω) ω c+coordinateInnovation E a c (τ ω) ω :=
    Filter.Eventually.of_forall fun ω ↦ by unfold coordinateInnovation; ring
  have hx := stationary.integral_eq
  have hsum := integral_add ((h0.add hd).add hp) hi
  have hsum' := integral_add (h0.add hd) hp
  have hsum'' := integral_add h0 hd
  simp only [Pi.add_apply] at hsum hsum' hsum''
  rw [integral_congr_ae he,hsum,hsum',hsum''] at hx
  have hz : (∫ ω, ∫ s in Ioc 0 (τ ω), writer E a s ω c ∂timeMeasure ∂μ)+
      (∫ ω, E.observed.push a (τ ω) ω c ∂μ)+
      (∫ ω, coordinateInnovation E a c (τ ω) ω ∂μ)=0 := by linarith
  dsimp [occupation,pushRate,innovationRate]
  rw [← add_div,← add_div,hz,zero_div]

omit [Countable J] in
/-- The centered form is a consequence of an actual innovation integral
equal to zero. Ordinary finite state moments are not a substitute for it. -/
theorem occupation_balance_centered (τ : Ω → ℝ≥0) (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (h0 : Integrable (fun ω ↦ E.observed.path a 0 ω c) μ)
    (hd : Integrable (fun ω ↦ ∫ s in Ioc 0 (τ ω), writer E a s ω c ∂timeMeasure) μ)
    (hp : Integrable (fun ω ↦ E.observed.push a (τ ω) ω c) μ)
    (hi : Integrable (fun ω ↦ coordinateInnovation E a c (τ ω) ω) μ)
    (hm : (∫ ω, coordinateInnovation E a c (τ ω) ω ∂μ)=0)
    (stationary : IdentDistrib (fun ω ↦ E.observed.path a (τ ω) ω c)
      (fun ω ↦ E.observed.path a 0 ω c) μ μ) :
    occupation (μ := μ) τ (fun s ω ↦ writer E a s ω c)+pushRate E τ a c=0 := by
  have h := occupation_balance E τ a c h0 hd hp hi stationary
  simpa only [innovationRate,hm,zero_div,add_zero] using h

omit [Countable J] in
/-- Absence of a physical boundary in this coordinate forces zero push.
This is applied to signed unbounded relation/value and D4 coordinates. -/
theorem push_absent (a : A) (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (hl : (E.normal.range a).lower c=none) (hu : (E.normal.range a).upper c=none) :
    ∀ᵐ ω ∂μ, ∀ t, E.observed.push a t ω c=0 := by
  filter_upwards [E.normal.lower_absent,E.normal.upper_absent,E.normal.net] with ω hl' hu' hn t
  rw [hn a t]
  simp only [Pi.sub_apply,hl' a c hl t,hu' a c hu t,sub_self]

omit [Countable J] in
theorem pushRate_absent (τ : Ω → ℝ≥0) (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (hl : (E.normal.range a).lower c=none) (hu : (E.normal.range a).upper c=none) :
    pushRate E τ a c=0 := by
  unfold pushRate
  have h := push_absent E a c hl hu
  rw [show (∫ ω, E.observed.push a (τ ω) ω c ∂μ)=0 from
    (integral_congr_ae (h.mono fun ω hω ↦ hω (τ ω))).trans (integral_zero _ _),zero_div]

omit [Countable J] in
theorem pushRate_nonnegative (τ : Ω → ℝ≥0) (hτ : 0 < durationMean (μ := μ) τ)
    (a : A) (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (hu : (E.normal.range a).upper c=none) : 0 ≤ pushRate E τ a c := by
  apply div_nonneg _ hτ.le
  apply integral_nonneg_of_ae
  filter_upwards [E.normal.lower_monotone,E.normal.zero,E.normal.upper_absent,E.normal.net]
    with ω hl hz hu' hn
  rw [hn a (τ ω)]
  simp only [Pi.sub_apply,hu' a c hu (τ ω),sub_zero]
  have h := hl a c (show 0 ≤ τ ω from bot_le)
  simpa only [hz a |>.1,Pi.zero_apply] using h

theorem trace_innovation_zero (a : A) (i : Fin (N a)) (l : Λ a) :
    ∀ᵐ ω ∂μ, ∀ t, coordinateInnovation E a (.inr (.inr (.inr (i,l)))) t ω=0 := by
  classical
  let c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) := .inr (.inr (.inr (i,l)))
  let b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ := fun d ↦ if d=c then 1 else 0
  have hzero (H : ℝ≥0) : ∀ᵐ ω ∂μ, ∀ t ≤ H, coordinateInnovation E a c t ω=0 := by
    have hz := CountableScopeRepair.OriginalWindows.path_zero_of_loading (fun k ↦ window E a b H k)
      (window_covers E a b H) (Filter.Eventually.of_forall fun ω ↦
        Filter.Eventually.of_forall fun t ↦ fun j ↦ by
          simpa [loading,b,c] using (E.admitted a).trace_noise_zero
            (E.observed.path a t ω,E.observed.input t ω a,E.observed.rawMode t ω a) i l j)
    simpa [innovation,b,c] using hz
  filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ hzero (k : ℝ≥0)] with ω hω t
  obtain ⟨k,hk⟩ := exists_nat_ge t
  exact hω k t hk

def activityTarget (a : A) (i : Fin (N a)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  let d := (E.observed.member a).drift
  normalizedTarget d.activity.σ d.activity.g
    (assembledInputs d (E.observed.input t ω a) (E.observed.rawMode t ω a)
      (E.observed.path a t ω)) i

omit [Countable J] in
theorem activity_occupation (τ : Ω → ℝ≥0) (a : A) (i : Fin (N a))
    (h : StationaryCoordinate E τ a (.inr (.inl i)))
    (hT : OccupationIntegrable (μ := μ) τ (activityTarget E a i))
    (hx : OccupationIntegrable (μ := μ) τ (fun t ω ↦ mindActivity (E.observed.path a t ω) i)) :
    (E.observed.member a).drift.activity.ν*
      (occupation (μ := μ) τ (activityTarget E a i)-
        occupation (μ := μ) τ (fun t ω ↦ mindActivity (E.observed.path a t ω) i))+
      pushRate E τ a (.inr (.inl i))+innovationRate E τ a (.inr (.inl i))=0 := by
  have hb := occupation_balance E τ a (.inr (.inl i)) h.initial h.drift h.push h.innovation h.law
  change occupation (μ := μ) τ (fun t ω ↦
    (E.observed.member a).drift.activity.ν*(activityTarget E a i t ω-
      mindActivity (E.observed.path a t ω) i))+_+_=0 at hb
  rw [occupation_const_mul,occupation_sub τ _ _ hT hx] at hb
  exact hb

theorem trace_occupation (τ : Ω → ℝ≥0) (a : A) (i : Fin (N a)) (l : Λ a)
    (h : StationaryCoordinate E τ a (.inr (.inr (.inr (i,l)))))
    (hx : OccupationIntegrable (μ := μ) τ (fun t ω ↦ mindActivity (E.observed.path a t ω) i))
    (hr : OccupationIntegrable (μ := μ) τ (fun t ω ↦ mindTrace (E.observed.path a t ω) i l)) :
    occupation (μ := μ) τ (fun t ω ↦ mindActivity (E.observed.path a t ω) i)=
      occupation (μ := μ) τ (fun t ω ↦ mindTrace (E.observed.path a t ω) i l) := by
  have hb := occupation_balance E τ a (.inr (.inr (.inr (i,l))))
    h.initial h.drift h.push h.innovation h.law
  have hp : pushRate E τ a (.inr (.inr (.inr (i,l))))=0 := by
    unfold pushRate
    rw [show (∫ ω, E.observed.push a (τ ω) ω (.inr (.inr (.inr (i,l)))) ∂μ)=0 from
      (integral_congr_ae (E.normal.trace_zero.mono fun ω hω ↦ hω a (τ ω) i l)).trans
        (integral_zero _ _),zero_div]
  have hi : innovationRate E τ a (.inr (.inr (.inr (i,l))))=0 := by
    unfold innovationRate
    rw [show (∫ ω, coordinateInnovation E a (.inr (.inr (.inr (i,l)))) (τ ω) ω ∂μ)=0 from
      (integral_congr_ae ((trace_innovation_zero E a i l).mono fun ω hω ↦ hω (τ ω))).trans
        (integral_zero _ _),zero_div]
  rw [hp,hi,add_zero,add_zero] at hb
  change occupation (μ := μ) τ (fun t ω ↦ (E.observed.member a).rate l*
    (mindActivity (E.observed.path a t ω) i-mindTrace (E.observed.path a t ω) i l))=0 at hb
  rw [occupation_const_mul,occupation_sub τ _ _ hx hr] at hb
  exact sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left ((E.admitted a).rate_positive l).ne')

end
end MindFormal.A617Market
