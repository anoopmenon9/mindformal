import MindFormal.Run.CountableScopeRepair.CompleteVariation
import MindFormal.Run.A695LearningValue.Innovation
import MindFormal.Run.A674GeneralNoise.Geometry
import MindFormal.Tools.ConditionalMomentClosure
import MindFormal.Run.A617Market.WriterRows
import MindFormal.Tools.A695LearningValue.Moments

set_option linter.style.header false
set_option linter.unusedFintypeInType false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableScopeRepair
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

omit [Fintype J] in
/-- The actual full native mean increment. The original innovation mean
is retained; neither stationarity nor localization silently centers it. -/
theorem native_mean_increment (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (H : ℝ≥0)
    (h0 : Integrable (fun ω ↦ E.observed.path a 0 ω c) μ)
    (hd : Integrable (fun z : Ω × ℝ≥0 ↦ CompleteProjection.writer E a z.2 z.1 c)
      (μ.prod (timeMeasure.restrict (Ioc 0 H))))
    (hp : Integrable (fun ω ↦ E.observed.push a H ω c) μ)
    (hm : Integrable (CompleteProjection.coordinateInnovation E a c H) μ) :
    (∫ ω, E.observed.path a H ω c ∂μ) =
      (∫ ω, E.observed.path a 0 ω c ∂μ) +
      (∫ t in Ioc 0 H, ∫ ω, CompleteProjection.writer E a t ω c ∂μ ∂timeMeasure) +
      (∫ ω, E.observed.push a H ω c ∂μ) +
      ∫ ω, CompleteProjection.coordinateInnovation E a c H ω ∂μ := by
  have hi : Integrable (fun ω ↦
      ∫ t in Ioc 0 H, CompleteProjection.writer E a t ω c ∂timeMeasure) μ :=
    hd.integral_prod_left
  have he : (fun ω ↦ E.observed.path a H ω c) = fun ω ↦
      E.observed.path a 0 ω c +
      (∫ t in Ioc 0 H, CompleteProjection.writer E a t ω c ∂timeMeasure) +
      E.observed.push a H ω c + CompleteProjection.coordinateInnovation E a c H ω := by
    funext ω
    unfold CompleteProjection.coordinateInnovation
    ring
  rw [he]
  calc
    _ = (∫ ω, E.observed.path a 0 ω c +
        (∫ t in Ioc 0 H, CompleteProjection.writer E a t ω c ∂timeMeasure) +
        E.observed.push a H ω c ∂μ) +
        ∫ ω, CompleteProjection.coordinateInnovation E a c H ω ∂μ :=
      integral_add ((h0.add hi).add hp) hm
    _ = ((∫ ω, E.observed.path a 0 ω c +
        (∫ t in Ioc 0 H, CompleteProjection.writer E a t ω c ∂timeMeasure) ∂μ) +
        ∫ ω, E.observed.push a H ω c ∂μ) +
        ∫ ω, CompleteProjection.coordinateInnovation E a c H ω ∂μ :=
      congrArg (fun x : ℝ ↦ x + ∫ ω,
        CompleteProjection.coordinateInnovation E a c H ω ∂μ)
        (integral_add (h0.add hi) hp)
    _ = _ := by
      rw [integral_add h0 hi, integral_integral_swap hd]

omit [Fintype J] in
/-- A true martingale hypothesis on the *original* native innovation
justifies centering. Its start is derived from the normal push's start. -/
theorem native_innovation_mean_zero (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (hm : Martingale (CompleteProjection.coordinateInnovation E a c) ℱ μ)
    (H : ℝ≥0) :
    (∫ ω, CompleteProjection.coordinateInnovation E a c H ω ∂μ) = 0 := by
  have hz : CompleteProjection.coordinateInnovation E a c 0 =ᵐ[μ] fun _ ↦ 0 := by
    filter_upwards [E.normal.zero, E.normal.net] with ω h0 hn
    simp [CompleteProjection.coordinateInnovation, hn a 0, (h0 a).1, (h0 a).2]
  calc
    _ = ∫ ω, μ[CompleteProjection.coordinateInnovation E a c H | ℱ 0] ω ∂μ :=
      (integral_condExp (ℱ.le 0)).symm
    _ = ∫ ω, (0 : ℝ) ∂μ :=
      integral_congr_ae ((hm.condExp_ae_eq (show (0 : ℝ≥0) ≤ H from bot_le)).trans hz)
    _ = 0 := by simp

omit [Fintype J] in
/-- Stationarity is supplied as equality of the full coordinate and
full writer laws. This consequence of an invariant augmented law preserves
all state/input correlations; no product-of-means closure is imposed. -/
theorem native_stationary_balance_centered (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (h0 : Integrable (fun ω ↦ E.observed.path a 0 ω c) μ)
    (hd : Integrable (fun z : Ω × ℝ≥0 ↦ CompleteProjection.writer E a z.2 z.1 c)
      (μ.prod (timeMeasure.restrict (Ioc 0 1))))
    (hp : Integrable (fun ω ↦ E.observed.push a 1 ω c) μ)
    (hm : Integrable (CompleteProjection.coordinateInnovation E a c 1) μ)
    (hz : (∫ ω, CompleteProjection.coordinateInnovation E a c 1 ω ∂μ) = 0)
    (hs : IdentDistrib (fun ω ↦ E.observed.path a 1 ω c)
      (fun ω ↦ E.observed.path a 0 ω c) μ μ)
    (hw : ∀ t ∈ Ioc (0 : ℝ≥0) 1,
      IdentDistrib (fun ω ↦ CompleteProjection.writer E a t ω c)
        (fun ω ↦ CompleteProjection.writer E a 0 ω c) μ μ) :
    (∫ ω, CompleteProjection.writer E a 0 ω c ∂μ) +
      (∫ ω, E.observed.push a 1 ω c ∂μ) = 0 := by
  have he := native_mean_increment E a c 1 h0 hd hp hm
  rw [hz, add_zero] at he
  have htime :
      (∫ t in Ioc (0 : ℝ≥0) 1,
        ∫ ω, CompleteProjection.writer E a t ω c ∂μ ∂timeMeasure) =
      ∫ ω, CompleteProjection.writer E a 0 ω c ∂μ := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht ↦ (hw t ht).integral_eq)]
    simp [measureReal_def, MathFin.ItoIntegralL2.timeMeasure_Ioc]
  rw [htime, hs.integral_eq] at he
  linarith

/-- Moment and stationarity conditions on a supplied native run. Every
field is an integrability, true-martingale or equal-law premise; none is
a vanishing-write conclusion or a closed equation for the mean bank. -/
structure StationaryConditions (a : A) : Prop where
  initial : ∀ c, Integrable (fun ω ↦ E.observed.path a 0 ω c) μ
  writer : ∀ c, Integrable (fun ω ↦ CompleteProjection.writer E a 0 ω c) μ
  time : ∀ c, Integrable (fun z : Ω × ℝ≥0 ↦ CompleteProjection.writer E a z.2 z.1 c)
    (μ.prod (timeMeasure.restrict (Ioc 0 1)))
  push : ∀ c, Integrable (fun ω ↦ E.observed.push a 1 ω c) μ
  state_law : ∀ c, IdentDistrib (fun ω ↦ E.observed.path a 1 ω c)
    (fun ω ↦ E.observed.path a 0 ω c) μ μ
  writer_law : ∀ t ∈ Ioc (0 : ℝ≥0) 1, ∀ c,
    IdentDistrib (fun ω ↦ CompleteProjection.writer E a t ω c)
      (fun ω ↦ CompleteProjection.writer E a 0 ω c) μ μ

/-- The printed true-martingale hypothesis, independently of stationarity. -/
structure StationaryMoments (a : A) : Prop extends StationaryConditions E a where
  innovation : ∀ c, Martingale (CompleteProjection.coordinateInnovation E a c) ℱ μ

/-- Internal data after the original-integral centering proof. Tagged
consumers obtain this from true martingales, global original L2 rows or C1. -/
structure StationaryCentered (a : A) : Prop extends StationaryConditions E a where
  centered : ∀ c, Integrable (CompleteProjection.coordinateInnovation E a c 1) μ ∧
    (∫ ω, CompleteProjection.coordinateInnovation E a c 1 ω ∂μ) = 0

omit [Fintype J] in
theorem StationaryMoments.centered (a : A) (h : StationaryMoments E a) :
    StationaryCentered E a :=
  { h.toStationaryConditions with
    centered := fun c ↦ ⟨(h.innovation c).integrable 1,
      native_innovation_mean_zero E a c (h.innovation c) 1⟩ }

/-- A genuine global predictable L2 row, rather than a terminal moment
bound on a local martingale, supplies the stationary centering step. -/
theorem centered_of_originalL2 (a : A) (h : StationaryConditions E a)
    (rows : ∀ c, A672Repairs.OriginalL2 (ℱ := ℱ) (μ := μ) 1
      (A672Repairs.coordinateLoading E a c)) : StationaryCentered E a :=
  { h with centered := fun c ↦ (A672Repairs.coordinate_originalL2 E a 1 c (rows c)).2.2 }

/-- Only II and III require a true-martingale assumption here. C1 centers
the actual I innovation by bounded-row UI, and D4 has zero noise row. -/
theorem centered_of_writer_martingales (a : A) (h : StationaryConditions E a)
    (hW : ∀ i j, Martingale
      (CompleteProjection.coordinateInnovation E a (.inl (i, j))) ℱ μ)
    (hv : ∀ i b v, Martingale
      (CompleteProjection.coordinateInnovation E a (.inr (.inr (.inl (i, b, v))))) ℱ μ) :
    StationaryCentered E a := by
  refine { h with centered := ?_ }
  rintro (⟨i,j⟩ | i | ⟨i,b,v⟩ | ⟨i,l⟩)
  · exact ⟨(hW i j).integrable 1,
      native_innovation_mean_zero E a _ (hW i j) 1⟩
  · exact native_activity_innovation_centered E a i 1
  · exact ⟨(hv i b v).integrable 1,
      native_innovation_mean_zero E a _ (hv i b v) 1⟩
  · exact native_trace_innovation_centered E a i l 1

omit [Fintype J] in
theorem stationary_moments_balance (a : A) (h : StationaryCentered E a)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) :
    (∫ ω, CompleteProjection.writer E a 0 ω c ∂μ) +
      (∫ ω, E.observed.push a 1 ω c ∂μ) = 0 :=
  native_stationary_balance_centered E a c (h.initial c) (h.time c) (h.push c)
    (h.centered c).1 (h.centered c).2 (h.state_law c) (fun t ht ↦ h.writer_law t ht c)

omit [Fintype J] in
theorem stationary_unpushed_balance (a : A) (h : StationaryCentered E a)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (hc : ∀ᵐ ω ∂μ, E.observed.push a 1 ω c = 0) :
    (∫ ω, CompleteProjection.writer E a 0 ω c ∂μ) = 0 := by
  have he := stationary_moments_balance E a h c
  rw [integral_congr_ae hc, integral_zero, add_zero] at he
  exact he

omit [Fintype J] in
/-- Both full writers balance under the supplied stationary law. The
value rate is removed only as a positive constant, while gain and every
state/input factor remain *inside* their actual expectations. -/
theorem stationary_writers (floor : A674GeneralNoise.FloorOnly E) (a : A)
    (h : StationaryCentered E a) :
    (∀ i j, (∫ ω, CompleteProjection.writer E a 0 ω (.inl (i, j)) ∂μ) = 0) ∧
    (∀ i b v, (∫ ω,
      (E.observed.member a).drift.presence (mindTrace (E.observed.path a 0 ω) i) *
      (E.observed.member a).drift.response
        (assembledResidual (E.observed.member a).drift (E.observed.input 0 ω a)
          (E.observed.path a 0 ω) v) b ∂μ) = 0) := by
  have hf := A674GeneralNoise.floor_only_push E floor
  refine ⟨fun i j ↦ stationary_unpushed_balance E a h _
    (hf.mono fun ω hω ↦ (hω a 1).1 i j), ?_⟩
  intro i b v
  have he := stationary_unpushed_balance E a h (.inr (.inr (.inl (i, b, v))))
    (hf.mono fun ω hω ↦ (hω a 1).2.1 i b v)
  change (∫ ω,
    (E.observed.member a).drift.presence (mindTrace (E.observed.path a 0 ω) i) *
    (E.observed.member a).drift.η b *
    (E.observed.member a).drift.response
      (assembledResidual (E.observed.member a).drift (E.observed.input 0 ω a)
        (E.observed.path a 0 ω) v) b ∂μ) = 0 at he
  have he' : (E.observed.member a).drift.η b * (∫ ω,
      (E.observed.member a).drift.presence (mindTrace (E.observed.path a 0 ω) i) *
      (E.observed.member a).drift.response
        (assembledResidual (E.observed.member a).drift (E.observed.input 0 ω a)
          (E.observed.path a 0 ω) v) b ∂μ) = 0 := by
    rw [← integral_const_mul]
    convert he using 1
    congr 1
    funext ω
    ring
  exact (mul_eq_zero.mp he').resolve_left ((E.admitted a).learning_positive b).ne'

def nativeTarget (a : A) (i : Fin (N a)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  let d := (E.observed.member a).drift
  normalizedTarget d.activity.σ d.activity.g
    (assembledInputs d (E.observed.input t ω a) (E.observed.rawMode t ω a)
      (E.observed.path a t ω)) i

omit [Fintype J] in
theorem stationary_target_integrable (a : A) (h : StationaryCentered E a)
    (i : Fin (N a)) : Integrable (nativeTarget E a i 0) μ := by
  have hnu := (E.observed.member a).activity.ν_pos.ne'
  apply (((h.writer (.inr (.inl i))).const_mul
    ((E.observed.member a).activity.ν)⁻¹).add (h.initial (.inr (.inl i)))).congr
  filter_upwards [] with ω
  change ((E.observed.member a).activity.ν)⁻¹ *
    ((E.observed.member a).activity.ν *
      (nativeTarget E a i 0 ω - mindActivity (E.observed.path a 0 ω) i)) +
      mindActivity (E.observed.path a 0 ω) i = _
  field_simp
  ring

omit [Fintype J] in
theorem stationary_activity (floor : A674GeneralNoise.FloorOnly E) (a : A)
    (h : StationaryCentered E a) (i : Fin (N a)) :
    (E.observed.member a).activity.ν *
      ((∫ ω, nativeTarget E a i 0 ω ∂μ) -
        ∫ ω, mindActivity (E.observed.path a 0 ω) i ∂μ) +
      (∫ ω, E.normal.lower a 1 ω (.inr (.inl i)) ∂μ) = 0 := by
  have he := stationary_moments_balance E a h (.inr (.inl i))
  have hp : (fun ω ↦ E.observed.push a 1 ω (.inr (.inl i))) =ᵐ[μ]
      fun ω ↦ E.normal.lower a 1 ω (.inr (.inl i)) :=
    (A674GeneralNoise.floor_only_push E floor).mono fun ω hω ↦ (hω a 1).2.2.2 i
  change (∫ ω, (E.observed.member a).activity.ν *
    (nativeTarget E a i 0 ω - mindActivity (E.observed.path a 0 ω) i) ∂μ) + _ = 0 at he
  rw [integral_const_mul] at he
  simp only [mindActivity] at he ⊢
  rw [integral_sub (stationary_target_integrable E a h i)
    (h.initial (.inr (.inl i))), integral_congr_ae hp] at he
  exact he

omit [Fintype J] in
theorem stationary_trace (floor : A674GeneralNoise.FloorOnly E) (a : A)
    (h : StationaryCentered E a) (i : Fin (N a)) (l : Λ a) :
    (∫ ω, mindTrace (E.observed.path a 0 ω) i l ∂μ) =
      ∫ ω, mindActivity (E.observed.path a 0 ω) i ∂μ := by
  have he := stationary_unpushed_balance E a h (.inr (.inr (.inr (i,l))))
    ((A674GeneralNoise.floor_only_push E floor).mono fun ω hω ↦ (hω a 1).2.2.1 i l)
  change (∫ ω, (E.observed.member a).rate l *
    (mindActivity (E.observed.path a 0 ω) i - mindTrace (E.observed.path a 0 ω) i l) ∂μ) = 0 at he
  rw [integral_const_mul] at he
  simp only [mindActivity, mindTrace] at he ⊢
  rw [integral_sub (h.initial (.inr (.inl i)))
    (h.initial (.inr (.inr (.inr (i,l)))))] at he
  have hzero := (mul_eq_zero.mp he).resolve_left ((E.admitted a).rate_positive l).ne'
  linarith

omit [Fintype J] in
theorem stationary_floor_nonnegative (a : A) (i : Fin (N a)) :
    0 ≤ ∫ ω, E.normal.lower a 1 ω (.inr (.inl i)) ∂μ := by
  apply integral_nonneg_of_ae
  filter_upwards [E.normal.lower_monotone, E.normal.zero] with ω hm hz
  have he := hm a (.inr (.inl i)) (show (0 : ℝ≥0) ≤ 1 by norm_num)
  simpa only [(hz a).1, Pi.zero_apply] using he

omit [Fintype J] in
/-- Entrywise form of the whole gain-weighted matrix covariance correction.
Only integrability of the displayed factors and products is used. -/
theorem stationary_covariance (floor : A674GeneralNoise.FloorOnly E) (a : A)
    (h : StationaryCentered E a) (i j : Fin (N a))
    (hb : Integrable (A617Market.rowForce E a i j 0) μ)
    (hA : ∀ k, Integrable (A617Market.rowMatrix E a i j k 0) μ)
    (hAW : ∀ k, Integrable (fun ω ↦ A617Market.rowMatrix E a i j k 0 ω *
      mindRelation (E.observed.path a 0 ω) i k) μ) :
    (∑ k, (∫ ω, A617Market.rowMatrix E a i j k 0 ω ∂μ) *
      ∫ ω, mindRelation (E.observed.path a 0 ω) i k ∂μ) =
    (∫ ω, A617Market.rowForce E a i j 0 ω ∂μ) -
      ∑ k, ∫ ω,
        (A617Market.rowMatrix E a i j k 0 ω -
          ∫ z, A617Market.rowMatrix E a i j k 0 z ∂μ) *
        (mindRelation (E.observed.path a 0 ω) i k -
          ∫ z, mindRelation (E.observed.path a 0 z) i k ∂μ) ∂μ := by
  have he := (stationary_writers E floor a h).1 i j
  simp_rw [A617Market.full_row_writer] at he
  have hs : Integrable (fun ω ↦ ∑ k, A617Market.rowMatrix E a i j k 0 ω *
      mindRelation (E.observed.path a 0 ω) i k) μ :=
    integrable_finsetSum _ fun k _ ↦ hAW k
  rw [integral_sub hb hs, integral_finsetSum _ (fun k _ ↦ hAW k)] at he
  have hc (k : Fin (N a)) := integral_mul_centered (A617Market.rowMatrix E a i j k 0)
    (fun ω ↦ mindRelation (E.observed.path a 0 ω) i k) (hA k)
    (h.initial (.inl (i,k))) (hAW k)
  simp_rw [hc] at he
  rw [Finset.sum_add_distrib] at he
  linarith

omit [Fintype J] in
theorem stationary_matrix (floor : A674GeneralNoise.FloorOnly E) (a : A)
    (h : StationaryCentered E a) (i j : Fin (N a))
    (hb : Integrable (A617Market.rowForce E a i j 0) μ)
    (hAW : ∀ k, Integrable (fun ω ↦ A617Market.rowMatrix E a i j k 0 ω *
      mindRelation (E.observed.path a 0 ω) i k) μ) :
    (∫ ω, ∑ k, A617Market.rowMatrix E a i j k 0 ω *
      mindRelation (E.observed.path a 0 ω) i k ∂μ) =
      ∫ ω, A617Market.rowForce E a i j 0 ω ∂μ := by
  have he := (stationary_writers E floor a h).1 i j
  simp_rw [A617Market.full_row_writer] at he
  have hs : Integrable (fun ω ↦ ∑ k, A617Market.rowMatrix E a i j k 0 ω *
      mindRelation (E.observed.path a 0 ω) i k) μ :=
    integrable_finsetSum _ fun k _ ↦ hAW k
  rw [integral_sub hb hs] at he
  linarith

/-- The complete necessary stationary balances, including the full matrix
covariance and the actual floor's nonnegative mean rate. -/
structure WholeMindBalance (a : A) : Prop where
  activity : ∀ i, (E.observed.member a).activity.ν *
    ((∫ ω, nativeTarget E a i 0 ω ∂μ) -
      ∫ ω, mindActivity (E.observed.path a 0 ω) i ∂μ) +
      (∫ ω, E.normal.lower a 1 ω (.inr (.inl i)) ∂μ) = 0
  floor_nonnegative : ∀ i, 0 ≤ ∫ ω, E.normal.lower a 1 ω (.inr (.inl i)) ∂μ
  trace : ∀ i l, (∫ ω, mindTrace (E.observed.path a 0 ω) i l ∂μ) =
    ∫ ω, mindActivity (E.observed.path a 0 ω) i ∂μ
  relation : ∀ i j, (∫ ω, CompleteProjection.writer E a 0 ω (.inl (i, j)) ∂μ) = 0
  matrix : ∀ i j, (∫ ω, ∑ k, A617Market.rowMatrix E a i j k 0 ω *
    mindRelation (E.observed.path a 0 ω) i k ∂μ) =
      ∫ ω, A617Market.rowForce E a i j 0 ω ∂μ
  value : ∀ i b v, (∫ ω,
    (E.observed.member a).drift.presence (mindTrace (E.observed.path a 0 ω) i) *
    (E.observed.member a).drift.response
      (assembledResidual (E.observed.member a).drift (E.observed.input 0 ω a)
        (E.observed.path a 0 ω) v) b ∂μ) = 0
  covariance : ∀ i j,
    (∑ k, (∫ ω, A617Market.rowMatrix E a i j k 0 ω ∂μ) *
      ∫ ω, mindRelation (E.observed.path a 0 ω) i k ∂μ) =
    (∫ ω, A617Market.rowForce E a i j 0 ω ∂μ) -
      ∑ k, ∫ ω,
        (A617Market.rowMatrix E a i j k 0 ω -
          ∫ z, A617Market.rowMatrix E a i j k 0 z ∂μ) *
        (mindRelation (E.observed.path a 0 ω) i k -
          ∫ z, mindRelation (E.observed.path a 0 z) i k ∂μ) ∂μ

omit [Fintype J] in
theorem whole_mind_balance (floor : A674GeneralNoise.FloorOnly E) (a : A)
    (h : StationaryCentered E a)
    (hb : ∀ i j, Integrable (A617Market.rowForce E a i j 0) μ)
    (hA : ∀ i j k, Integrable (A617Market.rowMatrix E a i j k 0) μ)
    (hAW : ∀ i j k, Integrable (fun ω ↦ A617Market.rowMatrix E a i j k 0 ω *
      mindRelation (E.observed.path a 0 ω) i k) μ) : WholeMindBalance E a where
  activity := stationary_activity E floor a h
  floor_nonnegative := stationary_floor_nonnegative E a
  trace := stationary_trace E floor a h
  relation := (stationary_writers E floor a h).1
  matrix i j := stationary_matrix E floor a h i j (hb i j) (hAW i j)
  value := (stationary_writers E floor a h).2
  covariance i j := stationary_covariance E floor a h i j (hb i j) (hA i j) (hAW i j)

end
end MindFormal.A695LearningValue
