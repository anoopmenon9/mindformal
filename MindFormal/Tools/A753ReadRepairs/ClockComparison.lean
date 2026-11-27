import MindFormal.Tools.A699Shared.MovingQuorum
import MindFormal.Tools.A699Shared.QuorumIntegralLimit
import MindFormal.Tools.A617Settling.FreeActivity
import MindFormal.Tools.BrownianReflectionPrinciple
import MindFormal.Tools.A753ReadRepairs.ReflectionInf

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! The reflected moving-target comparison read on a deterministic clock: its driver is
`𝒢(s) = x0 + 𝒜(s) + Z(V(s))` for a standard Brownian motion `Z` and a continuous clock `V` with a
positive lower slope. The comparison reaching a level weakly and strictly are the same event up to
a null set; on the dyadic grid its survival is the Gaussian integral of independent increments of
variances `V(z_ℓ) - V(z_{ℓ-1})`, and these converge to the continuous survival. -/
namespace MindFormal.A753ReadRepairs
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open MindFormal.A699Shared MindFormal.ReflectedOU
open scoped NNReal ENNReal

/-- A deterministic clock on `[0, H]`: continuous, zero at zero, with a positive lower slope. -/
structure ClockData (H : ℝ≥0) where
  V : ℝ → ℝ
  cont : ContinuousOn V (Icc 0 H)
  zero : V 0 = 0
  κ : ℝ
  κ_pos : 0 < κ
  slope : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ H → κ * (b - a) ≤ V b - V a

namespace ClockData
variable {H : ℝ≥0} (K : ClockData H)

theorem nonneg {s : ℝ} (hs : s ∈ Icc (0 : ℝ) H) : 0 ≤ K.V s := by
  have h := K.slope 0 s le_rfl hs.1 hs.2
  rw [K.zero, sub_zero] at h
  nlinarith [K.κ_pos, hs.1]

theorem strict {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ H) : K.V a < K.V b := by
  have h := K.slope a b ha hab.le hb
  nlinarith [K.κ_pos]

theorem mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) : K.V a ≤ K.V b := by
  have h := K.slope a b ha hab hb
  nlinarith [K.κ_pos]

/-- The clock on the horizon, as nonnegative times. -/
def map : C(HorizonTime (H : ℝ), ℝ≥0) :=
  ⟨fun s ↦ (K.V s).toNNReal,
    continuous_real_toNNReal.comp (K.cont.comp_continuous continuous_subtype_val fun s ↦ s.2)⟩

theorem map_coe (s : HorizonTime (H : ℝ)) : (K.map s : ℝ) = K.V s :=
  Real.coe_toNNReal _ (K.nonneg s.2)

theorem map_mono {s t : HorizonTime (H : ℝ)} (hst : s ≤ t) : K.map s ≤ K.map t := by
  rw [← NNReal.coe_le_coe, map_coe, map_coe]
  exact K.mono s.2.1 hst t.2.2

theorem map_zero : K.map ⟨0, le_rfl, H.coe_nonneg⟩ = 0 := by
  apply NNReal.coe_injective
  rw [map_coe, K.zero, NNReal.coe_zero]

end ClockData

/-- The horizon-clamped time. -/
def clampT (H : ℝ≥0) (t : ℝ≥0) : HorizonTime (H : ℝ) :=
  ⟨min (t : ℝ) H, le_min t.coe_nonneg H.coe_nonneg, min_le_right _ _⟩

theorem clampT_continuous (H : ℝ≥0) : Continuous (clampT H) :=
  Continuous.subtype_mk (by fun_prop) _

theorem clampT_mono (H : ℝ≥0) : Monotone (clampT H) := fun s t h ↦ by
  change min (s : ℝ) (H : ℝ) ≤ min (t : ℝ) H
  exact min_le_min_right _ (by exact_mod_cast h)

variable {Ω : Type*}

/-- The clock-read driver `𝒢(s) = x0 + 𝒜(s) + Z(V(s))` on the horizon. -/
def clockG {H : ℝ≥0} (ν : ℝ≥0) (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 H) (x0 : ℝ)
    (K : ClockData H) (Z : ℝ≥0 → Ω → ℝ) (hZc : ∀ ω, Continuous fun v ↦ Z v ω) (ω : Ω) :
    C(HorizonTime (H : ℝ), ℝ) :=
  A617Judgment.weightedTarget H.coe_nonneg ν x0 c hc +
    ⟨fun s ↦ Z (K.map s) ω, (hZc ω).comp K.map.continuous⟩

/-- The clock-read driver without its start, globally on the time axis, held after `H`. -/
def clockW {H : ℝ≥0} (ν : ℝ≥0) (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 H) (x0 : ℝ)
    (K : ClockData H) (Z : ℝ≥0 → Ω → ℝ) (hZc : ∀ ω, Continuous fun v ↦ Z v ω) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  clockG ν c hc x0 K Z hZc ω (clampT H t) - x0

theorem clockW_continuous {H : ℝ≥0} (ν : ℝ≥0) (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 H)
    (x0 : ℝ) (K : ClockData H) (Z : ℝ≥0 → Ω → ℝ) (hZc : ∀ ω, Continuous fun v ↦ Z v ω) (ω : Ω) :
    Continuous fun t ↦ clockW ν c hc x0 K Z hZc t ω :=
  ((clockG ν c hc x0 K Z hZc ω).continuous.comp (clampT_continuous H)).sub continuous_const

/-- The clock-read comparison, globally on the time axis and held after `H`. -/
def clockX {H : ℝ≥0} (ν : ℝ≥0) (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 H) (x0 : ℝ)
    (K : ClockData H) (Z : ℝ≥0 → Ω → ℝ) (hZc : ∀ ω, Continuous fun v ↦ Z v ω) (t : ℝ≥0)
    (ω : Ω) (_ : Unit) : ℝ :=
  Real.exp (-(ν : ℝ) * min (t : ℝ) H) *
    globalMoving H 0 (fun _ ↦ 0) intervalIntegrable_const x0
      (fun s ↦ clockW ν c hc x0 K Z hZc s ω) (clockW_continuous ν c hc x0 K Z hZc ω) (min t H)

theorem clockX_continuous {H : ℝ≥0} (ν : ℝ≥0) (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 H)
    {x0 : ℝ} (hx0 : 0 ≤ x0) (K : ClockData H) (Z : ℝ≥0 → Ω → ℝ)
    (hZc : ∀ ω, Continuous fun v ↦ Z v ω) (ω : Ω) :
    Continuous fun t ↦ clockX ν c hc x0 K Z hZc t ω := by
  apply continuous_pi
  intro _
  exact (by fun_prop : Continuous fun t : ℝ≥0 ↦ Real.exp (-(ν : ℝ) * min (t : ℝ) H)).mul
    ((globalMoving_continuous H 0 _ _ hx0 _ _).comp (continuous_id.min continuous_const))

/-- On the horizon, the comparison is the reflected clock-read driver with its integrating factor. -/
theorem clockX_eq {H : ℝ≥0} (ν : ℝ≥0) (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 H)
    {x0 : ℝ} (hx0 : 0 ≤ x0) (K : ClockData H) (Z : ℝ≥0 → Ω → ℝ)
    (hZc : ∀ ω, Continuous fun v ↦ Z v ω) (hZ0 : ∀ ω, Z 0 ω = 0) (t : ℝ≥0) (ω : Ω) :
    clockX ν c hc x0 K Z hZc t ω () =
      liftedActivity ν (clockG ν c hc x0 K Z hZc ω) (clampT H t) := by
  let w := fun s ↦ clockW ν c hc x0 K Z hZc s ω
  have hw := clockW_continuous ν c hc x0 K Z hZc ω
  have hr := restrict_globalMoving H 0 (fun _ ↦ 0) intervalIntegrable_const hx0 w hw
  have hev := congrArg (fun f : C(HorizonTime (H : ℝ), ℝ) ↦ f (clampT H t)) hr
  have hl : (restrictScalar H (globalMoving H 0 (fun _ ↦ 0) intervalIntegrable_const x0 w hw)
      (globalMoving_continuous H 0 _ _ hx0 w hw)) (clampT H t) =
      globalMoving H 0 (fun _ ↦ 0) intervalIntegrable_const x0 w hw (min t H) := by
    change globalMoving H 0 (fun _ ↦ 0) intervalIntegrable_const x0 w hw
      (min (t : ℝ) H).toNNReal = _
    congr 1
    rw [← NNReal.coe_min, Real.toNNReal_coe]
  rw [hl] at hev
  have hw0 : restrictScalar H w hw ⟨0, le_rfl, H.coe_nonneg⟩ = 0 := by
    rw [restrictScalar_zero H.coe_nonneg]
    change clockG ν c hc x0 K Z hZc ω (clampT H 0) - x0 = 0
    have h0 : clampT H 0 = ⟨0, le_rfl, H.coe_nonneg⟩ := by
      apply Subtype.ext; simp [clampT]
    rw [h0]
    simp [clockG, A617Judgment.weightedTarget_eq, K.map_zero, hZ0]
  rw [movingScalar_reflected H.coe_nonneg 0 _ intervalIntegrable_const hx0 _ hw0] at hev
  have hev' : globalMoving H 0 (fun _ ↦ 0) intervalIntegrable_const x0
      (fun s ↦ clockW ν c hc x0 K Z hZc s ω) (clockW_continuous ν c hc x0 K Z hZc ω) (min t H) =
      floorReflection (clockG ν c hc x0 K Z hZc ω) (clampT H t) := by
    refine hev.trans ?_
    simp only [NNReal.coe_zero, neg_zero, zero_mul, Real.exp_zero, one_mul]
    congr 2
    ext s
    simp only [ContinuousMap.add_apply]
    rw [A617Judgment.weightedTarget_eq]
    simp only [zero_mul, add_zero, lift, ContinuousMap.coe_mk, Real.exp_zero, one_mul,
      intervalIntegral.integral_zero, sub_zero, mul_zero]
    change x0 + (clockG ν c hc x0 K Z hZc ω (clampT H (s : ℝ).toNNReal) - x0) = _
    have hs : clampT H (s : ℝ).toNNReal = s := by
      apply Subtype.ext
      change min ((s : ℝ).toNNReal : ℝ) H = s
      rw [Real.coe_toNNReal _ s.2.1, min_eq_left s.2.2]
    rw [hs]
    ring
  unfold clockX liftedActivity
  rw [hev']
  rfl

/-- Adding a positive multiple of a strictly increasing path vanishing at zero strictly raises a
positive reflected endpoint. -/
theorem floorReflection_shift_strict {H : ℝ} (hH : 0 < H) (f g : C(HorizonTime H, ℝ))
    (hg0 : g ⟨0, le_rfl, hH.le⟩ = 0) (hgm : StrictMono g) {d : ℝ} (hd : 0 < d)
    (hf : 0 < floorReflection f ⟨H, hH.le, le_rfl⟩) :
    floorReflection f ⟨H, hH.le, le_rfl⟩ < floorReflection (f + d • g) ⟨H, hH.le, le_rfl⟩ := by
  set T : HorizonTime H := ⟨H, hH.le, le_rfl⟩
  have : Nonempty (HorizonTime H) := ⟨T⟩
  obtain ⟨w0, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty f.continuous.continuousOn
  have hmin' : ∀ s, f w0 ≤ f s := fun s ↦ hmin (mem_univ s)
  have hwT : w0 ≤ T := w0.2.2
  have hreg_f : floorRegulator f T = max (-(f w0)) 0 := by
    apply le_antisymm
    · exact floorRegulator_le f T (le_max_right _ _) fun s _ ↦ (neg_le_neg (hmin' s)).trans
        (le_max_left _ _)
    · exact floorRegulator_ge f w0 T hwT
  have hreg_fg : max (-((f + d • g) w0)) 0 ≤ floorRegulator (f + d • g) T :=
    floorRegulator_ge _ w0 T hwT
  have hgT : 0 < g T := by
    have : g ⟨0, le_rfl, hH.le⟩ < g T := hgm (show (0 : ℝ) < H from hH)
    rwa [hg0] at this
  change f T + floorRegulator f T < (f + d • g) T + floorRegulator (f + d • g) T
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul] at hreg_fg ⊢
  rw [hreg_f]
  rcases le_total 0 (f w0) with hm | hm
  · rw [max_eq_right (by linarith)]
    have : 0 ≤ floorRegulator (f + d • g) T := (le_max_right _ _).trans hreg_fg
    nlinarith
  · rw [max_eq_left (by linarith)]
    have hw0T : w0 < T := by
      rcases lt_or_eq_of_le hwT with h | h
      · exact h
      · exfalso
        have hR : floorReflection f T = 0 := by
          change f T + floorRegulator f T = 0
          rw [hreg_f, max_eq_left (by linarith), ← h]
          ring
        linarith
    have hgw := hgm hw0T
    have h1 := (le_max_left _ _).trans hreg_fg
    nlinarith

variable [mΩ : MeasurableSpace Ω]

/-- The natural filtration of `Z`, read on the clock. -/
def clockFil {H : ℝ≥0} (K : ClockData H) (Z : ℝ≥0 → Ω → ℝ) (hZm : ∀ v, Measurable (Z v)) :
    Filtration ℝ≥0 mΩ where
  seq t := Filtration.natural Z (fun v ↦ (hZm v).stronglyMeasurable) (K.map (clampT H t))
  mono' _ _ hst := (Filtration.natural Z _).mono (K.map_mono (clampT_mono H hst))
  le' _ := (Filtration.natural Z _).le _

theorem clockW_adapted {H : ℝ≥0} (ν : ℝ≥0) (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 H)
    (x0 : ℝ) (K : ClockData H) (Z : ℝ≥0 → Ω → ℝ) (hZc : ∀ ω, Continuous fun v ↦ Z v ω)
    (hZm : ∀ v, Measurable (Z v)) :
    StronglyAdapted (clockFil K Z hZm) (clockW ν c hc x0 K Z hZc) := by
  intro t
  have hz := Filtration.stronglyAdapted_natural (m := mΩ) (u := Z)
    (fun v ↦ (hZm v).stronglyMeasurable) (K.map (clampT H t))
  change StronglyMeasurable[Filtration.natural (m := mΩ) Z (fun v ↦ (hZm v).stronglyMeasurable)
    (K.map (clampT H t))]
    (fun ω ↦ (A617Judgment.weightedTarget H.coe_nonneg ν x0 c hc (clampT H t) +
      Z (K.map (clampT H t)) ω) - x0)
  exact (stronglyMeasurable_const.add hz).sub stronglyMeasurable_const

theorem clockX_adapted {H : ℝ≥0} (ν : ℝ≥0) (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 H)
    (x0 : ℝ) (K : ClockData H) (Z : ℝ≥0 → Ω → ℝ) (hZc : ∀ ω, Continuous fun v ↦ Z v ω)
    (hZm : ∀ v, Measurable (Z v)) :
    StronglyAdapted (clockFil K Z hZm) (fun t ω ↦ clockX ν c hc x0 K Z hZc t ω ()) := by
  have hY := globalMoving_adapted (clockFil K Z hZm) H 0 (fun _ ↦ 0) intervalIntegrable_const x0
    (clockW ν c hc x0 K Z hZc) (clockW_continuous ν c hc x0 K Z hZc)
    (clockW_adapted ν c hc x0 K Z hZc hZm)
  intro t
  exact stronglyMeasurable_const.mul (((hY (min t H)).mono ((clockFil K Z hZm).mono
    (min_le_left t H))))

/-- The clock read at a stopping time of the clock filtration is a stopping time of `Z`'s own
filtration. -/
theorem clock_stopping {H : ℝ≥0} (K : ClockData H) (Z : ℝ≥0 → Ω → ℝ) (hZm : ∀ v, Measurable (Z v))
    {τ : Ω → ℝ≥0} (hτH : ∀ ω, τ ω ≤ H)
    (hτ : IsStoppingTime (clockFil K Z hZm) (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    IsStoppingTime (Filtration.natural (m := mΩ) Z (fun v ↦ (hZm v).stronglyMeasurable))
      (fun ω ↦ ((K.map (clampT H (τ ω)) : ℝ≥0) : WithTop ℝ≥0)) := by
  intro v
  let TH : HorizonTime (H : ℝ) := ⟨H, H.coe_nonneg, le_rfl⟩
  by_cases hv : K.map TH ≤ v
  · have : {ω | ((K.map (clampT H (τ ω)) : ℝ≥0) : WithTop ℝ≥0) ≤ v} = univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true, WithTop.coe_le_coe]
      exact (K.map_mono (clampT H (τ ω)).2.2).trans hv
    rw [this]
    exact MeasurableSet.univ
  · push Not at hv
    have hvV : (v : ℝ) ∈ Icc (K.V 0) (K.V H) := by
      rw [K.zero]
      refine ⟨v.coe_nonneg, ?_⟩
      have := (NNReal.coe_lt_coe.mpr hv).le
      rwa [K.map_coe] at this
    obtain ⟨z, hz, hVz⟩ := intermediate_value_Icc H.coe_nonneg K.cont hvV
    have hzN : ((z.toNNReal : ℝ≥0) : ℝ) = z := Real.coe_toNNReal _ hz.1
    have hset : {ω | ((K.map (clampT H (τ ω)) : ℝ≥0) : WithTop ℝ≥0) ≤ v} =
        {ω | ((τ ω : ℝ≥0) : WithTop ℝ≥0) ≤ z.toNNReal} := by
      ext ω
      simp only [mem_ofPred_eq, WithTop.coe_le_coe]
      rw [← NNReal.coe_le_coe, K.map_coe, ← NNReal.coe_le_coe, hzN]
      change K.V (min (τ ω : ℝ) H) ≤ v ↔ (τ ω : ℝ) ≤ z
      rw [min_eq_left (by exact_mod_cast hτH ω), ← hVz]
      constructor
      · intro h
        by_contra hn
        push Not at hn
        exact absurd h (not_le.mpr (K.strict hz.1 hn (by exact_mod_cast hτH ω)))
      · intro h
        exact K.mono (τ ω).coe_nonneg h hz.2
    rw [hset]
    have hm := hτ z.toNNReal
    have hfil : clockFil K Z hZm z.toNNReal =
        Filtration.natural (m := mΩ) Z (fun v ↦ (hZm v).stronglyMeasurable) v := by
      change Filtration.natural (m := mΩ) Z (fun v ↦ (hZm v).stronglyMeasurable)
        (K.map (clampT H z.toNNReal)) = _
      congr 1
      apply NNReal.coe_injective
      rw [K.map_coe]
      change K.V (min ((z.toNNReal : ℝ≥0) : ℝ) H) = v
      rw [hzN, min_eq_left hz.2, hVz]
    rw [hfil] at hm
    exact hm

theorem weightedTarget_mono {H : ℝ≥0} (ν : ℝ≥0) (x0 : ℝ) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 H) (hcn : ∀ s ∈ Icc (0 : ℝ) H, 0 ≤ c s)
    {a b : HorizonTime (H : ℝ)} (hab : a ≤ b) :
    A617Judgment.weightedTarget H.coe_nonneg ν x0 c hc a ≤
      A617Judgment.weightedTarget H.coe_nonneg ν x0 c hc b := by
  rw [A617Judgment.weightedTarget_eq, A617Judgment.weightedTarget_eq]
  have hint (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ H) :
      IntervalIntegrable (fun s ↦ Real.exp ((ν : ℝ) * s) * c s) volume u v :=
    ((hc.mono_set (by rw [uIcc_of_le H.coe_nonneg, uIcc_of_le huv]; exact Icc_subset_Icc hu hv)).continuousOn_mul
      (by fun_prop : Continuous fun s : ℝ ↦ Real.exp ((ν : ℝ) * s)).continuousOn)
  have hs := intervalIntegral.integral_interval_sub_left (hint 0 b le_rfl b.2.1 b.2.2)
    (hint 0 a le_rfl a.2.1 a.2.2)
  have hnn : 0 ≤ ∫ s in (a : ℝ)..(b : ℝ), Real.exp ((ν : ℝ) * s) * c s :=
    intervalIntegral.integral_nonneg hab fun s hs ↦
      mul_nonneg (Real.exp_pos _).le (hcn s ⟨a.2.1.trans hs.1, hs.2.trans b.2.2⟩)
  have hν0 : (0 : ℝ) ≤ ν := ν.coe_nonneg
  nlinarith

/-- After a hit before the deadline, the clock-read comparison exceeds the level strictly at some
later time before the deadline. -/
theorem clock_strict_after {μ : Measure Ω} [IsProbabilityMeasure μ] {H : ℝ≥0} (ν : ℝ≥0)
    {c : ℝ → ℝ} (hc : IntervalIntegrable c volume 0 H) (hcn : ∀ s ∈ Icc (0 : ℝ) H, 0 ≤ c s)
    {x0 : ℝ} (hx0 : 0 ≤ x0) (K : ClockData H) {Z : ℝ≥0 → Ω → ℝ} (hZ : IsBrownianReal Z μ)
    (hZm : ∀ v, Measurable (Z v)) (hZc : ∀ ω, Continuous fun v ↦ Z v ω) (hZ0 : ∀ ω, Z 0 ω = 0)
    {α : ℝ} (hα : 0 < α) :
    ∀ᵐ ω ∂μ, quorumHit (clockX ν c hc x0 K Z hZc) (fun _ ↦ α) 1 ω < H →
      ∃ t ≤ H, ∃ s : Finset Unit, s.card = 1 ∧ ∀ i ∈ s, α < clockX ν c hc x0 K Z hZc t ω i := by
  set X := clockX ν c hc x0 K Z hZc with hXdef
  let τ := cappedQuorumHit X (fun _ ↦ α) 1 H
  have hXc := clockX_continuous ν c hc hx0 K Z hZc
  have hτ := isStoppingTime_cappedQuorumHit X (fun _ ↦ clockX_adapted ν c hc x0 K Z hZc hZm)
    hXc (fun _ ↦ α) 1 H
  have hτH : ∀ ω, τ ω ≤ H := fun ω ↦ by
    have h := coe_cappedQuorumHit X (fun _ ↦ α) 1 H ω
    exact WithTop.coe_le_coe.mp (h ▸ min_le_right _ _)
  have hσ := clock_stopping K Z hZm hτH hτ
  have hN := MindFormal.BrownianFiltration.singleton_natural hZ hZm
  filter_upwards [stopping_orthant_dominates hN hσ] with ω hω hhit
  have hτlt : τ ω < H := by
    have h := coe_cappedQuorumHit X (fun _ ↦ α) 1 H ω
    rw [min_eq_left hhit.le] at h
    exact WithTop.coe_lt_coe.mp (h ▸ hhit)
  have hq := cappedQuorumHit_contact X (fun _ ↦ α) 1 H ω (hXc ω) hhit.le
  obtain ⟨s1, hs1, hsα⟩ := (quorumCount_iff _ _ 1).mp hq
  have hαX : α ≤ X (τ ω) ω () := by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hs1
    exact hsα () (by simp [hu])
  have hτr : (clampT H (τ ω) : ℝ) = τ ω := min_eq_left (by exact_mod_cast hτH ω)
  set σ : ℝ≥0 := K.map (clampT H (τ ω)) with hσdef
  have hσr : (σ : ℝ) = K.V (τ ω) := by rw [hσdef, K.map_coe, hτr]
  let TH : HorizonTime (H : ℝ) := ⟨H, H.coe_nonneg, le_rfl⟩
  have hVH : (K.map TH : ℝ) = K.V H := K.map_coe TH
  have hσlt : σ < K.map TH := by
    rw [← NNReal.coe_lt_coe, hσr, hVH]
    exact K.strict (τ ω).coe_nonneg (by exact_mod_cast hτlt) le_rfl
  have hδ : 0 < K.map TH - σ := tsub_pos_of_lt hσlt
  let Kc : ℝ := α * ν * Real.exp (ν * H) / K.κ
  obtain ⟨t, ht0, htδ, ht⟩ := hω (fun _ ↦ 1) (fun _ ↦ Kc) (fun _ ↦ one_pos) _ hδ
  have ht' := ht ()
  simp only [one_mul] at ht'
  have htr : (t : ℝ) < K.V H - σ := by
    have := NNReal.coe_lt_coe.mpr htδ
    rwa [NNReal.coe_sub hσlt.le, hVH] at this
  have hmem : (σ : ℝ) + t ∈ Icc (K.V (τ ω)) (K.V H) :=
    ⟨by rw [← hσr]; linarith [t.coe_nonneg], by linarith⟩
  obtain ⟨z, hz, hVz⟩ := intermediate_value_Icc (show ((τ ω : ℝ≥0) : ℝ) ≤ H by exact_mod_cast hτH ω)
    (K.cont.mono (Icc_subset_Icc (τ ω).coe_nonneg le_rfl)) hmem
  have hzτ : (τ ω : ℝ) < z := by
    rcases lt_or_eq_of_le hz.1 with h | h
    · exact h
    · exfalso; rw [← h] at hVz; have := NNReal.coe_pos.mpr ht0; linarith
  have hz0 : 0 ≤ z := (τ ω).coe_nonneg.trans hz.1
  refine ⟨z.toNNReal, Real.toNNReal_le_iff_le_coe.mpr hz.2, {()}, rfl, fun i _ ↦ ?_⟩
  cases i
  rw [hXdef, clockX_eq ν c hc hx0 K Z hZc hZ0] at hαX ⊢
  set G := clockG ν c hc x0 K Z hZc ω
  have hzT : (clampT H z.toNNReal : ℝ) = z := by
    change min ((z.toNNReal : ℝ≥0) : ℝ) H = z
    rw [Real.coe_toNNReal _ hz0, min_eq_left hz.2]
  have hle : clampT H (τ ω) ≤ clampT H z.toNNReal := by
    change (clampT H (τ ω) : ℝ) ≤ clampT H z.toNNReal
    rw [hτr, hzT]; exact hzτ.le
  have hR : floorReflection G (clampT H (τ ω)) + (G (clampT H z.toNNReal) - G (clampT H (τ ω))) ≤
      floorReflection G (clampT H z.toNNReal) := by
    change G _ + floorRegulator G _ + _ ≤ G _ + floorRegulator G _
    have := floorRegulator_monotone G hle
    linarith
  have hGdiff : Z (σ + t) ω - Z σ ω ≤ G (clampT H z.toNNReal) - G (clampT H (τ ω)) := by
    have hmap : K.map (clampT H z.toNNReal) = σ + t := by
      apply NNReal.coe_injective
      rw [K.map_coe, hzT, hVz, NNReal.coe_add]
    have hw := weightedTarget_mono ν x0 c hc hcn hle
    have hG (x : HorizonTime (H : ℝ)) :
        G x = A617Judgment.weightedTarget H.coe_nonneg ν x0 c hc x + Z (K.map x) ω := rfl
    rw [hG, hG, hmap, ← hσdef]
    linarith
  have hD : Kc * t < Z (σ + t) ω - Z σ ω := ht'
  have hslope := K.slope (τ ω) z (τ ω).coe_nonneg hzτ.le hz.2
  have htV : (t : ℝ) = K.V z - K.V (τ ω) := by rw [hVz, hσr]; ring
  have hKc : Kc * t ≥ α * ν * Real.exp (ν * H) * (z - τ ω) := by
    have hκ := K.κ_pos
    have hc0 : 0 ≤ α * ν * Real.exp (ν * H) := by positivity
    change α * ν * Real.exp (ν * H) / K.κ * t ≥ _
    rw [htV]
    rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hκ]
    nlinarith
  have hexp : Real.exp (ν * z) - Real.exp (ν * τ ω) ≤ ν * Real.exp (ν * H) * (z - τ ω) := by
    have h1 := Real.add_one_le_exp ((ν : ℝ) * (τ ω) - ν * z)
    have h2 : Real.exp (ν * z) * Real.exp (ν * τ ω - ν * z) = Real.exp (ν * τ ω) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp (ν * z) ≤ Real.exp (ν * H) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.2 ν.coe_nonneg)
    have hez := Real.exp_pos ((ν : ℝ) * z)
    have hν0 : (0 : ℝ) ≤ ν := ν.coe_nonneg
    nlinarith [mul_le_mul_of_nonneg_left h1 hez.le, mul_nonneg hν0 (sub_nonneg.mpr hzτ.le)]
  unfold liftedActivity at hαX ⊢
  rw [hτr] at hαX
  rw [hzT]
  have hRτ : α * Real.exp (ν * τ ω) ≤ floorReflection G (clampT H (τ ω)) := by
    have he := Real.exp_pos ((ν : ℝ) * τ ω)
    have hm : Real.exp (-(ν : ℝ) * τ ω) * Real.exp (ν * τ ω) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc α * Real.exp (ν * τ ω)
        ≤ Real.exp (-(ν : ℝ) * τ ω) * floorReflection G (clampT H (τ ω)) * Real.exp (ν * τ ω) :=
          mul_le_mul_of_nonneg_right hαX he.le
      _ = floorReflection G (clampT H (τ ω)) * (Real.exp (-(ν : ℝ) * τ ω) * Real.exp (ν * τ ω)) := by
          ring
      _ = _ := by rw [hm, mul_one]
  have hαe := mul_le_mul_of_nonneg_left hexp hα.le
  have hfin : α * Real.exp (ν * z) < floorReflection G (clampT H z.toNNReal) := by
    linarith
  have hm : Real.exp (-(ν : ℝ) * z) * Real.exp (ν * z) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have he := Real.exp_pos (-(ν : ℝ) * z)
  have h := mul_lt_mul_of_pos_left hfin he
  calc α = Real.exp (-(ν : ℝ) * z) * (α * Real.exp (ν * z)) := by
        rw [mul_comm α, ← mul_assoc, hm, one_mul]
    _ < _ := h

/-- The comparison's endpoint has no atom at a positive level: a Brownian linear shift strictly
raises a positive reflected endpoint read on a strictly increasing clock. -/
theorem clock_endpoint_atom {μ : Measure Ω} [IsProbabilityMeasure μ] {H : ℝ≥0} (hH : 0 < H)
    (ν : ℝ≥0) {c : ℝ → ℝ} (hc : IntervalIntegrable c volume 0 H) {x0 : ℝ} (hx0 : 0 ≤ x0)
    (K : ClockData H) {Z : ℝ≥0 → Ω → ℝ} (hZ : IsBrownianReal Z μ) (hZm : ∀ v, Measurable (Z v))
    (hZc : ∀ ω, Continuous fun v ↦ Z v ω) (hZ0 : ∀ ω, Z 0 ω = 0) {α : ℝ} (hα : 0 < α) :
    μ {ω | clockX ν c hc x0 K Z hZc H ω () = α} = 0 := by
  have hN := MindFormal.BrownianFiltration.singleton_natural hZ hZm
  let TH : HorizonTime (H : ℝ) := ⟨H, H.coe_nonneg, le_rfl⟩
  let VH : ℝ≥0 := K.map TH
  let ι : C(HorizonTime (H : ℝ), Icc (0 : ℝ≥0) VH) :=
    ⟨fun s ↦ ⟨K.map s, zero_le, K.map_mono s.2.2⟩, Continuous.subtype_mk K.map.continuous _⟩
  let wT := A617Judgment.weightedTarget H.coe_nonneg ν x0 c hc
  let Φ : C(Icc (0 : ℝ≥0) VH, ℝ) → ℝ := fun p ↦ liftedActivity ν (wT + p.comp ι) TH
  have hΦ : Measurable Φ := by
    have hc1 : Continuous fun p : C(Icc (0 : ℝ≥0) VH, ℝ) ↦ wT + p.comp ι :=
      continuous_const.add (ContinuousMap.continuous_precomp ι)
    have hc2 : Continuous fun p : C(Icc (0 : ℝ≥0) VH, ℝ) ↦ floorReflection (wT + p.comp ι) TH :=
      (continuous_eval_const TH).comp
        ((A617Settling.floorReflection_continuous (H : ℝ)).comp hc1)
    exact (continuous_const.mul hc2).measurable
  let g : C(HorizonTime (H : ℝ), ℝ) := ⟨fun s ↦ (K.map s : ℝ), NNReal.continuous_coe.comp K.map.continuous⟩
  have hg0 : g ⟨0, le_rfl, H.coe_nonneg⟩ = 0 := by
    change ((K.map ⟨0, le_rfl, H.coe_nonneg⟩ : ℝ≥0) : ℝ) = 0
    rw [K.map_zero, NNReal.coe_zero]
  have hgm : StrictMono g := fun a b hab ↦ by
    change (K.map a : ℝ) < K.map b
    rw [K.map_coe, K.map_coe]
    exact K.strict a.2.1 hab b.2.2
  have hsep : ∀ p r s, r < s → Φ (p + compactLinearPath VH r) = α →
      Φ (p + compactLinearPath VH s) ≠ α := by
    intro p r s hrs hr
    have hshift : wT + (p + compactLinearPath VH s).comp ι =
        (wT + (p + compactLinearPath VH r).comp ι) + (s - r) • g := by
      ext u
      simp only [ContinuousMap.add_apply, ContinuousMap.comp_apply, ContinuousMap.smul_apply,
        compactLinearPath, ContinuousMap.coe_mk, smul_eq_mul, ι, g]
      ring
    have hpos : 0 < floorReflection (wT + (p + compactLinearPath VH r).comp ι) TH := by
      have h := hr
      change Real.exp (-(ν : ℝ) * H) * _ = α at h
      have he := Real.exp_pos (-(ν : ℝ) * H)
      by_contra hn
      push Not at hn
      nlinarith
    have hlt := floorReflection_shift_strict (show (0 : ℝ) < H from hH)
      (wT + (p + compactLinearPath VH r).comp ι) g hg0 hgm (sub_pos.mpr hrs) hpos
    change Real.exp (-(ν : ℝ) * H) * floorReflection (wT + (p + compactLinearPath VH s).comp ι) TH ≠ α
    rw [hshift]
    have he := Real.exp_pos (-(ν : ℝ) * H)
    change Real.exp (-(ν : ℝ) * H) * _ = α at hr
    have := mul_lt_mul_of_pos_left hlt he
    linarith
  have hnull := source_functional_atom_null hN VH Φ hΦ α hsep
  refine measure_mono_null (fun ω hω ↦ ?_) (measure_union_null hnull
    (ae_iff.mp (DeterministicBrownianShift.Joint.common_source_version hN)))
  by_cases hgood : ∀ (j : Unit) t, DeterministicBrownianShift.Joint.continuousSource hN j t ω = Z t ω
  · left
    change Φ _ = α
    have hp : (DeterministicBrownianShift.Joint.sourcePaths hN VH ω ()).comp ι =
        ⟨fun s ↦ Z (K.map s) ω, (hZc ω).comp K.map.continuous⟩ := by
      ext u
      exact hgood () (K.map u)
    change liftedActivity ν (wT + (DeterministicBrownianShift.Joint.sourcePaths hN VH ω ()).comp ι)
      TH = α
    rw [hp]
    have h := clockX_eq ν c hc hx0 K Z hZc hZ0 H ω
    have hcl : clampT H H = TH := Subtype.ext (min_self _)
    rw [hcl] at h
    have h' : liftedActivity ν (clockG ν c hc x0 K Z hZc ω) TH = α := h ▸ hω
    exact h'
  · right
    exact hgood

theorem clampT_coe_toNNReal {H : ℝ≥0} (t : HorizonTime (H : ℝ)) : clampT H (t : ℝ).toNNReal = t := by
  apply Subtype.ext
  change min (((t : ℝ).toNNReal : ℝ≥0) : ℝ) H = t
  rw [Real.coe_toNNReal _ t.2.1, min_eq_left t.2.2]

/-- Weak and strict passage of the clock-read comparison agree up to a null set. -/
theorem clock_closed_strict {μ : Measure Ω} [IsProbabilityMeasure μ] {H : ℝ≥0} (hH : 0 < H)
    (ν : ℝ≥0) {c : ℝ → ℝ} (hc : IntervalIntegrable c volume 0 H)
    (hcn : ∀ s ∈ Icc (0 : ℝ) H, 0 ≤ c s) {x0 : ℝ} (hx0 : 0 ≤ x0) (K : ClockData H)
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsBrownianReal Z μ) (hZm : ∀ v, Measurable (Z v))
    (hZc : ∀ ω, Continuous fun v ↦ Z v ω) (hZ0 : ∀ ω, Z 0 ω = 0) {α : ℝ} (hα : 0 < α) :
    ∀ᵐ ω ∂μ, (∃ t : HorizonTime (H : ℝ), ∃ s : Finset Unit, s.card = 1 ∧ ∀ i ∈ s,
        (fun _ : Unit ↦ α) i ≤ liftedActivity ν
          ((fun ω (_ : Unit) ↦ clockG ν c hc x0 K Z hZc ω) ω i) t) ↔
      ∃ t : HorizonTime (H : ℝ), ∃ s : Finset Unit, s.card = 1 ∧ ∀ i ∈ s,
        (fun _ : Unit ↦ α) i < liftedActivity ν
          ((fun ω (_ : Unit) ↦ clockG ν c hc x0 K Z hZc ω) ω i) t := by
  set X := clockX ν c hc x0 K Z hZc with hXdef
  have hXc := clockX_continuous ν c hc hx0 K Z hZc
  have hh := quorum_closed_strict_ae μ X hXc (fun _ ↦ α) 1 H
    (fun _ ↦ clock_endpoint_atom hH ν hc hx0 K hZ hZm hZc hZ0 hα)
    (clock_strict_after ν hc hcn hx0 K hZ hZm hZc hZ0 hα)
  filter_upwards [hh] with ω hω
  constructor
  · rintro ⟨t, s, hs, hi⟩
    have hhit : quorumHit X (fun _ ↦ α) 1 ω ≤ H :=
      (quorumHit_le_iff X (fun _ ↦ α) 1 ω (hXc ω) H).mpr
        ⟨(t : ℝ).toNNReal, Real.toNNReal_le_iff_le_coe.mpr t.2.2,
          (quorumCount_iff _ _ 1).mpr ⟨s, hs, fun i hi' ↦ by
            rw [hXdef, clockX_eq ν c hc hx0 K Z hZc hZ0, clampT_coe_toNNReal]
            exact hi i hi'⟩⟩
    obtain ⟨u, -, s', hs', hi'⟩ := hω.mp hhit
    refine ⟨clampT H u, s', hs', fun i hi ↦ ?_⟩
    have h := hi' i hi
    rw [hXdef, clockX_eq ν c hc hx0 K Z hZc hZ0] at h
    exact h
  · rintro ⟨t, s, hs, hi⟩
    exact ⟨t, s, hs, fun i hi' ↦ (hi i hi').le⟩

theorem clockG_measurable {H : ℝ≥0} (ν : ℝ≥0) (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 H)
    (x0 : ℝ) (K : ClockData H) {Z : ℝ≥0 → Ω → ℝ} (hZm : ∀ v, Measurable (Z v))
    (hZc : ∀ ω, Continuous fun v ↦ Z v ω) :
    Measurable (fun ω (_ : Unit) ↦ clockG ν c hc x0 K Z hZc ω) := by
  apply Measurable.of_eval
  intro _
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  exact measurable_const.add (hZm (K.map s))

/-- The dyadic grid survival probabilities converge to the continuous survival probability. -/
theorem clock_grid_limit {μ : Measure Ω} [IsProbabilityMeasure μ] {H : ℝ≥0} (hH : 0 < H)
    (ν : ℝ≥0) {c : ℝ → ℝ} (hc : IntervalIntegrable c volume 0 H)
    (hcn : ∀ s ∈ Icc (0 : ℝ) H, 0 ≤ c s) {x0 : ℝ} (hx0 : 0 ≤ x0) (K : ClockData H)
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsBrownianReal Z μ) (hZm : ∀ v, Measurable (Z v))
    (hZc : ∀ ω, Continuous fun v ↦ Z v ω) (hZ0 : ∀ ω, Z 0 ω = 0) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun d ↦ μ.real {ω | ¬ sampledQuorum ν (dyadicGrid H.coe_nonneg d)
        ((fun ω (_ : Unit) ↦ clockG ν c hc x0 K Z hZc ω) ω) (fun _ ↦ α) 1}) atTop
      (𝓝 (1 - μ.real {ω | ∃ t : HorizonTime (H : ℝ), ∃ s : Finset Unit, s.card = 1 ∧ ∀ i ∈ s,
        (fun _ : Unit ↦ α) i ≤ liftedActivity ν
          ((fun ω (_ : Unit) ↦ clockG ν c hc x0 K Z hZc ω) ω i) t})) :=
  sampledQuorum_survival_limit μ ν (dyadicGrid H.coe_nonneg) (dyadicGrid_monotone _)
    (dyadicGrid_dense (show (0 : ℝ) < H from hH)) _ (clockG_measurable ν c hc x0 K hZm hZc)
    (fun _ ↦ α) 1 (clock_closed_strict hH ν hc hcn hx0 K hZ hZm hZc hZ0 hα)

/-- On a finite grid starting at zero, survival is the Gaussian integral of the independent
clock increments of variances `V(z_ℓ) - V(z_{ℓ-1})`. -/
theorem clock_grid_law {μ : Measure Ω} [IsProbabilityMeasure μ] {H : ℝ≥0} (ν : ℝ≥0)
    {c : ℝ → ℝ} (hc : IntervalIntegrable c volume 0 H) (x0 : ℝ) (K : ClockData H)
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsBrownianReal Z μ) (hZc : ∀ ω, Continuous fun v ↦ Z v ω)
    (hZ0 : ∀ ω, Z 0 ω = 0) (α : ℝ) {n : ℕ} (t : Fin (n + 1) → HorizonTime (H : ℝ))
    (ht : StrictMono t) (ht0 : t 0 = ⟨0, le_rfl, H.coe_nonneg⟩) :
    μ.real {ω | ¬ sampledQuorum ν (Finset.univ.image t)
        ((fun ω (_ : Unit) ↦ clockG ν c hc x0 K Z hZc ω) ω) (fun _ ↦ α) 1} =
      ∫ z in {z : Unit → Fin n → ℝ | ¬ finiteGridQuorum ν (fun k ↦ t k)
          (fun i ↦ gridPrimitive (fun k ↦ x0 + ν * ∫ s in (0 : ℝ)..(t k : ℝ),
            Real.exp ((ν : ℝ) * s) * c s) (z i)) (fun _ ↦ α) 1},
        ∏ i : Unit, ∏ k : Fin n,
          gaussianPDFReal 0 (K.map (t k.succ) - K.map (t k.castSucc)) (z i k) := by
  let a : Fin (n + 1) → ℝ := fun k ↦ x0 + ν * ∫ s in (0 : ℝ)..(t k : ℝ),
    Real.exp ((ν : ℝ) * s) * c s
  let v : Unit → Fin n → ℝ≥0 := fun _ k ↦ K.map (t k.succ) - K.map (t k.castSucc)
  let A := {z : Unit → Fin n → ℝ | ¬ finiteGridQuorum ν (fun k ↦ t k)
    (fun i ↦ gridPrimitive a (z i)) (fun _ ↦ α) 1}
  have hA : MeasurableSet A :=
    ((finiteGridQuorum_measurable (ν : ℝ) (fun k ↦ t k) (fun _ ↦ α) 1).preimage
      (gridPrimitive_measurable (fun _ : Unit ↦ a))).compl
  have hcm : Monotone (fun l ↦ K.map (t l)) := fun _ _ h ↦ K.map_mono (ht.monotone h)
  have hv : ∀ i k, v i k ≠ 0 := fun _ k ↦ by
    apply ne_of_gt
    apply tsub_pos_iff_lt.mpr
    rw [← NNReal.coe_lt_coe, K.map_coe, K.map_coe]
    exact K.strict (t k.castSucc).2.1 (ht Fin.castSucc_lt_succ) (t k.succ).2.2
  let incr : Ω → Unit → Fin n → ℝ := fun ω _ k ↦
    Z (K.map (t k.succ)) ω - Z (K.map (t k.castSucc)) ω
  have he : {ω | ¬ sampledQuorum ν (Finset.univ.image t)
      ((fun ω (_ : Unit) ↦ clockG ν c hc x0 K Z hZc ω) ω) (fun _ ↦ α) 1} = incr ⁻¹' A := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, A, sampledQuorum_finite ν t ht.monotone]
    have hgrid : (fun (i : Unit) k ↦ clockG ν c hc x0 K Z hZc ω (t k)) =
        (fun i ↦ gridPrimitive a (incr ω i)) := by
      funext i k
      have hps := partialSum_increments (fun l ↦ Z (K.map (t l)) ω) k
      rw [ht0, K.map_zero, hZ0, sub_zero] at hps
      change A617Judgment.weightedTarget H.coe_nonneg ν x0 c hc (t k) + Z (K.map (t k)) ω =
        a k + Fin.partialSum (fun k ↦ Z (K.map (t k.succ)) ω - Z (K.map (t k.castSucc)) ω) k
      rw [hps, A617Judgment.weightedTarget_eq]
    rw [hgrid]
  rw [he]
  have hl (k : Fin n) : HasLaw (fun ω ↦ Z (K.map (t k.succ)) ω - Z (K.map (t k.castSucc)) ω)
      (gaussianReal 0 (K.map (t k.succ) - K.map (t k.castSucc))) μ := by
    have hh := hZ.hasLaw_sub (K.map (t k.succ)) (K.map (t k.castSucc))
    have hnd : nndist ((K.map (t k.succ) : ℝ≥0) : ℝ) (K.map (t k.castSucc) : ℝ) =
        K.map (t k.succ) - K.map (t k.castSucc) := by
      apply NNReal.coe_injective
      rw [coe_nndist, Real.dist_eq, abs_of_nonneg, NNReal.coe_sub]
      · exact hcm (Fin.castSucc_le_succ k)
      · exact sub_nonneg.mpr (by exact_mod_cast hcm (Fin.castSucc_le_succ k))
    convert hh using 1
    congr 1
    exact hnd.symm
  have hl1 : HasLaw (fun ω (k : Fin n) ↦ Z (K.map (t k.succ)) ω - Z (K.map (t k.castSucc)) ω)
      (Measure.pi fun k : Fin n ↦ gaussianReal 0 (K.map (t k.succ) - K.map (t k.castSucc))) μ :=
    (hZ.hasIndepIncrements n (fun l ↦ K.map (t l)) hcm).hasLaw_pi hl
  have hl2 : HasLaw incr (Measure.pi fun i : Unit ↦ Measure.pi fun k ↦ gaussianReal 0 (v i k)) μ :=
    (iIndepFun.of_subsingleton (f := fun (_ : Unit) ω (k : Fin n) ↦
      Z (K.map (t k.succ)) ω - Z (K.map (t k.castSucc)) ω)).hasLaw_pi (fun _ ↦ hl1)
  have hp := congrArg ENNReal.toReal (hl2.measure_eq hA)
  exact hp.trans (double_gaussian_probability_integral v hv A hA)

end
end MindFormal.A753ReadRepairs
