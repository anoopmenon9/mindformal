import MindFormal.Tools.ContinuousLevelHit
import MindFormal.Tools.BrownianReflectionPrinciple
import Mathlib.Topology.Instances.ENNReal.Lemmas
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

/-! OC1.15's deterministic-block argument. It applies to the actual scalar OU
integral equation, retaining its restoring drift. No reflection principle is
used to identify an OU exit distribution. -/
namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- Confinement on a block bounds the Brownian forcing increment, since the
whole OU drift is bounded on the same interval. -/
theorem forcing_bound {ν d L σ : ℝ} (hν : 0 ≤ ν)
    (X B : ℝ≥0 → ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    (confined : ∀ u ≤ t, |X u| ≤ L)
    (equation : X t-X s = (∫ u in (s:ℝ)..(t:ℝ), ν*(d-X u.toNNReal)) + σ*(B t-B s)) :
    |σ*(B t-B s)| ≤ 2*L + ν*(|d|+L)*((t:ℝ)-s) := by
  have hd : |∫ u in (s:ℝ)..(t:ℝ), ν*(d-X u.toNNReal)| ≤ ν*(|d|+L)*((t:ℝ)-s) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s:ℝ)) (b := (t:ℝ))
      (f := fun u ↦ ν*(d-X u.toNNReal)) (C := ν*(|d|+L)) (fun u hu ↦ ?_)
    · simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (show (s:ℝ) ≤ t from hst))] using h
    · rw [uIoc_of_le (show (s:ℝ) ≤ t from hst)] at hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hν]
      apply mul_le_mul_of_nonneg_left _ hν
      have huT : u.toNNReal ≤ t := by
        simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hu.2
      exact (abs_sub _ _).trans (add_le_add le_rfl (confined _ huT))
  have hx : |X t-X s| ≤ 2*L :=
    (abs_sub _ _).trans (by linarith [confined t le_rfl, confined s hst])
  have he : σ*(B t-B s) = (X t-X s)-(∫ u in (s:ℝ)..(t:ℝ), ν*(d-X u.toNNReal)) := by linarith
  rw [he]
  exact (abs_sub _ _).trans (add_le_add hx hd)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- A deterministic Brownian increment is independent of every event already
known at the block start. This is the source's conditional argument, with no
independent reset of X. -/
theorem block_independence (hB : BrownianFiltration μ ℱ B) (j : J)
    (s h : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) (S : Set ℝ)
    (hS : MeasurableSet S) :
    μ.real (A ∩ {ω | B j (s+h) ω-B j s ω ∈ S}) =
      μ.real A * (gaussianReal 0 h).real S := by
  have hi := (hB.future_independent s).indepSet_of_measurableSet hA
    (s := A) (t := {ω | B j (s+h) ω-B j s ω ∈ S})
    (show MeasurableSet[MeasurableSpace.comap
      (fun ω ↦ fun p : J × ℝ≥0 ↦ B p.1 (s+p.2) ω-B p.1 s ω) inferInstance]
      {ω | B j (s+h) ω-B j s ω ∈ S} from
        ⟨{v : J × ℝ≥0 → ℝ | v (j,h) ∈ S}, hS.preimage (measurable_pi_apply _), rfl⟩)
  have hl := (hB.brownian j).hasLaw_sub (s+h) s
  have hl' : HasLaw (B j (s+h)-B j s) (gaussianReal 0 h) μ := by
    convert hl using 1 ; simp [NNReal.coe_add, Real.nndist_eq]
  have hm := congrArg ENNReal.toReal hi.measure_inter_eq_mul
  rw [ENNReal.toReal_mul] at hm
  change μ.real _ = μ.real A * μ.real {ω | B j (s+h) ω-B j s ω ∈ S} at hm
  exact hm.trans (congrArg (μ.real A * ·) (by
    convert hl'.measureReal_eq hS using 1 <;> rfl))

/-- The finite-block OU nonexit bound. The only process assumption is its
verified integral equation. The adapted continuous process need not restart. -/
theorem finite_exit_bound (hB : BrownianFiltration μ ℱ B) (j : J)
    (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    (hc : ∀ ω, Continuous fun t ↦ X t ω)
    {ν d L σ : ℝ} (hν : 0 ≤ ν) (h : ℝ≥0)
    (equation : ∀ ω s t, s ≤ t → X t ω-X s ω =
      (∫ u in (s:ℝ)..(t:ℝ), ν*(d-X u.toNNReal ω)) + σ*(B j t ω-B j s ω)) (n : ℕ) :
    μ.real {ω | ((n:ℝ≥0)*h : ℝ≥0) < levelHit (fun t ω ↦ |X t ω|) L ω} ≤
      ((gaussianReal 0 h).real {z | |σ*z| ≤ 2*L+ν*(|d|+L)*h})^n := by
  let τ := levelHit (fun t ω ↦ |X t ω|) L
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_levelHit
    (fun t ↦ continuous_abs.comp_stronglyMeasurable (hX t)) (fun ω ↦ (hc ω).abs) L
  let R := 2*L+ν*(|d|+L)*h
  let S : Set ℝ := {z | |σ*z| ≤ R}
  have hS : MeasurableSet S := by exact measurableSet_le (by fun_prop) measurable_const
  let q := (gaussianReal 0 h).real S
  change μ.real {ω | ((n:ℝ≥0)*h : ℝ≥0) < τ ω} ≤ q^n
  induction n with
  | zero => simp
  | succ n ih =>
    let s : ℝ≥0 := n*h
    have hs : (n+1:ℝ≥0)*h = s+h := by dsimp [s]; ring
    have incl : {ω | (s+h:ℝ≥0) < τ ω} ⊆
        {ω | (s:ℝ≥0) < τ ω} ∩ {ω | B j (s+h) ω-B j s ω ∈ S} := by
      intro ω hω
      have confined : ∀ u ≤ s+h, |X u ω| < L := by
        intro u hu
        by_contra! bad
        have ht := (levelHit_le_iff (X := fun t ω ↦ |X t ω|) (ω := ω) (hc ω).abs L (s+h)).mpr ⟨u,hu,bad⟩
        exact not_le_of_gt hω ht
      refine ⟨lt_of_le_of_lt (show (s:WithTop ℝ≥0) ≤ (s+h:ℝ≥0) from
        WithTop.coe_le_coe.mpr (le_add_of_nonneg_right (show (0:ℝ≥0) ≤ h from zero_le))) hω, ?_⟩
      have bound := forcing_bound hν (fun u ↦ X u ω) (fun u ↦ B j u ω)
        (le_add_of_nonneg_right (show (0:ℝ≥0) ≤ h from zero_le)) (fun u hu ↦ (confined u hu).le)
        (equation ω s (s+h) (le_add_of_nonneg_right (show (0:ℝ≥0) ≤ h from zero_le)))
      simpa [S,R] using bound
    have hp := (measureReal_mono incl).trans_eq
      (block_independence hB j s h {ω | (s:ℝ≥0) < τ ω} (hτ.measurableSet_gt s) S hS)
    rw [Nat.cast_add, Nat.cast_one, hs]
    exact hp.trans (by simpa only [pow_succ] using
      mul_le_mul_of_nonneg_right ih (show 0 ≤ q from measureReal_nonneg))

/-- Every finite forcing window misses positive Gaussian mass. Nonzero noise
and a positive block duration are used here, where strictness is required. -/
theorem block_probability_lt_one {h : ℝ≥0} (hh : 0 < h) {σ : ℝ}
    (hσ : σ ≠ 0) (R : ℝ) :
    (gaussianReal 0 h).real {z | |σ*z| ≤ R} < 1 := by
  let S : Set ℝ := {z | |σ*z| ≤ R}
  have hS : IsClosed S := isClosed_le (by fun_prop) continuous_const
  let : (gaussianReal 0 h).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 hh.ne').isOpenPosMeasure
  have hnon : Sᶜ.Nonempty := by
    refine ⟨(|R|+1)/σ, ?_⟩
    change ¬ |σ*((|R|+1)/σ)| ≤ R
    rw [mul_div_cancel₀ _ hσ, abs_of_pos (by positivity : 0 < |R|+1)]
    linarith [le_abs_self R]
  have hp : 0 < (gaussianReal 0 h).real Sᶜ :=
    ENNReal.toReal_pos (hS.isOpen_compl.measure_pos (gaussianReal 0 h) hnon).ne' (measure_ne_top _ _)
  rw [probReal_compl_eq_one_sub hS.measurableSet] at hp
  linarith

/-- The deterministic-block bound proves that the first exit is finite almost
surely. No expected exit time or optional-stopping hypothesis is supplied. -/
theorem finite_exit_ae (hB : BrownianFiltration μ ℱ B) (j : J)
    (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    (hc : ∀ ω, Continuous fun t ↦ X t ω)
    {ν d L σ : ℝ} (hν : 0 ≤ ν) (hσ : σ ≠ 0)
    (equation : ∀ ω s t, s ≤ t → X t ω-X s ω =
      (∫ u in (s:ℝ)..(t:ℝ), ν*(d-X u.toNNReal ω)) + σ*(B j t ω-B j s ω)) :
    ∀ᵐ ω ∂μ, levelHit (fun t ω ↦ |X t ω|) L ω ≠ ⊤ := by
  let τ := levelHit (fun t ω ↦ |X t ω|) L
  let q := (gaussianReal 0 1).real {z | |σ*z| ≤ 2*L+ν*(|d|+L)}
  have hq : q < 1 := block_probability_lt_one (by norm_num) hσ _
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ q from measureReal_nonneg) hq
  have hb (n : ℕ) : μ.real {ω | τ ω = ⊤} ≤ q^n := by
    apply (measureReal_mono (show {ω | τ ω = ⊤} ⊆ {ω | ((n:ℝ≥0):WithTop ℝ≥0) < τ ω} from
      fun ω hω ↦ by
        change τ ω = ⊤ at hω
        change ((n:ℝ≥0):WithTop ℝ≥0) < τ ω
        rw [hω]; exact WithTop.coe_lt_top _)).trans
    simpa only [mul_one, NNReal.coe_one] using finite_exit_bound hB j X hX hc hν 1 equation n
  have hz : μ.real {ω | τ ω = ⊤} = 0 :=
    le_antisymm (ge_of_tendsto hlim (.of_forall hb)) measureReal_nonneg
  rw [measureReal_eq_zero_iff] at hz
  apply ae_iff.mpr
  simpa only [not_not, τ] using hz

end
end MindFormal.ScalarExit
