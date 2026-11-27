import MindFormal.Chapters.Ch13.A783TwiceDynkin.Arms
import MindTag
set_option linter.style.header false

/-! **15.7.1–3 on the three input arms.** The arms' conditional forecast means given the cut
share their H01 expansions up to the second coefficient, whose differences are
`K₀ (F(z) - F(0))` with `K₀ = ν λ (1 + η_* S₂)/2` and `F(z) - F(0) = z H / (P (P + z))`; on the
compact preparation these coefficients have uniform positive margins, so for every short
horizon the decrement response exceeds the increment response, their ratio is within any
`ε` of `(P + h)/(P - h) > 1`, and the balanced mean is below the unchanged mean, almost surely
on the preparation. -/

namespace MindFormal.A783TwiceDynkin
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set GroupsWorld
open scoped NNReal ENNReal Topology
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B}
  {E : Fin 3 → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {c m : ℝ≥0}

namespace ForecastSetting
variable (S : ForecastSetting E a c m)

/-- `K' = ν λ (1 + η_* S₂) > 0` at every state. -/
theorem gain_pos (x : MindState (Fin (N a)) (n a) (V a) (Λ a)) :
    0 < S.inst.activity.ν * (S.inst.rate S.l₀ * (1 + S.ηs * ∑ k, mindTrace x k S.l₀ ^ 2)) := by
  have h1 : 0 ≤ S.ηs * ∑ k, mindTrace x k S.l₀ ^ 2 :=
    mul_nonneg S.ηs_pos.le (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
  exact mul_pos S.inst.activity.ν_pos (mul_pos S.rate_pos (by linarith))

theorem coef_one (x : MindState (Fin (N a)) (n a) (V a) (Λ a)) : S.coef 1 x = 0 := by
  unfold coef
  exact sub_self _

/-- **The three arms' expansions together.** -/
theorem all_arms (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ : ℝ≥0, 0 < t₀ ∧ ∀ t : ℝ≥0, 0 < t → t ≤ t₀ → ∀ᵐ ω ∂μ, ω ∈ (S.Q 1).P → ∀ i,
      |S.mean i t ω - (S.common t ((E 1).observed.path a c ω) +
        (t : ℝ) ^ 2 / 2 * S.coef i ((E 1).observed.path a c ω))| ≤ ε * (t : ℝ) ^ 2 := by
  choose t₀ ht₀ hb using fun i ↦ S.arm_bound hnull i hε
  refine ⟨min (t₀ 0) (min (t₀ 1) (t₀ 2)), lt_min (ht₀ 0) (lt_min (ht₀ 1) (ht₀ 2)),
    fun t ht htt ↦ ?_⟩
  filter_upwards [hb 0 t ht (htt.trans (min_le_left _ _)),
    hb 1 t ht (htt.trans ((min_le_right _ _).trans (min_le_left _ _))),
    hb 2 t ht (htt.trans ((min_le_right _ _).trans (min_le_right _ _)))] with ω h0 h1 h2 hω i
  fin_cases i
  · exact h0 hω
  · exact h1 hω
  · exact h2 hω


end ForecastSetting

variable (S : ForecastArms E a c m)

namespace ForecastArms

/-- **The coefficient facts on the preparation's states**: the increment coefficient
`K' h H/(P (P + h))`, the decrement coefficient `K' h H/(P (P - h))`, their ratio
`(P + h)/(P - h)`, and the central coefficient, all with their signs. -/
theorem coef_facts {x : MindState (Fin (N a)) (n a) (V a) (Λ a)} (hx : x ∈ (S.Q 1).K) :
    0 < S.coef 2 x ∧ 0 < -S.coef 0 x ∧ 0 < -(S.coef 0 x + S.coef 2 x) ∧
      -S.coef 0 x / S.coef 2 x = (S.poolAt x + S.h) / (S.poolAt x - S.h) := by
  have hK := S.gain_pos x
  have hP := S.pool_gt x hx
  have hh := S.h_pos
  have hH : 0 < S.branchH x := S.H_pos x hx
  have h0 : armShift S.h 0 = -S.h := by simp [armShift]
  have h2 : armShift S.h 2 = S.h := by simp [armShift]
  rw [S.coef_eq 0 hx, S.coef_eq 2 hx, h0, h2]
  set K' := S.inst.activity.ν * (S.inst.rate S.l₀ * (1 + S.ηs * ∑ k, mindTrace x k S.l₀ ^ 2))
  set P := S.poolAt x
  set H := S.branchH x
  have hPh : 0 < P - S.h := by linarith
  have hP0 : 0 < P := hh.trans hP
  have hm : P + -S.h = P - S.h := by ring
  rw [hm]
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · have : 0 < K' * (S.h * H / (P * (P - S.h))) := by positivity
    have e : -(K' * (-S.h * H / (P * (P - S.h)))) = K' * (S.h * H / (P * (P - S.h))) := by ring
    rw [e]; exact this
  · have e : -(K' * (-S.h * H / (P * (P - S.h))) + K' * (S.h * H / (P * (P + S.h)))) =
        K' * (2 * S.h ^ 2 * H / (P * (P - S.h) * (P + S.h))) := by
      field_simp
      ring
    rw [e]
    positivity
  · field_simp

/-- **Uniform margins on the compact preparation.** -/
theorem margins : ∃ κ C : ℝ, 0 < κ ∧ ∀ x ∈ (S.Q 1).K, κ ≤ S.coef 2 x ∧ κ ≤ -S.coef 0 x ∧
    κ ≤ -(S.coef 0 x + S.coef 2 x) ∧ -S.coef 0 x ≤ C := by
  rcases (S.Q 1).K.eq_empty_or_nonempty with he | hne
  · exact ⟨1, 0, one_pos, fun x hx ↦ by rw [he] at hx; exact absurd hx (notMem_empty x)⟩
  have hKU : (S.Q 1).K ⊆ (S.Q 1).U := fun x hx ↦
    (S.Q 1).margin x hx x (by rw [dist_self]; exact (S.Q 1).δ.coe_nonneg)
  have c0 := (S.coef_continuousOn 0).mono hKU
  have c2 := (S.coef_continuousOn 2).mono hKU
  obtain ⟨x₁, hx₁, h₁⟩ := (S.Q 1).K_compact.exists_isMinOn hne c2
  obtain ⟨x₂, hx₂, h₂⟩ := (S.Q 1).K_compact.exists_isMinOn hne c0.neg
  obtain ⟨x₃, hx₃, h₃⟩ := (S.Q 1).K_compact.exists_isMinOn hne (c0.add c2).neg
  obtain ⟨C, hC⟩ := (S.Q 1).K_compact.exists_bound_of_continuousOn c0
  refine ⟨min (S.coef 2 x₁) (min (-S.coef 0 x₂) (-(S.coef 0 x₃ + S.coef 2 x₃))), C,
    lt_min (S.coef_facts hx₁).1 (lt_min (S.coef_facts hx₂).2.1 (S.coef_facts hx₃).2.2.1),
    fun x hx ↦ ⟨(min_le_left _ _).trans (h₁ hx),
      (min_le_right _ _).trans ((min_le_left _ _).trans (h₂ hx)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (h₃ hx)), ?_⟩⟩
  have := hC x hx
  rw [Real.norm_eq_abs] at this
  exact (neg_le_abs _).trans this


end ForecastArms

/-- 15.7.1; L783 H01. P: three complete native experiments on EQUATIONS' mind (finitely many
original Brownian sources, activity reflected at zero only, links and values unbounded, every
writer, trace, pool term and native event running) on one ground, the input arms decrement,
unchanged, increment of one member after a cut. H: 03.11 and 13.12's local conditions
(`ForecastArms`): a common admitted mind, preparation known at the cut, history to the cut,
focus pulse and full covariance at matched states; inputs agreeing off one nonprimary channel
whose transformed input moves by `-h, 0, h` on a compact physical region with negative focus
guards (local affine input); linear trace `c(r) = r` at rate `λ > 0`; projected linear response
`ℓᵀ[η ⊙ k(z)] = η_* ℓᵀ z`, `η_* > 0`; the positive branch with `H > 0` and `h ≤ J_ch` on the
preparation's states; a bounded measurable read equal to the forecast `Σ r_i w_i` on the region;
the first generator image's normal derivative vanishing on the region's activity faces. C: there
is `t₀ > 0` such that for every `0 < t ≤ t₀`, almost surely on the preparation, the conditional
forecast means given the cut satisfy `0 < E₊ - E₀ < E₀ - E₋`: the decrement response exceeds the
equal increment response. Every mean is H01's expansion of the actual native path (both
generator applications, the floor push and normal-derivative terms, stopped-to-actual remainder,
premature-exit probability), its coefficients computed from the assembled drift. Supplied steps:
none. -/
@[clause "15.7" 1]
theorem result_15_7_1_L783 (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ t₀ : ℝ≥0, 0 < t₀ ∧ ∀ t : ℝ≥0, 0 < t → t ≤ t₀ → ∀ᵐ ω ∂μ, ω ∈ (S.Q 1).P →
      0 < S.mean 2 t ω - S.mean 1 t ω ∧
        S.mean 2 t ω - S.mean 1 t ω < S.mean 1 t ω - S.mean 0 t ω := by
  obtain ⟨κ, C, hκ, hmarg⟩ := S.margins
  obtain ⟨t₀, ht₀, hb⟩ := S.all_arms hnull (ε := κ / 16) (by positivity)
  refine ⟨t₀, ht₀, fun t ht htt ↦ ?_⟩
  filter_upwards [hb t ht htt] with ω hω hωP
  obtain ⟨m2, -, mc, -⟩ := hmarg _ ((S.Q 1).prep_state ω hωP)
  obtain ⟨a0, a0'⟩ := abs_le.mp (hω hωP 0)
  obtain ⟨a1, a1'⟩ := abs_le.mp (hω hωP 1)
  obtain ⟨a2, a2'⟩ := abs_le.mp (hω hωP 2)
  rw [S.coef_one, mul_zero, add_zero] at a1 a1'
  have ht2 : 0 < (t : ℝ) ^ 2 := by positivity
  have p2 := mul_le_mul_of_nonneg_left m2 (by positivity : (0 : ℝ) ≤ (t : ℝ) ^ 2 / 2)
  have pc := mul_le_mul_of_nonneg_left mc (by positivity : (0 : ℝ) ≤ (t : ℝ) ^ 2 / 2)
  have pos := mul_pos ht2 hκ
  constructor <;> nlinarith

/-- 15.7.2; L783 H01. P, H: as 15.7.1. C: on the preparation `(P + h)/(P - h) > 1`, with `P` the
pool at the common cut state; and for every `ε > 0` there is `t₀ > 0` such that for every
`0 < t ≤ t₀`, almost surely on the preparation, the decrement-to-increment forecast-response
ratio `(E₀ - E₋)/(E₊ - E₀)` of the conditional means given the cut is within `ε` of
`(P + h)/(P - h)`: the ratio tends to `(P + h)/(P - h)`, uniformly on the preparation. The
leading coefficients `K₀ h H/(P (P ± h))` are H01's actual mean coefficients. Supplied steps:
none. -/
@[clause "15.7" 2]
theorem result_15_7_2_L783 (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    (∀ ω ∈ (S.Q 1).P, 1 < (S.poolAt ((E 1).observed.path a c ω) + S.h) /
      (S.poolAt ((E 1).observed.path a c ω) - S.h)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ≥0, 0 < t₀ ∧ ∀ t : ℝ≥0, 0 < t → t ≤ t₀ →
      ∀ᵐ ω ∂μ, ω ∈ (S.Q 1).P →
        |(S.mean 1 t ω - S.mean 0 t ω) / (S.mean 2 t ω - S.mean 1 t ω) -
          (S.poolAt ((E 1).observed.path a c ω) + S.h) /
            (S.poolAt ((E 1).observed.path a c ω) - S.h)| ≤ ε := by
  refine ⟨fun ω hω ↦ ?_, fun ε hε ↦ ?_⟩
  · have hP := S.pool_gt _ ((S.Q 1).prep_state ω hω)
    exact (one_lt_div (by linarith)).mpr (by linarith [S.h_pos])
  obtain ⟨κ, C, hκ, hmarg⟩ := S.margins
  set L : ℝ := 1 + |C| / κ with hLdef
  have hL : 1 ≤ L := by
    have : 0 ≤ |C| / κ := by positivity
    linarith
  set e : ℝ := min (κ / 8) (ε * κ / (8 * L)) with hedef
  have he : 0 < e := lt_min (by positivity) (div_pos (mul_pos hε hκ) (by linarith))
  obtain ⟨t₀, ht₀, hb⟩ := S.all_arms hnull he
  refine ⟨t₀, ht₀, fun t ht htt ↦ ?_⟩
  filter_upwards [hb t ht htt] with ω hω hωP
  have hx : (E 1).observed.path a c ω ∈ (S.Q 1).K := (S.Q 1).prep_state ω hωP
  obtain ⟨m2, -, -, mC⟩ := hmarg _ hx
  obtain ⟨f2, f0, -, fR⟩ := S.coef_facts hx
  set R := (S.poolAt ((E 1).observed.path a c ω) + S.h) /
    (S.poolAt ((E 1).observed.path a c ω) - S.h) with hRdef
  set c0 := S.coef 0 ((E 1).observed.path a c ω)
  set c2 := S.coef 2 ((E 1).observed.path a c ω)
  have hRc : R * c2 = -c0 := by rw [← fR]; field_simp
  have hR0 : 0 ≤ R := by rw [← fR]; exact div_nonneg f0.le f2.le
  have hRL : 1 + R ≤ L := by
    have : R ≤ |C| / κ := by
      rw [← fR]
      exact div_le_div₀ (abs_nonneg C) (mC.trans (le_abs_self C)) hκ m2
    linarith
  obtain ⟨a0, a0'⟩ := abs_le.mp (hω hωP 0)
  obtain ⟨a1, a1'⟩ := abs_le.mp (hω hωP 1)
  obtain ⟨a2, a2'⟩ := abs_le.mp (hω hωP 2)
  rw [S.coef_one, mul_zero, add_zero] at a1 a1'
  have ht2 : 0 < (t : ℝ) ^ 2 := by positivity
  have he1 : e ≤ κ / 8 := min_le_left _ _
  have he2 : e * (8 * L) ≤ ε * κ := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  set D1 := S.mean 1 t ω - S.mean 0 t ω
  set D2 := S.mean 2 t ω - S.mean 1 t ω
  have q1 := mul_le_mul_of_nonneg_right he1 ht2.le
  have q2 := mul_le_mul_of_nonneg_left m2 (by positivity : (0 : ℝ) ≤ (t : ℝ) ^ 2 / 2)
  have hD2 : (t : ℝ) ^ 2 * κ / 4 ≤ D2 := by
    simp only [D2]
    linarith
  have hD2pos : 0 < D2 := lt_of_lt_of_le (by positivity) hD2
  have hb1 : |D2 - (t : ℝ) ^ 2 / 2 * c2| ≤ 2 * e * (t : ℝ) ^ 2 := by
    simp only [D2]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hb0 : |D1 - (t : ℝ) ^ 2 / 2 * (-c0)| ≤ 2 * e * (t : ℝ) ^ 2 := by
    simp only [D1]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hnum : |D1 - R * D2| ≤ 2 * e * (t : ℝ) ^ 2 * (1 + R) := by
    have hsplit : D1 - R * D2 = (D1 - (t : ℝ) ^ 2 / 2 * (-c0)) -
        R * (D2 - (t : ℝ) ^ 2 / 2 * c2) := by
      have : (t : ℝ) ^ 2 / 2 * (-c0) = R * ((t : ℝ) ^ 2 / 2 * c2) := by rw [← hRc]; ring
      rw [this]
      ring
    rw [hsplit]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hR0]
    have := mul_le_mul_of_nonneg_left hb1 hR0
    linarith
  have hfrac : D1 / D2 - R = (D1 - R * D2) / D2 := by field_simp
  rw [hfrac, abs_div, abs_of_pos hD2pos, div_le_iff₀ hD2pos]
  have r1 := mul_le_mul_of_nonneg_left hRL (by positivity : (0 : ℝ) ≤ 2 * e * (t : ℝ) ^ 2)
  have r2 := mul_le_mul_of_nonneg_left hD2 hε.le
  have r3 := mul_le_mul_of_nonneg_right he2 (by positivity : (0 : ℝ) ≤ (t : ℝ) ^ 2 / 4)
  nlinarith

/-- 15.7.3; L783 H01. P, H: as 15.7.1. C: there is `t₀ > 0` such that for every `0 < t ≤ t₀`,
almost surely on the preparation, the balanced-input forecast mean is below the unchanged-input
mean: `(E₋ + E₊)/2 < E₀` for the conditional means given the cut, with H01's negative balanced
coefficient `-2 K₀ h² H/[P (P² - h²)]` and a finite strict signed margin. Supplied steps:
none. -/
@[clause "15.7" 3]
theorem result_15_7_3_L783 (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ t₀ : ℝ≥0, 0 < t₀ ∧ ∀ t : ℝ≥0, 0 < t → t ≤ t₀ → ∀ᵐ ω ∂μ, ω ∈ (S.Q 1).P →
      (S.mean 0 t ω + S.mean 2 t ω) / 2 < S.mean 1 t ω := by
  obtain ⟨κ, C, hκ, hmarg⟩ := S.margins
  obtain ⟨t₀, ht₀, hb⟩ := S.all_arms hnull (ε := κ / 16) (by positivity)
  refine ⟨t₀, ht₀, fun t ht htt ↦ ?_⟩
  filter_upwards [hb t ht htt] with ω hω hωP
  obtain ⟨-, -, mc, -⟩ := hmarg _ ((S.Q 1).prep_state ω hωP)
  obtain ⟨a0, a0'⟩ := abs_le.mp (hω hωP 0)
  obtain ⟨a1, a1'⟩ := abs_le.mp (hω hωP 1)
  obtain ⟨a2, a2'⟩ := abs_le.mp (hω hωP 2)
  rw [S.coef_one, mul_zero, add_zero] at a1 a1'
  have ht2 : 0 < (t : ℝ) ^ 2 := by positivity
  have pc := mul_le_mul_of_nonneg_left mc (by positivity : (0 : ℝ) ≤ (t : ℝ) ^ 2 / 2)
  have pos := mul_pos ht2 hκ
  nlinarith

end
end MindFormal.A783TwiceDynkin
