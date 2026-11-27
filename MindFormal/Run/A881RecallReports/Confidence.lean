import MindFormal.Tools.A881RecallReports.Confidence
import MindFormal.Tools.A640SharedReports.Rectangles
import MindFormal.Run.A881RecallReports.Clock
import MindFormal.Run.A881NativeBudgets.IntervalActivity

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A881RecallReports
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention CompanionBounds
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def comparisonActivity (a : A) (h y θ : ℝ) : ℝ :=
  Real.exp (-(E.observed.member a).activity.ν * h) * y +
    (1 - Real.exp (-(E.observed.member a).activity.ν * h)) * θ

def comparisonError (a : A) (h e d b : ℝ) : ℝ :=
  e * Real.exp (-(E.observed.member a).activity.ν * h) +
    d * (1 - Real.exp (-(E.observed.member a).activity.ν * h)) + 4 * b

def nativeAccountMargin (a : A) (o : Fin (N a)) (Q : Finset (Fin (N a)))
    (hne : Q.Nonempty) (ω : Ω) (t : ℝ) : ℝ :=
  activityPath E a o ω t - accountMax Q hne (fun i ↦ activityPath E a i ω t)

def confidenceLower (a : A) (o : Fin (N a)) (Q : Finset (Fin (N a)))
    (hne : Q.Nonempty) (h : ℝ) (y θ e d b : Fin (N a) → ℝ) : ℝ :=
  max (comparisonActivity E a h (y o) (θ o) - comparisonError E a h (e o) (d o) (b o)) 0 -
    accountMax Q hne (fun i ↦ comparisonActivity E a h (y i) (θ i) +
      comparisonError E a h (e i) (d i) (b i))

def confidenceUpper (a : A) (o : Fin (N a)) (Q : Finset (Fin (N a)))
    (hne : Q.Nonempty) (h : ℝ) (y θ e d b : Fin (N a) → ℝ) : ℝ :=
  comparisonActivity E a h (y o) (θ o) + comparisonError E a h (e o) (d o) (b o) -
    accountMax Q hne (fun i ↦ max (comparisonActivity E a h (y i) (θ i) -
      comparisonError E a h (e i) (d i) (b i)) 0)

/-- Every account of the declared question has its own complete target
and original-innovation error; no fixed maximizing competitor is chosen. -/
structure AccountPremises (a : A) (o : Fin (N a)) (Q : Finset (Fin (N a)))
    (s h : ℝ) (y θ e d b : Fin (N a) → ℝ) (ω : Ω) : Prop where
  separate : o ∉ Q
  start : ∀ i ∈ insert o Q, |activityPath E a i ω s - y i| ≤ e i
  noise_nonnegative : ∀ i ∈ insert o Q, 0 ≤ b i
  target : ∀ i ∈ insert o Q, ∀ t ∈ Icc s (s + h), |targetPath E a i ω t - θ i| ≤ d i
  noise : ∀ i ∈ insert o Q, ∀ t ∈ Icc s (s + h),
    |innovationPath E a i ω t - innovationPath E a i ω s| ≤ b i

theorem native_confidence_interval (a : A) (o : Fin (N a))
    (Q : Finset (Fin (N a))) (hne : Q.Nonempty) (H : ℝ≥0)
    (hlo : ∀ i, (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : ∀ i, (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ∀ (s h : ℝ) (y θ e d b : Fin (N a) → ℝ),
      0 ≤ s → 0 ≤ h → s + h ≤ H → AccountPremises E a o Q s h y θ e d b ω →
      nativeAccountMargin E a o Q hne ω (s + h) ∈
        Icc (confidenceLower E a o Q hne h y θ e d b)
          (confidenceUpper E a o Q hne h y θ e d b) := by
  have ht : ∀ᵐ ω ∂μ, ∀ i, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ H →
      ∀ (R : ℝ → ℝ) (y₀ e₀ dT b : ℝ),
        IntervalIntegrable R volume s H → 0 ≤ b →
        |activityPath E a i ω s - y₀| ≤ e₀ →
        (∀ u ∈ Icc s t, |targetPath E a i ω u - R u| ≤ dT) →
        (∀ u ∈ Icc s t, |innovationPath E a i ω u - innovationPath E a i ω s| ≤ b) →
        |activityPath E a i ω t -
          expConv (E.observed.member a).activity.ν y₀ (fun u ↦ R (s + u)) (t - s)| ≤
          e₀ * Real.exp (-(E.observed.member a).activity.ν * (t - s)) +
          dT * (1 - Real.exp (-(E.observed.member a).activity.ν * (t - s))) + 4 * b :=
    ae_all_iff.mpr fun i ↦ A881NativeBudgets.native_interval_tracking E a i H (hlo i) (hup i)
  filter_upwards [ht, E.observed.physical] with ω ht hp s h y θ e d b hs hh hH p
  have hb (i : Fin (N a)) (hi : i ∈ insert o Q) :
      |activityPath E a i ω (s + h) - comparisonActivity E a h (y i) (θ i)| ≤
        comparisonError E a h (e i) (d i) (b i) := by
    have hb := ht i s (s + h) hs (by linarith) hH (fun _ ↦ θ i) (y i) (e i) (d i) (b i)
      intervalIntegrable_const (p.noise_nonnegative i hi) (p.start i hi)
      (p.target i hi) (p.noise i hi)
    simpa only [add_sub_cancel_left, A640SharedReports.expConv_constant
      (E.observed.member a).activity.ν_pos, comparisonActivity, comparisonError] using hb
  have h0 (i : Fin (N a)) : 0 ≤ activityPath E a i ω (s + h) :=
    (hp a (s + h).toNNReal).1 i
  have hQ := account_max_interval Q hne (fun i ↦ activityPath E a i ω (s + h))
    (fun i ↦ comparisonActivity E a h (y i) (θ i))
    (fun i ↦ comparisonError E a h (e i) (d i) (b i))
    (fun i _ ↦ h0 i) (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
  have ho := hb o (Finset.mem_insert_self o Q)
  have hloR : max (comparisonActivity E a h (y o) (θ o) -
      comparisonError E a h (e o) (d o) (b o)) 0 ≤ activityPath E a o ω (s + h) :=
    max_le (by linarith [(abs_le.mp ho).1]) (h0 o)
  constructor
  · change _ ≤ activityPath E a o ω (s + h) - _
    dsimp only [confidenceLower]
    linarith [hQ.2]
  · change activityPath E a o ω (s + h) - _ ≤ _
    dsimp only [confidenceUpper]
    linarith [hQ.1, (abs_le.mp ho).2]

/-- A finite learned scale scores every literal record, including missing
and unrelated answers. It is bounded on exceptional paths as well. -/
def nativeRating (a : A) (H : ℝ≥0) (k : ℕ) (decode : Fin (N a) → ℝ) (ω : Ω) : ℝ :=
  Sum.elim decode (fun _ ↦ 0) (((E.observed.records H ω a false).val.val k).2)

theorem nativeRating_measurable (a : A) (H : ℝ≥0) (k : ℕ) (decode : Fin (N a) → ℝ) :
    Measurable (nativeRating E a H k decode) := by
  exact (measurable_of_countable (Sum.elim decode (fun _ : Unit ↦ (0 : ℝ)))).comp
    (measurable_snd.comp ((measurable_pi_apply k).comp (measurable_subtype_coe.comp
      (measurable_subtype_coe.comp ((measurable_pi_apply false).comp
        ((measurable_pi_apply a).comp ((E.observed.measurable_records H).mono (ℱ.le H) le_rfl)))))))

theorem nativeRating_bounds (a : A) (H : ℝ≥0) (k : ℕ) (decode : Fin (N a) → ℝ)
    (hd : ∀ i, decode i ∈ Icc (0 : ℝ) 1) (ω : Ω) :
    nativeRating E a H k decode ω ∈ Icc (0 : ℝ) 1 := by
  unfold nativeRating
  cases (((E.observed.records H ω a false).val.val k).2) with
  | inl i => exact hd i
  | inr u => exact ⟨le_rfl, zero_le_one⟩

theorem nativeRating_integrable (a : A) (H : ℝ≥0) (k : ℕ) (decode : Fin (N a) → ℝ)
    (hd : ∀ i, decode i ∈ Icc (0 : ℝ) 1) : Integrable (nativeRating E a H k decode) μ := by
  apply (integrable_const (1 : ℝ)).mono' (nativeRating_measurable E a H k decode).aestronglyMeasurable
  exact .of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (nativeRating_bounds E a H k decode hd ω).1]
    exact (nativeRating_bounds E a H k decode hd ω).2

theorem nativeRating_event (a : A) (H : ℝ≥0) (k : ℕ) (decode : Fin (N a) → ℝ)
    (ω : Ω) (t : ℝ) (i : Fin (N a))
    (he : ((nativeClock E a H ω false).search k).event = some (t, i)) :
    nativeRating E a H k decode ω = decode i := by
  simp only [nativeRating, native_clock_record, he, Sum.elim_inl]

end
end MindFormal.A881RecallReports
