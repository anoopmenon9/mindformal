import MindFormal.Run.A699Shared.NormDynamics
import MindFormal.Run.A699Shared.NativeRace
import MindFormal.Tools.A739PassageEvaluation.GridFormula
import MindFormal.Tools.A739PassageEvaluation.Transform
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! G10 on EQUATIONS' mind. The reflected comparison of a sought content is driven
by that content's actual activity innovation, with a deterministic target and the
actual start. When the content's loading has the constant norm `χ > 0` (its
direction may read the whole state), the normalized innovation is a Brownian motion
on the original filtration, so the comparison is the one-source comparison of
`Tools/A739PassageEvaluation` and inherits SW14 and SE4–SE6. The actual activity is
bracketed by the comparisons with its target's bounds up to its first hit. -/

namespace MindFormal.A739PassageEvaluation
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open MindFormal.A699Shared MindFormal.ReflectedOU
open MindFormal.DeterministicBrownianShift MindFormal.DeterministicBrownianShift.Joint
open scoped NNReal ENNReal Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The reflected comparison of content `i` of member `a` on `[0, H]`: deterministic
target `c`, start `x0`, the member's rate, and the content's actual activity
innovation as its driver. -/
def actualComparison (a : A) (i : Fin (N a)) (H : ℝ≥0) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 H) (x0 : ℝ) (ω : Ω) : C(HorizonTime (H : ℝ), ℝ) :=
  movingScalar H.coe_nonneg (nativeRate E a) c hc x0 (nativeDriver E a (.inr (.inl i)) H ω)

/-- `𝔉_H[c]`: the probability that the comparison reaches `α` by `H`. -/
def actualPassage (a : A) (i : Fin (N a)) (H : ℝ≥0) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 H) (x0 α : ℝ) : ℝ :=
  μ.real {ω | ∃ t, α ≤ actualComparison E a i H c hc x0 ω t}

/-- The constant-norm loading premise of content `i`: its actual loading row has
squared norm `χ²` at every time, almost surely. -/
def ConstantNorm (a : A) (i : Fin (N a)) (χ : ℝ) : Prop :=
  ∀ᵐ ω ∂μ, ∀ t, ∑ j, ((E.observed.member a).amplitude
    (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
      (.inr (.inl i)) j) ^ 2 = χ ^ 2

/-- The normalized innovation of a constant-norm content, as a one-source Brownian
ground on the original filtration. -/
theorem norm_ground (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ConstantNorm E a i χ) :
    BrownianFiltration μ ℱ (fun _ : Unit ↦ normInnovation E a (.inr (.inl i)) χ) :=
  normInnovation_filtration E a (fun _ : Unit ↦ .inr (.inl i)) (fun _ ↦ χ) (fun _ ↦ hχ)
    (fun _ ↦ hn) (fun i k h ↦ absurd (Subsingleton.elim i k) h)

/-- At constant norm the comparison driven by the actual innovation is, almost
surely and on every horizon's path, the one-source comparison of the normalized
innovation. -/
theorem actualComparison_eq (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ConstantNorm E a i χ) (H : ℝ≥0) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 H) (x0 : ℝ) :
    ∀ᵐ ω ∂μ, actualComparison E a i H c hc x0 ω =
      sourceComparison (norm_ground E a i hχ hn) H (nativeRate E a) c hc x0 χ ω := by
  filter_upwards [native_norm_driver E a (fun _ : Unit ↦ .inr (.inl i)) (fun _ ↦ χ)
    (fun _ ↦ hχ) (fun _ ↦ hn) (norm_ground E a i hχ hn) H] with ω hω
  simp only [actualComparison, sourceComparison, hω ()]

theorem actualPassage_eq (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ConstantNorm E a i χ) (H : ℝ≥0) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 H) (x0 α : ℝ) :
    actualPassage E a i H c hc x0 α =
      sourcePassage (norm_ground E a i hχ hn) H (nativeRate E a) c hc x0 χ α := by
  apply measureReal_congr
  filter_upwards [actualComparison_eq E a i hχ hn H c hc x0] with ω hω
  simp only [hω]

section Prefix
variable {H : ℝ≥0} {α : ℝ} {x lo hi : Unit → C(HorizonTime (H : ℝ), ℝ)}

omit [IsProbabilityMeasure μ] in
/-- A lower comparison hit forces an actual hit. -/
theorem prefix_lower_hit (h : RacePrefixComparison H α x lo hi)
    (hl : ∃ t, α ≤ lo () t) : ∃ t, α ≤ x () t := by
  by_contra hn
  push Not at hn
  obtain ⟨t, ht⟩ := hl
  have := (h t (fun j s _ ↦ hn s) ()).1
  linarith [hn t]

omit [IsProbabilityMeasure μ] in
/-- An actual hit forces an upper comparison hit, at the first actual hit. -/
theorem prefix_upper_hit (h : RacePrefixComparison H α x lo hi)
    (hx : ∃ t, α ≤ x () t) : ∃ t, α ≤ hi () t := by
  have hS : IsCompact {t | α ≤ x () t} :=
    (isClosed_le continuous_const (x ()).continuous).isCompact
  obtain ⟨t0, ht0, hmin⟩ := hS.exists_isMinOn hx continuous_subtype_val.continuousOn
  refine ⟨t0, le_trans ht0 (h t0 (fun j s hs ↦ ?_) ()).2⟩
  by_contra hge
  push Not at hge
  have hj : j = () := Subsingleton.elim _ _
  subst hj
  have := isMinOn_iff.mp hmin s hge
  exact absurd (lt_of_lt_of_le hs this) (lt_irrefl _)
end Prefix

omit [Fintype J] in
/-- The actual mind's arrival probability is bracketed by the comparisons with the
actual target's bounds, up to the failure of the enclosure, without conditioning on
it. The enclosure holds at every time before the first actual arrival. -/
theorem actual_bracket (a : A) (i : Fin (N a))
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none)
    {x0 : ℝ} (hstart : ∀ᵐ ω ∂μ, activity E.observed a 0 ω i = x0)
    (H : ℝ≥0) (need : ℝ) (lo hi : ℝ → ℝ) (hlo' : IntervalIntegrable lo volume 0 H)
    (hhi' : IntervalIntegrable hi volume 0 H) (G : Set Ω) {ε : ℝ}
    (hfail : μ.real Gᶜ ≤ ε)
    (hencl : ∀ ω ∈ G, ∀ s : ℝ≥0, s ≤ H →
      (∀ r : ℝ≥0, r < s → activity E.observed a r ω i < need) →
        lo s ≤ target E.observed a s ω i ∧ target E.observed a s ω i ≤ hi s) :
    actualPassage E a i H lo hlo' x0 need - ε ≤
        μ.real {ω | ∃ t : ℝ≥0, t ≤ H ∧ need ≤ activity E.observed a t ω i} ∧
      μ.real {ω | ∃ t : ℝ≥0, t ≤ H ∧ need ≤ activity E.observed a t ω i} ≤
        actualPassage E a i H hi hhi' x0 need + ε := by
  let P := {ω | ∃ t : ℝ≥0, t ≤ H ∧ need ≤ activity E.observed a t ω i}
  let L := {ω | ∃ t, need ≤ actualComparison E a i H lo hlo' x0 ω t}
  let U := {ω | ∃ t, need ≤ actualComparison E a i H hi hhi' x0 ω t}
  have hP (ω : Ω) : ω ∈ P ↔ ∃ t, need ≤ nativeActivityPath E a i H ω t := by
    constructor
    · rintro ⟨t, htH, ht⟩
      exact ⟨⟨t, t.coe_nonneg, by exact_mod_cast htH⟩, by
        change need ≤ activity E.observed a (t : ℝ).toNNReal ω i
        rwa [Real.toNNReal_coe]⟩
    · rintro ⟨t, ht⟩
      exact ⟨t.val.toNNReal, Real.toNNReal_le_iff_le_coe.mpr t.property.2, ht⟩
  have hprefix : ∀ᵐ ω ∂μ, ω ∈ G → RacePrefixComparison H need
      (fun _ : Unit ↦ nativeActivityPath E a i H ω)
      (fun _ : Unit ↦ actualComparison E a i H lo hlo' x0 ω)
      (fun _ : Unit ↦ actualComparison E a i H hi hhi' x0 ω) := by
    filter_upwards [native_adapted_activity_dynamics E a i H hlo hup, hstart] with ω hd hz hG
    have h0 : nativeActivityPath E a i H ω ⟨0, le_rfl, H.coe_nonneg⟩ = x0 := by
      change activity E.observed a (0 : ℝ).toNNReal ω i = x0
      rwa [Real.toNNReal_zero]
    have hr := movingScalar_race_prefix H need (nativeRate E a)
      (fun _ : Unit ↦ nativeActivityPath E a i H ω)
      (fun _ ↦ nativeDriver E a (.inr (.inl i)) H ω)
      (fun _ s ↦ target E.observed a s.toNNReal ω i) (fun _ ↦ lo) (fun _ ↦ hi)
      (fun _ ↦ hlo') (fun _ ↦ hhi') (fun _ ↦ hd) (fun t hb _ ↦ by
        have hb' : ∀ r : ℝ≥0, r < (t : ℝ).toNNReal → activity E.observed a r ω i < need := by
          intro r hr
          have hrt : (r : ℝ) < t := (Real.lt_toNNReal_iff_coe_lt).mp hr
          have := hb () ⟨r, r.coe_nonneg, hrt.le.trans t.2.2⟩ hrt
          change activity E.observed a (r : ℝ).toNNReal ω i < need at this
          rwa [Real.toNNReal_coe] at this
        have := hencl ω hG (t : ℝ).toNNReal (Real.toNNReal_le_iff_le_coe.mpr t.2.2) hb'
        rwa [Real.coe_toNNReal _ t.2.1] at this)
    simp only [h0] at hr
    exact hr
  have hLP : ∀ᵐ ω ∂μ, ω ∈ L ∩ G → ω ∈ P := by
    filter_upwards [hprefix] with ω hω hLG
    exact (hP ω).mpr (prefix_lower_hit (hω hLG.2) hLG.1)
  have hPU : ∀ᵐ ω ∂μ, ω ∈ P ∩ G → ω ∈ U := by
    filter_upwards [hprefix] with ω hω hPG
    exact prefix_upper_hit (hω hPG.2) ((hP ω).mp hPG.1)
  have hmono {s t : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ s → ω ∈ t) : μ.real s ≤ μ.real t :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)
  constructor
  · have h1 : μ.real L ≤ μ.real (L ∩ G) + μ.real Gᶜ := by
      refine (measureReal_mono (fun ω hω ↦ ?_)).trans (measureReal_union_le _ _)
      by_cases hG : ω ∈ G
      · exact Or.inl ⟨hω, hG⟩
      · exact Or.inr hG
    have h2 := hmono hLP
    change μ.real L - ε ≤ μ.real P
    linarith
  · have h1 : μ.real P ≤ μ.real (P ∩ G) + μ.real Gᶜ := by
      refine (measureReal_mono (fun ω hω ↦ ?_)).trans (measureReal_union_le _ _)
      by_cases hG : ω ∈ G
      · exact Or.inl ⟨hω, hG⟩
      · exact Or.inr hG
    have h2 := hmono hPU
    change μ.real P ≤ μ.real U + ε
    linarith

end
end MindFormal.A739PassageEvaluation
