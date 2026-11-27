import MindFormal.Run.A678NativeEncounter.Certificate
import MindFormal.Run.GroupsWorld.NativeMargins
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.29 part 7 (MT1.19): carried-state and event margins transfer the
finite native conclusions. On the complete coupled run of any finite group
(the pair included), a checked comparison, the zero-floor reflection only, a
stopped enclosure, entering discrepancy `d₀`, integrated input/pulse/omitted
drift discrepancy `J_H`, innovation budgets `n` and full-drift Lipschitz `L`
give the state bound `2(d₀+J_H+n)e^{2LH}` with failure at most
`min{1, ε + ∑ 2e^{-n²/(2ς²H)}}`; actual IV/V race margins on the continuing
path give the actual native marks, deferrals and absent labels; a Lipschitz
read keeps its verdict beyond its margin; and bounded reads lose at most
`2e_read` plus the failure probability, protected binary labels only the
failure probability. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A678NativeEncounter
open CountableContinuationRepair CountableScopeRepair
open scoped NNReal ENNReal

/-- The bounded-read loss transfer: `[0,1]`-valued reads and target, reads
within `e` of each other on an event `G`; the squared loss rises by at most
`2e` plus the probability off `G`. -/
theorem read_loss_transfer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {R R₀ Z : Ω → ℝ} (hR : Measurable R) (hR₀ : Measurable R₀) (hZ : Measurable Z)
    (h01 : ∀ ω, R ω ∈ Icc (0 : ℝ) 1 ∧ R₀ ω ∈ Icc (0 : ℝ) 1 ∧ Z ω ∈ Icc (0 : ℝ) 1)
    {G : Set Ω} (hG : MeasurableSet G) {e : ℝ} (he : 0 ≤ e) (hclose : ∀ ω ∈ G, |R ω - R₀ ω| ≤ e) :
    ∫ ω, (R ω - Z ω) ^ 2 ∂μ ≤ ∫ ω, (R₀ ω - Z ω) ^ 2 ∂μ + 2 * e + μ.real Gᶜ := by
  have hb : ∀ ω, (R ω - Z ω) ^ 2 ≤ (R₀ ω - Z ω) ^ 2 + (2 * e * G.indicator (fun _ ↦ (1 : ℝ)) ω + Gᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) := by
    intro ω
    obtain ⟨⟨r0, r1⟩, ⟨s0, s1⟩, ⟨z0, z1⟩⟩ := h01 ω
    by_cases hω : ω ∈ G
    · have hc := abs_le.mp (hclose ω hω)
      simp only [Set.indicator_of_mem hω, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω),
        mul_one, add_zero]
      nlinarith
    · simp only [Set.indicator_of_notMem hω, Set.indicator_of_mem (Set.mem_compl hω),
        mul_zero, zero_add]
      nlinarith
  have hint : ∀ f : Ω → ℝ, Measurable f → (∀ ω, f ω ∈ Icc (0 : ℝ) 1) →
      Integrable (fun ω ↦ (f ω - Z ω) ^ 2) μ := by
    intro f hf h
    refine Integrable.of_bound ((hf.sub hZ).pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)
    obtain ⟨a, b⟩ := h ω
    obtain ⟨_, _, ⟨z0, z1⟩⟩ := h01 ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hI : Integrable (fun ω ↦ 2 * e * G.indicator (fun _ ↦ (1 : ℝ)) ω + Gᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
    ((integrable_const (1 : ℝ)).indicator hG |>.const_mul (2 * e)).add
      ((integrable_const (1 : ℝ)).indicator hG.compl)
  calc ∫ ω, (R ω - Z ω) ^ 2 ∂μ
      ≤ ∫ ω, ((R₀ ω - Z ω) ^ 2 + (2 * e * G.indicator (fun _ ↦ (1 : ℝ)) ω + Gᶜ.indicator (fun _ ↦ (1 : ℝ)) ω)) ∂μ :=
        integral_mono (hint R hR fun ω ↦ (h01 ω).1) ((hint R₀ hR₀ fun ω ↦ (h01 ω).2.1).add hI) hb
    _ = ∫ ω, (R₀ ω - Z ω) ^ 2 ∂μ + (2 * e * μ.real G + μ.real Gᶜ) := by
        have e1 : ∫ ω, (2 * e * G.indicator (fun _ ↦ (1 : ℝ)) ω + Gᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ =
            2 * e * μ.real G + μ.real Gᶜ := by
          have i1 : Integrable (fun ω ↦ 2 * e * G.indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
            ((integrable_const (1 : ℝ)).indicator hG).const_mul (2 * e)
          have i2 : Integrable (fun ω ↦ Gᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
            (integrable_const (1 : ℝ)).indicator hG.compl
          rw [integral_add i1 i2, integral_const_mul, integral_indicator_const (1 : ℝ) hG,
            integral_indicator_const (1 : ℝ) hG.compl, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
        rw [integral_add (hint R₀ hR₀ fun ω ↦ (h01 ω).2.1) hI, e1]
    _ ≤ _ := by
        have : μ.real G ≤ 1 := measureReal_le_one
        nlinarith

/-- A Lipschitz read keeps its threshold verdict when its reference margin
exceeds `L_read` times the state error. -/
theorem read_verdict {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) {Lr : ℝ} (hf : ∀ x y, |f x - f y| ≤ Lr * dist x y)
    {x y : X} {err θ : ℝ} (hLr : 0 ≤ Lr) (hxy : dist x y ≤ err) :
    (θ + Lr * err < f y → θ < f x) ∧ (f y < θ - Lr * err → f x < θ) := by
  have h1 := abs_le.mp (hf x y)
  have h2 : Lr * dist x y ≤ Lr * err := mul_le_mul_of_nonneg_left hxy hLr
  constructor <;> intro h <;> linarith [h1.1, h1.2]

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 19.29.23, part 7 (MT1.19) with parts 5-6's margins. On the complete
coupled run `E` of any finite group of admitted minds (the pair included):
for a checked comparison `R`, the equations' zero-floor reflection only, a
stopping time `τ` closing the enclosure of radius `radius`, entering
discrepancy `d₀`, innovation allowance `b > 0` with stopped brackets at most
`cap`, a full-drift Lipschitz `L` with integrated discrepancy `Δ = J_H`, an
input enclosure of failure at most `ε`, and clearance
`2(d₀+b+Δ)e^{2LH} < radius`: with probability at least
`1 - min{1, ε + ∑ 2e^{-b²/(2 cap)}}` the full carried state of every member
(activities, all links, every value kind and horizon, traces) stays within
`2(d₀+b+Δ)e^{2LH}` of the comparison through `H`. Actual IV/V race margins
on the continuing path (release, before-first, qualification, every rival)
give the actual native mark in its window, all-negative guards a deferral, a
strict barrier an absent label; a Lipschitz read keeps its verdict beyond its
margin; `[0,1]` reads within `e_read` lose at most `2e_read` plus the failure
probability, and protected binary labels equal on the event lose only that
probability. -/
@[clause "19.29" 23]
theorem result_19_29_23_L707
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) {H : ℝ≥0}
    (R : CheckedReference (N := N) (n := n) (V := V) (Λ := Λ) hB H)
    (floor : A674GeneralNoise.FloorOnly E)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    {d0 b L Δ radius ε : ℝ} (hd0 : 0 ≤ d0) (hb : 0 < b) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (cap : GroupCoordinate (N := N) (n := n) (V := V) (Λ := Λ) → ℝ) (hc : ∀ c, 0 ≤ cap c)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) (he : 1 - ε ≤ μ.real enclosure)
    (budget : ∀ ω ∈ enclosure, TransferBudget E R τ ω d0 b L Δ radius cap)
    (close : 2 * (d0 + b + Δ) * Real.exp (2 * L * H) < radius) :
    (∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (ε + ∑ c, rowPrice b (cap c)) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ t : HorizonTime H,
        ‖groupPath E H ω t - R.path ω t‖ ≤ 2 * (d0 + b + Δ) * Real.exp (2 * L * H) ∧
        ‖groupPath E H ω t - R.path ω t‖ < radius) ∧
    (∀ c, rowPrice b (cap c) = if cap c = 0 then 0 else 2 * Real.exp (-b ^ 2 / (2 * cap c))) ∧
    (∀ ω a c k w (lo hi : ℝ), E.observed.RaceMargin H ω a c k w lo hi →
      ∃ t ∈ Icc lo hi, (E.observed.records H ω a c).val.val k = (t, Sum.inl w)) ∧
    (∀ ω a c k, (∀ t ∈ Icc (E.observed.nativeRelease H ω a c k) H, ∀ j,
        E.observed.nativeGuard H ω a c t j < 0) →
      (E.observed.records H ω a c).val.val k = emptyActionSlot (Fin (N a))) ∧
    (∀ ω a c w, (∀ t ∈ Icc 0 (H : ℝ), E.observed.nativeGuard H ω a c t w < 0) →
      ∀ k, ((E.observed.records H ω a c).val.val k).2 ≠ Sum.inl w) ∧
    (∀ (Ω' : Type) [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
        (Rd R₀ Z : Ω' → ℝ), Measurable Rd → Measurable R₀ → Measurable Z →
        (∀ ω, Rd ω ∈ Icc (0 : ℝ) 1 ∧ R₀ ω ∈ Icc (0 : ℝ) 1 ∧ Z ω ∈ Icc (0 : ℝ) 1) →
        ∀ G : Set Ω', MeasurableSet G → ∀ e : ℝ, 0 ≤ e → (∀ ω ∈ G, |Rd ω - R₀ ω| ≤ e) →
          ∫ ω, (Rd ω - Z ω) ^ 2 ∂ν ≤ ∫ ω, (R₀ ω - Z ω) ^ 2 ∂ν + 2 * e + ν.real Gᶜ) ∧
    (∀ (Ω' : Type) [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
        (Rd R₀ Z : Ω' → ℝ), Measurable Rd → Measurable R₀ → Measurable Z →
        (∀ ω, Rd ω ∈ Icc (0 : ℝ) 1 ∧ R₀ ω ∈ Icc (0 : ℝ) 1 ∧ Z ω ∈ Icc (0 : ℝ) 1) →
        ∀ G : Set Ω', MeasurableSet G → (∀ ω ∈ G, Rd ω = R₀ ω) →
          ∫ ω, (Rd ω - Z ω) ^ 2 ∂ν ≤ ∫ ω, (R₀ ω - Z ω) ^ 2 ∂ν + ν.real Gᶜ) ∧
    (∀ (X : Type) [PseudoMetricSpace X] (f : X → ℝ) (Lr : ℝ), (∀ x y, |f x - f y| ≤ Lr * dist x y) →
      0 ≤ Lr → ∀ x y : X, ∀ err θ : ℝ, dist x y ≤ err →
        (θ + Lr * err < f y → θ < f x) ∧ (f y < θ - Lr * err → f x < θ)) := by
  refine ⟨complete_transfer E R floor τ hτ hd0 hb hL hΔ cap hc enclosure hm he budget close,
    fun c ↦ rfl, fun ω a c k w lo hi h ↦ h.native_mark,
    fun ω a c k h ↦ E.observed.native_defers H ω a c k h,
    fun ω a c w h ↦ E.observed.native_label_absent H ω a c w h,
    fun Ω' _ ν _ Rd R₀ Z h1 h2 h3 h01 G hG e he' hcl ↦ read_loss_transfer h1 h2 h3 h01 hG he' hcl,
    fun Ω' _ ν _ Rd R₀ Z h1 h2 h3 h01 G hG heq ↦ ?_,
    fun X _ f Lr hf hLr x y err θ hxy ↦ read_verdict f hf hLr hxy⟩
  have := read_loss_transfer (μ := ν) h1 h2 h3 h01 hG le_rfl (fun ω hω ↦ by rw [heq ω hω, sub_self, abs_zero])
  linarith

end
end MindFormal.A705SharedDescriptions
