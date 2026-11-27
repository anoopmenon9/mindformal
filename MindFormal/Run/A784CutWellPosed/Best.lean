import MindFormal.Run.A784CutWellPosed.Motion
import MindFormal.Run.A784CutWellPosed.Spacing
set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! The recall probability at a common gap, and its best gap.

`F(ℓ, d)` is the product at the common gap `ℓ` and the delay `d` (`gapF`). When the continuation
functions lie in the domains of the gap generators (`GapDom`), the semigroup derivative gives
`∂_ℓ F = J` (`gap_dF`). Hence a best allowed gap exists exactly when some allowed gap obeys the
integral condition, at an interior best gap `J = 0`, and a zero of `J` with `∂_ℓ J < 0` is a strict
local maximum (`gap_best`). For several free gaps a duration vector is best exactly when every
competitor's telescoped sum is at most zero (`several_best`). The recall probability of a spacing
history is the product of its inputs' complete transition families with the probe's success read
(`recall_value`), on an entering law on the physical states (`entering_onP`). -/

namespace MindFormal.A784CutWellPosed.Spacing
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology A764RetentionMonotone A775KilledProbe
open scoped NNReal

variable {X : Type*} [MeasurableSpace X] {P : Set X}
  {S : ℕ → Flow P} {μ₀ : Measure X} {M : ℕ} {H : X → ℝ}

variable (S μ₀ M H) in
/-- `F(ℓ, d)`: the product at the common gap `ℓ` and the delay `d`. -/
def gapF (t : ℕ → ℝ) (V : Finset ℕ) (δ : ℕ) (ℓ d : ℝ) : ℝ := value S (gapPoint t V δ ℓ d) μ₀ M H

variable (S M H) in
/-- The domain hypothesis at one common gap and delay: at every gap position the continuation
function and its generator image lie in that factor's generator domain, and so do the earlier gap
positions' continuations of the inserted products. -/
def GapDom (t : ℕ → ℝ) (V : Finset ℕ) (δ : ℕ) (ℓ d : ℝ) : Prop :=
  ∀ k ∈ V, (InDom (S k) (cont S (gapPoint t V δ ℓ d) M H k) ∧
      InDom (S k) (gen (S k) (cont S (gapPoint t V δ ℓ d) M H k))) ∧
    ∀ j ∈ V, j < k → InDom (S j) (between S (gapPoint t V δ ℓ d) j k
      (gen (S k) (cont S (gapPoint t V δ ℓ d) M H k)))

/-- **The semigroup derivative proves `∂_ℓ F = J`.** -/
theorem gap_dF (hμ : OnP P μ₀) (hH : BoundedRead H) {t : ℕ → ℝ} {V : Finset ℕ} {δ : ℕ}
    (hδ : δ ∉ V) (hV : ∀ k ∈ V, k < M) {ℓ d : ℝ} (hℓ : 0 < ℓ) (hd : GapDom S M H t V δ ℓ d) :
    HasDerivAt (fun r ↦ gapF S μ₀ M H t V δ r d) (gapJ S μ₀ M H t V δ ℓ d) ℓ := by
  have hself : shared (gapPoint t V δ ℓ d) V ℓ = gapPoint t V δ ℓ d :=
    (gapPoint_shift hδ ℓ ℓ d).symm
  have h := shared_hasDerivAt (S := S) (gapPoint t V δ ℓ d) hμ hH hV hℓ
    (fun k hk ↦ by rw [hself]; exact (hd k hk).1)
    (fun k hk j hj hjk ↦ by rw [hself]; exact (hd k hk).2 j hj hjk)
  have heq : (fun r ↦ value S (shared (gapPoint t V δ ℓ d) V r) μ₀ M H) =
      fun r ↦ gapF S μ₀ M H t V δ r d := by
    funext r
    rw [gapF, gapPoint_shift hδ ℓ r d]
    rfl
  rw [heq, hself] at h
  exact h

/-- **The best gap.** With the continuation functions in the gap generators' domains at every
positive gap (delay `d`): when `J` is integrable between allowed gaps, a best allowed gap exists
exactly when some allowed `ℓ*` has `∫_{ℓ*}^{ℓ} J(z, d) dz ≤ 0` for every allowed `ℓ`; at a best
gap interior to the allowed gaps `J = 0`; and a zero of `J` with `∂_ℓ J < 0` is a strict local
maximum. -/
theorem gap_best (hμ : OnP P μ₀) (hH : BoundedRead H) {t : ℕ → ℝ} {V : Finset ℕ} {δ : ℕ}
    (hδ : δ ∉ V) (hV : ∀ k ∈ V, k < M) {d : ℝ}
    (hd : ∀ ℓ, 0 < ℓ → GapDom S M H t V δ ℓ d) {𝒜 : Set ℝ} (h𝒜 : 𝒜 ⊆ Ioi 0) :
    ((∀ a ∈ 𝒜, ∀ b ∈ 𝒜, IntervalIntegrable (fun z ↦ gapJ S μ₀ M H t V δ z d) volume a b) →
      ((∃ ℓs ∈ 𝒜, ∀ ℓ ∈ 𝒜, gapF S μ₀ M H t V δ ℓ d ≤ gapF S μ₀ M H t V δ ℓs d) ↔
        ∃ ℓs ∈ 𝒜, ∀ ℓ ∈ 𝒜, ∫ z in ℓs..ℓ, gapJ S μ₀ M H t V δ z d ≤ 0)) ∧
    (∀ ℓs ∈ 𝒜, 𝒜 ∈ 𝓝 ℓs → (∀ ℓ ∈ 𝒜, gapF S μ₀ M H t V δ ℓ d ≤ gapF S μ₀ M H t V δ ℓs d) →
      gapJ S μ₀ M H t V δ ℓs d = 0) ∧
    (∀ ℓs j : ℝ, 0 < ℓs → gapJ S μ₀ M H t V δ ℓs d = 0 →
      HasDerivAt (fun z ↦ gapJ S μ₀ M H t V δ z d) j ℓs → j < 0 →
      ∃ η > 0, ∀ ℓ, 0 < |ℓ - ℓs| → |ℓ - ℓs| < η →
        gapF S μ₀ M H t V δ ℓ d < gapF S μ₀ M H t V δ ℓs d) := by
  have hF : ∀ z, 0 < z → HasDerivAt (fun r ↦ gapF S μ₀ M H t V δ r d)
      (gapJ S μ₀ M H t V δ z d) z := fun z hz ↦ gap_dF hμ hH hδ hV hz (hd z hz)
  refine ⟨fun hJ ↦ exists_best_iff hF h𝒜 hJ, fun ℓs hs hint hbest ↦
    deriv_zero_of_best hint hbest (hF ℓs (h𝒜 hs)), fun ℓs j hℓs hJ0 hJ hj ↦ ?_⟩
  refine strict_max ?_ hJ0 hJ hj
  filter_upwards [Ioi_mem_nhds hℓs] with z hz
  exact hF z hz

/-- **Several free gaps: the finite test.** A duration vector is best among competitors exactly
when every competitor's telescoped sum (RC1.7) is at most zero. -/
theorem several_best (hμ : OnP P μ₀) (hH : BoundedRead H) (t : ℕ → ℝ) (𝒞 : Set (ℕ → ℝ)) :
    (∀ t' ∈ 𝒞, value S t' μ₀ M H ≤ value S t μ₀ M H) ↔ ∀ t' ∈ 𝒞, ∑ b ∈ Finset.range M,
      ∫ x, (act (kseq S t' b) (cont S t M H b) x - act (kseq S t b) (cont S t M H b) x)
        ∂(before S t' μ₀ b) ≤ 0 :=
  forall₂_congr fun t' _ ↦ by rw [← value_tele t t' hμ hH, sub_nonpos]

end
end MindFormal.A784CutWellPosed.Spacing

namespace MindFormal.A784CutWellPosed
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld A775KilledProbe A759CompleteRestart
  A769RestartConsumers A764RetentionMonotone A699Shared A760RecallComparison Spacing
open scoped NNReal Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

omit [Fintype J] in
/-- The law of a complete experiment's complete information lies on the physical states. -/
theorem entering_onP (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (p : ℝ≥0) : OnP (physInfo A N n V Λ) (μ.map (info E.observed p)) := by
  refine ⟨(Measure.isProbabilityMeasure_map_iff (info_measurable _ _).aemeasurable).mpr
    inferInstance, ?_⟩
  rw [Measure.map_apply (info_measurable _ _) physInfo_measurable.compl]
  refine measure_eq_zero_iff_ae_notMem.mpr ?_
  filter_upwards [E.observed.physical] with ω hω
  simp only [Set.mem_preimage, Set.mem_compl_iff, not_not]
  exact fun a ↦ hω a p

/-- The probe's success read is a bounded read. -/
theorem probeRead_bounded {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    {cue : GroupInput A N} {ℓ : ℝ≥0}
    (Pp : WellPosed hB memb (constRespond (n := n) (V := V) (Λ := Λ) cue)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ))
    (a : A) (i : Fin (N a)) (α : ℝ) : BoundedRead (probeRead Pp a i α) :=
  success_bounded _ a i α

variable [ℱ.IsRightContinuous] (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

include hnull in
/-- **The recall probability of a spacing history is the product of its inputs' complete
transition families**, entering law first and the probe's success read last. -/
theorem recall_value {E₀ E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
    (hm : E.observed.member = E₀.observed.member) (floor : A674GeneralNoise.FloorOnly E)
    {w : ℕ → GroupInput A N} {cue : GroupInput A N} {y : ℕ → ℝ} {M : ℕ}
    (hu : Exogenous E (histProg w cue y M))
    {Rec : Type*} [MeasurableSpace Rec] {I : Instrument A N n V Λ Unit Unit Rec}
    (P₀ : WellPosed hB E.observed.member
      (afterRespond (n := n) (V := V) (Λ := Λ) (histProg w cue y M) 0) I)
    (hw : ∀ j, Admissible (fun a ↦ (E₀.observed.member a).sensed) fun _ ↦ w j)
    (Pw : ∀ j, ∀ e : ℝ≥0, WellPosed hB E₀.observed.member
      (constRespond (n := n) (V := V) (Λ := Λ) (w j))
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) e))
    {ℓt : ℝ≥0} (Pp : WellPosed hB E₀.observed.member (constRespond (n := n) (V := V) (Λ := Λ) cue)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓt))
    (a : A) (i : Fin (N a)) (α : ℝ) :
    μ.real (probeHit E a i (bound y M) ℓt α) =
      value (fun j ↦ inputFlow hnull E₀ (hw j) (Pw j)) y (μ.map (info E.observed 0)) M
        (probeRead Pp a i α) := by
  rw [hist_recall hnull hm floor hu P₀ hw Pw Pp a i α]
  rfl

end
end MindFormal.A784CutWellPosed
