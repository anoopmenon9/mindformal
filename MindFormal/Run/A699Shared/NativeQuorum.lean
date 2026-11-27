import MindFormal.Run.A699Shared.NativeChange
import MindFormal.Tools.A699Shared.QuorumComparison
import MindFormal.Tools.A699Shared.QuorumIntegralLimit
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω A J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J] [Finite I]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The complete native target enclosure for a quorum interval. It has
no stop at a member's first hit and no frozen relation, value or input. -/
def NativeQuorumEnclosure (a : A) (concept : I → Fin (N a)) (H : ℝ≥0)
    (lo hi : I → ℝ → ℝ) (good : Set Ω) : Prop :=
  ∀ ω ∈ good, ∀ i, ∀ t : HorizonTime (H : ℝ),
    lo i t ≤ target E.observed a t.val.toNNReal ω (concept i) ∧
      target E.observed a t.val.toNNReal ω (concept i) ≤ hi i t

/-- SF10 on the complete native learner. The comparison drivers are
the actual original constant rows; their normalized source bank is
constructed on the full original filtration. The joint target enclosure
is charged once. SF9 evaluates each comparison probability exactly. -/
theorem native_quorum_comparison (a : A) (concept : I ↪ Fin (N a))
    (r : I → J → ℝ)
    (hr : ∀ i q j, (E.observed.member a).amplitude q (.inr (.inl (concept i))) j = r i j)
    {G : ℝ} (hG : 0 < G) (hrG : ∀ i, ∑ j, r i j ^ 2 = G ^ 2)
    (hind : iIndepFun (fun i ω t ↦ constantSource (B := B) (fun j ↦ r i j / G) t ω) μ)
    (hfloor : ∀ i, (E.normal.range a).lower (.inr (.inl (concept i))) = some 0)
    (hupper : ∀ i, (E.normal.range a).upper (.inr (.inl (concept i))) = none)
    (H : ℝ≥0) (start b : I → ℝ) (m : ℕ)
    (hstart : ∀ᵐ ω ∂μ, ∀ i, activity E.observed a 0 ω (concept i) = start i)
    (lo hi : I → ℝ → ℝ) (hlo : ∀ i, IntervalIntegrable (lo i) volume 0 H)
    (hhi : ∀ i, IntervalIntegrable (hi i) volume 0 H)
    (good : Set Ω) (hb : NativeQuorumEnclosure E a concept H lo hi good)
    (ε : ℝ) (hε : μ.real goodᶜ ≤ ε) :
    let hW := constantSource_filtration hB (fun i j ↦ r i j / G)
      (fun i ↦ normalized_row_energy (r i) hG (hrG i)) hind
    max 0 (sourceQuorumProbability hW H (nativeRate E a) lo hlo start (fun _ ↦ G) b m - ε) ≤
      μ.real {ω | compactQuorum (fun i ↦ nativeActivityPath E a (concept i) H ω) b m} ∧
    μ.real {ω | compactQuorum (fun i ↦ nativeActivityPath E a (concept i) H ω) b m} ≤
      min 1 (sourceQuorumProbability hW H (nativeRate E a) hi hhi start (fun _ ↦ G) b m + ε) := by
  intro hW
  have hx := ae_all_iff.mpr fun i ↦ native_constant_activity_dynamics E a (concept i)
    (r i) (hr i) H (hfloor i) (hupper i)
  have h0 : ∀ᵐ ω ∂μ, ∀ i,
      nativeActivityPath E a (concept i) H ω ⟨0, le_rfl, H.coe_nonneg⟩ = start i := by
    simpa only [nativeActivityPath, ContinuousMap.coe_mk, Real.toNNReal_zero] using hstart
  have hp := reflected_quorum_probability μ H (nativeRate E a)
    (fun ω i ↦ nativeActivityPath E a (concept i) H ω)
    (fun ω i ↦ constantDriver hB (r i) H ω)
    (fun ω i s ↦ target E.observed a s.toNNReal ω (concept i)) lo hi hlo hhi start b m
    hx h0 good hb ε hε
  have he (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H) :
      μ.real {ω | compactQuorum
        (fun i ↦ movingScalar H.coe_nonneg (nativeRate E a) (T i) (hT i)
          (start i) (constantDriver hB (r i) H ω)) b m} =
        sourceQuorumProbability hW H (nativeRate E a) T hT start (fun _ ↦ G) b m := by
    apply measureReal_congr
    filter_upwards [normalized_original_driver hB r hG hrG hind H] with ω hω
    simp only [compactQuorum, hω]
  rw [he lo hlo, he hi hhi] at hp
  exact hp

end
end MindFormal.A699Shared
