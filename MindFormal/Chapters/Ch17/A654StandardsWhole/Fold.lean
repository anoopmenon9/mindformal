import MindFormal.Chapters.Ch17.A654StandardsWhole.BranchReads
import MindFormal.Chapters.Ch17.A654StandardsWhole.Sweep

set_option linter.style.header false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology GroupsWorld
open A640Standards A640Standards.Tipping
open scoped NNReal ENNReal

/-- The complete held branch/read calculation. U and Nash are handled
below by the actual complete tests; they are not activity thresholds. -/
def HeldFoldRules (K g W I : ℝ) : Prop :=
  leave K g W I - enter K g I = (Q K g W I - K * g * W)^2 / (g * W) ∧
  enter K g I < leave K g W I ∧ 0 < fold K g W I ∧
  (∀ H, H ≤ leave K g W I →
    fold K g W I ≤ symRootHigh K I W H g ∧
      H = barLoad K g W I (symRootHigh K I W H g) ∧
      ∀ read, fold K g W I ≤ read →
        (read ≤ symRootHigh K I W H g ↔ H ≤ barLoad K g W I read)) ∧
  (∀ read, fold K g W I < read → read < symRootHigh K I W (enter K g I) g →
    0 < barLoad K g W I read - enter K g I ∧
    barLoad K g W I read - enter K g I < leave K g W I - enter K g I ∧
    (∀ l, read ≤ heldBranch K g W I l ↔ (l : ℝ) ≤ barLoad K g W I read - enter K g I) ∧
    FirstExit.outward (fun l ↦ read ≤ heldBranch K g W I l) =
      ENNReal.ofReal (barLoad K g W I read - enter K g I)) ∧
  (∀ read, 0 < read → read ≤ fold K g W I →
    (∀ l, read ≤ heldBranch K g W I l ↔ (l : ℝ) ≤ leave K g W I - enter K g I) ∧
    FirstExit.outward (fun l ↦ read ≤ heldBranch K g W I l) =
      ENNReal.ofReal (leave K g W I - enter K g I)) ∧
  FirstExit.outward (fun l ↦ heldBranch K g W I l = heldBranch K g W I 0) = 0 ∧
  (∀ χ p, 0 < χ → heldBranch K g W I 0 = χ*p →
    FirstExit.outward (fun l ↦ heldBranch K g W I l/χ = p) = 0) ∧
  (∀ χ p ε, 0 < χ → 0 ≤ ε → heldBranch K g W I 0 = χ * p →
    (∀ l, |heldBranch K g W I l / χ - p| ≤ ε ↔ χ * (p - ε) ≤ heldBranch K g W I l) ∧
    (fold K g W I < χ * (p - ε) →
      χ * (p - ε) < symRootHigh K I W (enter K g I) g →
      FirstExit.outward (fun l ↦ |heldBranch K g W I l / χ - p| ≤ ε) =
        ENNReal.ofReal (barLoad K g W I (χ * (p - ε)) - enter K g I)) ∧
    (0 < χ * (p - ε) → χ * (p - ε) ≤ fold K g W I →
      FirstExit.outward (fun l ↦ |heldBranch K g W I l / χ - p| ≤ ε) =
        ENNReal.ofReal (leave K g W I - enter K g I))) ∧
  (∀ read, read ≤ 0 → FirstExit.outward (fun l ↦ read ≤ heldBranch K g W I l) = ⊤) ∧
  ∀ read, heldBranch K g W I 0 < read →
    FirstExit.outward (fun l ↦ read ≤ heldBranch K g W I l) = 0

theorem held_fold_rules {K g W I : ℝ} (hK : 0 < K) (hg : 0 < g) (hW : 0 < W)
    (hcue : I < K * g * W * (1 - K * g)) : HeldFoldRules K g W I := by
  obtain ⟨hw,ho,hf⟩ := width hK hg hW hcue
  exact ⟨hw,ho,hf,fun _ hH ↦ high_branch hK hg hW hcue hH,
    fun _ hr hs ↦ branch_preemption hK hg hW hcue hr hs,
    fun _ hr hs ↦ branch_below_fold hK hg hW hcue hr hs,
    branch_exact_exit hK hg hW hcue,
    fun _ _ hχ hcal ↦ probability_exact_exit hK hg hW hcue hχ hcal,
    fun _ _ _ hχ hε hcal ↦ ⟨probability_branch hK hg hW hcue hχ hε hcal,
      fun hr hs ↦ probability_preemption hK hg hW hcue hχ hε hcal hr hs,
      fun hr hs ↦ probability_fold hK hg hW hcue hχ hε hcal hr hs⟩,
    fun _ hr ↦ read_no_loss hK hg hW hcue hr,
    fun _ hr ↦ read_immediate_loss hK hg hW hcue hr⟩

variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] [Finite J] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {QD QP QU UU : Type*} [Fintype QP]
  {C : A → Type*} [∀ i, Fintype (C i)]

/-- P: whole-test fold verdict, computed read preemption and all no-loss
cases, finite native sweeps in both directions and complete-record continuity.
H: symmetric held coefficients; complete batteries with their actual U/N
tests; separate full coefficient/read/clock envelopes for the two finite sweeps;
continuity in probability and zero frontier mass for the declared record test.
C: the infimum may be a passing weak endpoint. A physical fold width becomes
a standard width only with the preceding-path/reached-test conditions below;
both transition uncertainty and both failure charges remain in NativeSweep. -/
@[clause "19.63" 6]
theorem result_19_63_6_L655 {K g W I : ℝ} (hK : 0 < K) (hg : 0 < g) (hW : 0 < W)
    (hcue : I < K * g * W * (1 - K * g))
    (S : SweepData (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (entryReference : S.reference false = enter K g I)
    (lossReference : S.reference true = leave K g W I)
    (path : ℝ≥0 → DeclaredBattery (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB)
      (X := X) (QD := QD) (QP := QP) (QU := QU) (UU := UU) (C := C))
    {R : Type*} [MetricSpace R] [MeasurableSpace R] [BorelSpace R]
    [SecondCountableTopology R] (records : ℕ → Ω → R) (limit : Ω → R)
    (hm : ∀ k, Measurable (records k)) (hc : TendstoInMeasure μ records atTop limit)
    (test : Set R) (ht : MeasurableSet test) (boundary : (μ.map limit) (frontier test) = 0) :
    HeldFoldRules K g W I ∧
    (∀ (c : ℝ≥0) k, FirstExit.outward (fun l ↦ (path l).tests k) = (c : ℝ≥0∞) ↔
      (∀ l, 0 < l → l < c → (path l).tests k) ∧
      ∀ δ : ℝ≥0, 0 < δ → ∃ l, 0 < l ∧ c ≤ l ∧ l < c + δ ∧ ¬ (path l).tests k) ∧
    (∀ k, FirstExit.outward (fun l ↦ (path l).tests k) =
        ENNReal.ofReal (leave K g W I-enter K g I) ↔
      (∀ l, 0 < l → l < (leave K g W I-enter K g I).toNNReal → (path l).tests k) ∧
      ∀ δ : ℝ≥0, 0 < δ → ∃ l, 0 < l ∧
        (leave K g W I-enter K g I).toNNReal ≤ l ∧
        l < (leave K g W I-enter K g I).toNNReal+δ ∧ ¬ (path l).tests k) ∧
    FirstExit.outward (fun l ↦ (path l).passes) =
      ⨅ k, FirstExit.outward (fun l ↦ (path l).tests k) ∧
    NativeSweep S ∧
    S.reference true - S.reference false = (Q K g W I - K * g * W)^2 / (g * W) ∧
    (∀ c : ℝ≥0, FirstExit.outward (fun l ↦
      Games.NashTest (HeldPool.point (coordination c l))
        (fun j ↦ HeldPool.point (coordination c l j))
        (Games.gamePayoff (fun j ↦ HeldPool.point (coordination c l j)) HeldPool.matching)) = ⊤ ∧
      coordination c 0 = (fun _ ↦ false) ∧
      ∀ l, c < l → coordination c l = (fun _ ↦ true)) ∧
    Tendsto (fun k ↦ μ.real ((records k) ⁻¹' test)) atTop
      (nhds (μ.real (limit ⁻¹' test))) := by
  refine ⟨held_fold_rules hK hg hW hcue,fun c k ↦ exit_iff _ c,
    (fun k ↦ by
      simpa only [ENNReal.ofReal] using
        (exit_iff (fun l ↦ (path l).tests k) (leave K g W I-enter K g I).toNNReal)),
    result_battery_19_63_1_L641 path,sweep_transfer S,?_,coordination_no_loss,
    result_continuity_19_63_6_L641 μ records limit hm hc test ht boundary⟩
  rw [entryReference,lossReference]
  exact (width hK hg hW hcue).1

end
end MindFormal.A654StandardsWhole
