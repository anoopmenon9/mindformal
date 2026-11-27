import MindFormal.Chapters.Unplaced.CompanionNativeSupport.JointGaps
import MindFormal.Run.CompanionNativeSupport.PersistentWrites
import MindTag
set_option linter.style.header false

namespace MindFormal.CompanionNativeSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal Matrix

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 05.7.3. On the same almost-sure arbitrarily late native awareness gaps,
every relation and every value block is nonzero somewhere in the open gap.
Indeed C2 rules out disappearance of any such block on every positive open
interval. All original innovations, writers, clocks and causal inputs remain;
no gap, persistent write or successful path is supplied as a hypothesis. -/
@[clause "05.7" 3]
theorem result_05_7_3
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (a : A)
    (floor : ∀ i, (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (uncapped : ∀ i, (E.normal.range a).upper (.inr (.inl i)) = none)
    (L : Matrix (Fin (N a)) J ℝ) (hL : (L * L.transpose).PosDef)
    (hloading : ∀ i t ω j, (E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j = L i j) (hα : 0 < (E.observed.member a).reads.awarenessBar) :
    ∀ᵐ ω ∂μ, ∀ R : ℝ, ∃ u v : ℝ, R < u ∧ u < v ∧ 0 ≤ u ∧
      (∀ t ∈ Ioo u v, ∀ i, mindActivity (E.observed.path a t.toNNReal ω) i <
        (E.observed.member a).reads.awarenessBar) ∧
      (∀ i j, ∃ t ∈ Ioo u v, mindRelation (E.observed.path a t.toNNReal ω) i j ≠ 0) ∧
      (∀ i h, ∃ t ∈ Ioo u v, ∃ b,
        mindValue (E.observed.path a t.toNNReal ω) i b h ≠ 0) := by
  filter_upwards [native_joint_gaps E a floor uncapped L hL hloading _ hα,
    native_writes_nonzero_every_interval E a] with ω hg hw R
  obtain ⟨u,v,hRu,huv,hu,hlow⟩ := hg R
  exact ⟨u,v,hRu,huv,hu,hlow,hw u v hu huv⟩

end
end MindFormal.CompanionNativeSupport
