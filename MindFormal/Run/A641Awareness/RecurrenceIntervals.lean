import MindFormal.Run.A641Awareness.Recurrence

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory Filter Topology
open scoped NNReal BigOperators Matrix
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

theorem native_empty_intervals
    (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB) (a : A)
    (floor : ∀ i,(E.normal.range a).lower (.inr (.inl i))=some 0)
    (uncapped : ∀ i,(E.normal.range a).upper (.inr (.inl i))=none)
    (L : Matrix (Fin (N a)) J ℝ) (hL : (L*L.transpose).PosDef)
    (hloading : ∀ i t ω j,(E.observed.member a).amplitude
      (E.observed.path a t ω,E.observed.input t ω a,E.observed.rawMode t ω a)
        (.inr (.inl i)) j=L i j) (α : ℝ) (hα : 0 < α) :
    ∀ᵐ ω ∂μ,∀ R : ℝ,∃ u v : ℝ,R < u ∧ u < v ∧ 0 ≤ u ∧
      ∀ t ∈ Ioo u v,∀ i,mindActivity (E.observed.path a t.toNNReal ω) i < α := by
  filter_upwards [native_empty_skeleton E a floor uncapped L hL hloading α hα]
    with ω hω R
  obtain ⟨M,hM⟩ := exists_nat_gt (max R 0+1)
  obtain ⟨k,hkM,hk⟩ := hω M
  have hlate : max R 0+1 < (k:ℝ) := hM.trans_le (Nat.cast_le.mpr hkM)
  have he : (k:ℝ).toNNReal=(k:ℝ≥0) := by
    apply Subtype.ext
    exact Real.coe_toNNReal _ (Nat.cast_nonneg k)
  have hn : ∀ᶠ t in 𝓝 (k:ℝ),∀ i,mindActivity (E.observed.path a t.toNNReal ω) i < α := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun t : ℝ ↦ mindActivity (E.observed.path a t.toNNReal ω) i) :=
      (activity_continuous E.observed a ω i).comp continuous_real_toNNReal
    exact hc.continuousAt.eventually (eventually_lt_nhds (by
      change mindActivity (E.observed.path a (k:ℝ).toNNReal ω) i < α
      rw [he]
      exact hk i))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hn
  let d := min (r/2) (1/2)
  have hd : 0 < d := lt_min (half_pos hr) (by norm_num)
  have hdr : d < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hd1 : d ≤ 1/2 := min_le_right _ _
  refine ⟨(k:ℝ)-d,(k:ℝ)+d,?_,by linarith,?_,?_⟩
  · linarith [le_max_left R 0]
  · linarith [le_max_right R 0]
  · intro t ht i
    apply hball _ i
    change dist t (k:ℝ) < r
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2]

end
end MindFormal.A641Awareness
