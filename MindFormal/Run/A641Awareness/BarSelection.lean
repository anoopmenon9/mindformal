import MindFormal.Run.A641Awareness.ReadBar
import MindFormal.Tools.A641Awareness.CountableWitness
import Mathlib.NumberTheory.Real.Irrational

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ : Type*}
  [Fintype T] [Fintype Λ]

/-- A strict native activity comparison near the common entering state
gives a fixed positive awareness bar and fixed finite observation time
with a nonnull actual membership separation. The bar is installed in both
native clocks; quiet-prefix uniqueness proves that this choice preserves
the compared paths. Thus the instrument is not an endpoint-only relabeling. -/
theorem native_bar_selection (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R S : Ω → PhysicalGlobalData N n T Λ) (i : Fin N)
    (quietR : ∀ ω,∃ H : ℝ≥0,0 < H ∧
      ∀ t ∈ Icc (0:ℝ) H,∀ j,
        (R ω).reads.attention (physicalReadState j ((R ω).realPath t)) <
          (R ω).reads.attentionBar)
    (quietS : ∀ ω,∃ H : ℝ≥0,0 < H ∧
      ∀ t ∈ Icc (0:ℝ) H,∀ j,
        (S ω).reads.attention (physicalReadState j ((S ω).realPath t)) <
          (S ω).reads.attentionBar)
    (positiveS : ∀ ω,0 < mindActivity ((S ω).state 0) i)
    (ordered : ∀ᵐ ω ∂μ,∃ δ : ℝ,0 < δ ∧ ∀ t ∈ Ioo 0 δ,
      mindActivity ((S ω).state t) i < mindActivity ((R ω).state t) i) :
    ∃ (n : ℕ) (q : ℚ),0 < q ∧ 0 < μ {ω |
      mindActivity ((withReadBar (S ω) q).state (1/((n:ℝ)+1))) i < q ∧
      (q:ℝ) ≤ mindActivity ((withReadBar (R ω) q).state (1/((n:ℝ)+1))) i} := by
  let p : (ℕ×ℚ) → Ω → Prop := fun k ω ↦ 0 < k.2 ∧
    mindActivity ((withReadBar (S ω) k.2).state (1/((k.1:ℝ)+1))) i < k.2 ∧
    (k.2:ℝ) ≤ mindActivity ((withReadBar (R ω) k.2).state (1/((k.1:ℝ)+1))) i
  have hae : ∀ᵐ ω ∂μ,∃ k,p k ω := by
    filter_upwards [ordered] with ω hω
    obtain ⟨δ,hδ,ho⟩ := hω
    obtain ⟨HR,hR,hRq⟩ := quietR ω
    obtain ⟨HS,hS,hSq⟩ := quietS ω
    have hc : Continuous (fun t ↦ mindActivity ((S ω).state t) i) :=
      (continuous_apply (.inr (.inl i) : CoordinateIndex (Fin N) n T Λ)).comp
        (S ω).state.continuous
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
      (hc.continuousAt.eventually (eventually_gt_nhds (positiveS ω)))
    have hmin : 0 < min δ (min HR (min HS r)) := by positivity
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hmin
    let t : ℝ := 1/((n:ℝ)+1)
    have ht : 0 < t := by dsimp [t];positivity
    have htδ : t < δ := hn.trans_le (min_le_left _ _)
    have htR : t < HR :=
      (hn.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have htS : t < HS :=
      ((hn.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le
        (min_le_left _ _)
    have htr : t < r :=
      ((hn.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le
        (min_le_right _ _)
    have hp : 0 < mindActivity ((S ω).state t) i := by
      apply hball
      simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht] using htr
    obtain ⟨q,hqS,hqR⟩ := exists_rat_btwn (ho t ⟨ht,htδ⟩)
    have hq : (0:ℚ) < q := by exact_mod_cast hp.trans hqS
    refine ⟨(n,q),hq,?_,?_⟩
    · rw [withReadBar_state_eq_on_quiet (S ω) q HS hSq t ⟨ht.le,htS.le⟩]
      exact hqS
    · rw [withReadBar_state_eq_on_quiet (R ω) q HR hRq t ⟨ht.le,htR.le⟩]
      exact hqR.le
  obtain ⟨⟨n,q⟩,hm⟩ := countable_positive_mass μ p hae
  have hq : 0 < q := by
    by_contra hn
    have he : {ω | p (n,q) ω}=∅ := by
      ext ω
      simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
      exact fun h ↦ hn h.1
    rw [he,measure_empty] at hm
    exact (lt_irrefl _ hm)
  refine ⟨n,q,hq,hm.trans_le (measure_mono ?_)⟩
  intro ω hω
  exact hω.2

end
end MindFormal.A641Awareness
