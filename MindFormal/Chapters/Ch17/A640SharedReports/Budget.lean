import MindTag
import MindFormal.Run.A640SharedReports.Activity
import MindFormal.Chapters.Ch17.A640Standards.Budget

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω A J:Type*} [mΩ:MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n:A→ℕ} {V Λ:A→Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ:Measure Ω} [IsProbabilityMeasure μ] {ℱ:Filtration ℝ≥0 mΩ}
  {B:J→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  {E:CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB} {a:A} {H:ℝ≥0}

omit [Finite J] in
theorem full_target_sum (ω:Ω) (t:ℝ) :
    (∑ i,target E.observed a t.toNNReal ω i) ≤ 1-(E.observed.member a).activity.g := by
  exact A640Standards.ReadObject.total_target_sum _ (E.observed.member a).activity.σ_pos
    (E.observed.member a).activity.g_pos.le (E.observed.member a).activity.g_lt_one.le
    (fun _ ↦ (E.observed.member a).transform.nonneg _)

omit [Finite J] in
theorem convolution_total (ω:Ω)
    (hi:∀ i,IntervalIntegrable (fun s ↦ target E.observed a s.toNNReal ω i) volume 0 H) :
    (∑ i,expConv (E.observed.member a).activity.ν (mindActivity (E.observed.path a 0 ω) i)
      (fun s ↦ target E.observed a s.toNNReal ω i) H) ≤
      Real.exp (-(E.observed.member a).activity.ν*H)*(∑ i,mindActivity (E.observed.path a 0 ω) i)+
        (1-Real.exp (-(E.observed.member a).activity.ν*H))*(1-(E.observed.member a).activity.g) := by
  let ν:=(E.observed.member a).activity.ν
  let T:=fun s:ℝ ↦ ∑ i,target E.observed a s.toNNReal ω i
  have hsum:(∑ i,expConv ν (mindActivity (E.observed.path a 0 ω) i)
      (fun s ↦ target E.observed a s.toNNReal ω i) H)=
      expConv ν (∑ i,mindActivity (E.observed.path a 0 ω) i) T H := by
    simp_rw [expConv_eq]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      ← intervalIntegral.integral_finsetSum (fun i _ ↦ (hi i).continuousOn_mul (by fun_prop))]
    simp_rw [T,Finset.mul_sum]
  have hTi:IntervalIntegrable T volume 0 H:=by
    convert IntervalIntegrable.sum Finset.univ (fun i _ ↦ hi i) using 1
    ext s
    simp [T]
  rw [hsum]
  apply (expConv_mono (E.observed.member a).activity.ν_pos H.coe_nonneg le_rfl hTi
    intervalIntegrable_const (fun s _ ↦ full_target_sum ω s)).trans_eq
  exact expConv_constant (E.observed.member a).activity.ν_pos _ _ _

/-- RM1.16. P: the complete moving native history. H: the primitive full
ordinary certificate on every coordinate/mode/strict-past input. Steps:
none. C: actual aware-count times alpha is bounded by actual total activity,
which pays the entering total, full target budget, and the original-noise
floor/reflection allowances, on one event with the full certificate bill.
This does not substitute the zero-start held simultaneous-target count. -/
@[clause "19.27" 83]
theorem result_19_27_83_L642 (C:OrdinaryCertificateData (E:=E) a H) (α:ℝ) :
    ∃ good:Set Ω,MeasurableSet good ∧
      1-C.toCertificate.errorProbability ≤ μ.real good ∧
      ∀ ω∈good,
        ((Finset.univ.filter (fun i ↦ α ≤ mindActivity (E.observed.path a H ω) i)).card:ℝ)*α ≤
          ∑ i,mindActivity (E.observed.path a H ω) i ∧
        (∑ i,mindActivity (E.observed.path a H ω) i) ≤
          Real.exp (-(E.observed.member a).activity.ν*H)*(∑ i,mindActivity (E.observed.path a 0 ω) i)+
            (1-Real.exp (-(E.observed.member a).activity.ν*H))*(1-(E.observed.member a).activity.g)+
              4*∑ i,C.allowance (.inr (.inl i)) := by
  obtain ⟨good,hm,_,hp,hg⟩:=C.toCertificate.native_event
  refine ⟨good,hm,hp,fun ω hω ↦ ?_⟩
  let G:=Classical.choice (hg ω hω).1
  have hc (i:Fin (N a)):=geometry_activity_convolution G i (C.activity_lower i) (C.activity_upper i)
    (C.allowance_pos _).le (by
      intro t
      rw [G.noise_actual]
      exact (((hg ω hω).2.2 t.val.toNNReal
        (Real.toNNReal_le_iff_le_coe.mpr t.property.2)).2 _).le)
  constructor
  · calc
      _=(∑ _i∈Finset.univ.filter (fun i ↦ α ≤ mindActivity (E.observed.path a H ω) i),α) := by simp
      _ ≤ ∑ i∈Finset.univ.filter (fun i ↦ α ≤ mindActivity (E.observed.path a H ω) i),
          mindActivity (E.observed.path a H ω) i :=
        Finset.sum_le_sum (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ ↦ (G.physical H).1 i)
  · have hs:(∑ i,mindActivity (E.observed.path a H ω) i) ≤
        ∑ i,(expConv (E.observed.member a).activity.ν (mindActivity (E.observed.path a 0 ω) i)
          (fun s ↦ target E.observed a s.toNNReal ω i) H+2*C.allowance (.inr (.inl i))) := by
      apply Finset.sum_le_sum
      intro i _
      have hh:=(abs_le.mp ((hc i).2 ⟨H,H.coe_nonneg,le_rfl⟩)).2
      simp only [Real.toNNReal_coe] at hh
      linarith
    rw [Finset.sum_add_distrib,← Finset.mul_sum] at hs
    have hb:=convolution_total ω (fun i ↦ (hc i).1)
    have hn:0 ≤ ∑ i,C.allowance (.inr (.inl i)):=
      Finset.sum_nonneg (fun i _ ↦ (C.allowance_pos _).le)
    linarith

end
end MindFormal.A640SharedReports
