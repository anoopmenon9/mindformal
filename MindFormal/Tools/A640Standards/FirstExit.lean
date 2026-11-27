import Mathlib

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Standards.FirstExit
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal

/-- First outward failure, including infinity for an empty failure set.
The original tests determine endpoint membership and allow reentry. -/
def outward (passes : ℝ≥0 → Prop) : ℝ≥0∞ :=
  sInf {x | ∃ l : ℝ≥0, 0 < l ∧ ¬ passes l ∧ x=(l : ℝ≥0∞)}

theorem all_eq_inf {K : Type*} (passes : K → ℝ≥0 → Prop) :
    outward (fun l ↦ ∀ k, passes k l) = ⨅ k, outward (passes k) := by
  classical
  apply le_antisymm
  · apply le_iInf
    intro k
    apply le_sInf
    rintro x ⟨l,hl,hfail,rfl⟩
    exact sInf_le ⟨l,hl,fun h ↦ hfail (h k),rfl⟩
  · apply le_sInf
    rintro x ⟨l,hl,hfail,rfl⟩
    obtain ⟨k,hk⟩ := not_forall.mp hfail
    exact (iInf_le (fun k ↦ outward (passes k)) k).trans (sInf_le ⟨l,hl,hk,rfl⟩)

theorem no_failure (passes : ℝ≥0 → Prop) (h : ∀ l, 0 < l → passes l) :
    outward passes=⊤ := by
  have he : {x | ∃ l : ℝ≥0, 0 < l ∧ ¬ passes l ∧ x=(l : ℝ≥0∞)} = ∅ := by
    ext x
    simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false,not_exists]
    rintro l ⟨hl,hn,_⟩
    exact hn (h l hl)
  rw [outward,he,sInf_empty]

/-- The whole inside segment is required, rather than an endpoint sample. -/
theorem bracket (passes : ℝ≥0 → Prop) (L U : ℝ≥0)
    (inside : ∀ l, 0 < l → l < L → passes l) (hU : 0 < U) (outside : ¬ passes U) :
    (L : ℝ≥0∞) ≤ outward passes ∧ outward passes ≤ U := by
  constructor
  · apply le_sInf
    rintro x ⟨l,hl,hfail,rfl⟩
    exact_mod_cast (le_of_not_gt (fun hn ↦ hfail (inside l hl hn)))
  · exact sInf_le ⟨U,hU,outside,rfl⟩

theorem immediate (passes : ℝ≥0 → Prop)
    (near : ∀ δ : ℝ≥0, 0 < δ → ∃ l : ℝ≥0, 0 < l ∧ l < δ ∧ ¬ passes l) :
    outward passes=0 := by
  by_contra hn
  obtain ⟨δ,hδ,hd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
    (pos_iff_ne_zero.mpr hn)
  have hd0 : 0 < δ := by exact_mod_cast hδ
  obtain ⟨l,hl,hld,hfail⟩ := near δ hd0
  have he : outward passes ≤ (l : ℝ≥0∞) := sInf_le ⟨l,hl,hfail,rfl⟩
  exact (not_lt_of_ge he) ((by exact_mod_cast hld : (l : ℝ≥0∞) < δ).trans hd)

/-- A nonzero derivative of a vector equality forces its first failure
at zero. No sign convention for the equality residual is needed. -/
theorem equality_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (v : F) (hf : HasDerivAt f v 0) (hv : v ≠ 0) (h0 : f 0 = 0) :
    f 0=0 ∧ outward (fun l ↦ f l=0)=0 := by
  refine ⟨h0,immediate _ ?_⟩
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhdsWithin_iff.mp (hf.eventually_ne (c := 0) hv)
  intro δ hδ
  let l : ℝ := min ((δ : ℝ)/2) (r/2)
  have hl : 0 < l := lt_min (half_pos (show (0 : ℝ) < δ from hδ)) (half_pos hr)
  have hld : l < δ := (min_le_left _ _).trans_lt
    (half_lt_self (show (0 : ℝ) < δ from hδ))
  have hlr : l < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  refine ⟨⟨l,hl.le⟩,hl,hld,?_⟩
  change f l ≠ 0
  exact hball ⟨by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hl] using hlr,
    by simpa using hl.ne'⟩

/-- A finite family of positive continuous margins has a common positive
survival interval. This is not a statement about a supplied noise tube. -/
theorem positive_margins {K : Type*} [Finite K] (G : K → ℝ → ℝ)
    (hc : ∀ k, ContinuousAt (G k) 0) (hp : ∀ k, 0 < G k 0) :
    ∃ r > 0, ∀ l ∈ Ico (0 : ℝ) r, ∀ k, 0 < G k l := by
  have he : ∀ᶠ l in 𝓝 (0 : ℝ), ∀ k, 0 < G k l :=
    eventually_all.mpr (fun k ↦ (hc k).eventually (lt_mem_nhds (hp k)))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨r,hr,fun l hl ↦ hb ?_⟩
  simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hl.1] using hl.2

theorem tangent_counterexample :
    HasDerivAt (fun l : ℝ ↦ l^2) 0 0 ∧
      outward (fun l ↦ (l : ℝ)^2=0)=0 := by
  have hd : HasDerivAt (fun l : ℝ ↦ l^2) 0 0 := by
    convert hasDerivAt_pow 2 (0 : ℝ) using 1; norm_num
  refine ⟨hd,immediate _ ?_⟩
  intro δ hδ
  refine ⟨δ/2,half_pos hδ,half_lt_self hδ,?_⟩
  exact ne_of_gt (sq_pos_of_pos (show (0 : ℝ) < (δ/2 : ℝ≥0) from half_pos hδ))

/-- Differentiate an actual local zero curve. The chain derivative is
obtained from the full two-variable derivative, not postulated. -/
theorem simple_root_derivative (G : ℝ × ℝ → ℝ) (root : ℝ → ℝ)
    {d a b v : ℝ} (ha : a ≠ 0) (hr : HasDerivAt root v d)
    (hG : HasFDerivAt G
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b) (root d, d))
    (zero : ∀ᶠ z in 𝓝 d, G (root z, z) = 0) : v= -b/a := by
  have hc := hG.comp_hasDerivAt (f := fun z ↦ (root z,z)) d
    (hr.prodMk (hasDerivAt_id d))
  have hz : HasDerivAt (fun z ↦ G (root z,z)) 0 d :=
    (hasDerivAt_const d (0 : ℝ)).congr_of_eventuallyEq zero
  have he := hc.unique hz
  simp only [add_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',smul_eq_mul] at he
  apply (eq_div_iff ha).mpr
  nlinarith

end
end MindFormal.A640Standards.FirstExit
