import MindFormal.Tools.A735HeldSurvival.Passage
import MindFormal.Tools.A735HeldSurvival.Cosine
import MindFormal.Tools.A735HeldSurvival.LawDensity
import MindFormal.Tools.A699Shared.ReflectedProbability
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! G21, the density of the driftless reflected first passage. The unit
reflected Brownian path from rest hits a positive level at a time whose
distribution function is the odd-cosine series, differentiable with
continuous derivative on `(0, ∞)`; its law is therefore absolutely
continuous. -/

namespace MindFormal.A735HeldSurvival
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open MindFormal.A699Shared MindFormal.BrownianAbsorption
open scoped NNReal ENNReal

theorem globalScalar_congr {ν : ℝ≥0} {T start : ℝ} {w₁ w₂ : ℝ≥0 → ℝ} (h : w₁ = w₂)
    (h₁ : Continuous w₁) (h₂ : Continuous w₂) :
    globalScalar ν T start w₁ h₁ = globalScalar ν T start w₂ h₂ := by
  subst h
  rfl

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

omit mΩ in
theorem unit_hit_iff (hc : ∀ ω, Continuous fun t ↦ B () t ω) (l : ℝ) (s : ℝ≥0) (ω : Ω) :
    heldHit 0 0 1 B hc l ω ≤ s ↔ ω ∈ reflectedHit (B ()) hc s l := by
  have he : heldGlobal 0 0 1 B hc = fun t ω ↦ reflectedBrownianPath 0 (fun s ↦ B () s ω)
      (hc ω) t := by
    funext t ω
    unfold heldGlobal reflectedBrownianPath
    rw [globalScalar_congr (w₂ := fun s ↦ B () s ω) (funext fun s ↦ one_mul _)]
  unfold heldHit
  rw [levelHit_le_iff (heldGlobal_continuous hc 0 0 1 ω), he]
  rfl

/-- The distribution function of the unit reflected passage: `1 - S(ℓ(s,l))`. -/
theorem unit_hit_cdf (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) {l : ℝ} (hl : 0 < l) {s : ℝ} (hs : 0 < s) :
    μ.real {ω | heldTime 0 0 1 B hc l ω ≤ s} = 1 - survivalSeries (ell s l) := by
  have hnull := (held_passage_law hB hc 0 0 (ς := 1) one_ne_zero hl).1
  have hae : {ω | heldTime 0 0 1 B hc l ω ≤ s} =ᵐ[μ]
      reflectedHit (B ()) hc s.toNNReal l := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with ω hω
    apply propext
    rw [← unit_hit_iff hc l]
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (show heldHit 0 0 1 B hc l ω ≠ ⊤ from hω)
    rw [heldTime, ← ht, WithTop.untopD_coe, WithTop.coe_le_coe, ← NNReal.coe_le_coe,
      Real.coe_toNNReal _ hs.le]
  rw [measureReal_congr hae, reflected_zero_passage_probability hB hc]
  simp only [reflectedZeroPassage, not_le.mpr hl, ite_false, Real.coe_toNNReal _ hs.le,
    not_le.mpr hs]

theorem unit_cdf_hasDerivAt {l : ℝ} (hl : 0 < l) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s ↦ 1 - survivalSeries (ell s l))
      (-(survivalDeriv (ell s l) * (Real.pi ^ 2 / (8 * l ^ 2)))) s := by
  have he : HasDerivAt (fun s ↦ ell s l) (Real.pi ^ 2 / (8 * l ^ 2)) s := by
    have h := (hasDerivAt_id s).const_mul (Real.pi ^ 2 / (8 * l ^ 2))
    convert h using 1
    · funext x
      simp only [ell, id_eq]
      field_simp
    · simp
  have hd := ((survivalSeries_hasDerivAt (ell_pos hs hl)).comp s he).const_sub 1
  simp only [Function.comp_def] at hd
  exact hd

/-- The unit reflected passage time from rest has an absolutely continuous law. -/
theorem unit_hit_ac (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) {l : ℝ} (hl : 0 < l) :
    μ.map (heldTime 0 0 1 B hc l) ≪ volume := by
  have hY := heldTime_measurable hB hc 0 0 1 l
  apply law_ac_of_local hY
  · have he : {ω | heldTime 0 0 1 B hc l ω ≤ 0} ⊆ {ω | heldHit 0 0 1 B hc l ω = ⊤} := by
      intro ω hω
      by_contra hne
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
      have ht0 : t = 0 := by
        have h1 : (((heldHit 0 0 1 B hc l ω).untopD 0 : ℝ≥0) : ℝ) ≤ 0 := hω
        rw [← ht, WithTop.untopD_coe] at h1
        exact le_antisymm (by exact_mod_cast h1) bot_le
      have hle : heldHit 0 0 1 B hc l ω ≤ (0 : ℝ≥0) := by rw [← ht, ht0]
      rw [unit_hit_iff hc l] at hle
      obtain ⟨u, hu, hh⟩ := hle
      have hu0 : u = 0 := le_antisymm hu bot_le
      rw [hu0, reflectedBrownianPath_zero le_rfl] at hh
      exact (not_le.mpr hl) hh
    exact measure_mono_null he (held_passage_law hB hc 0 0 (ς := 1) one_ne_zero hl).1
  · intro ε b hε hεb
    refine ⟨_, law_restrict_density hY hεb (F := fun s ↦ 1 - survivalSeries (ell s l))
      (fun s hs ↦ unit_hit_cdf hB hc hl (hε.trans_le hs.1))
      (fun t ht ↦ unit_cdf_hasDerivAt hl (hε.trans_le ht.1)) ?_⟩
    have hcont : ContinuousOn (fun t ↦ ell t l) (Icc ε b) := by
      unfold ell
      fun_prop
    have hmap : MapsTo (fun t ↦ ell t l) (Icc ε b) (Ioi 0) := fun t ht ↦
      ell_pos (hε.trans_le ht.1) hl
    exact ((survivalDeriv_continuousOn.comp hcont hmap).mul continuousOn_const).neg

end
end MindFormal.A735HeldSurvival
