import MindFormal.Chapters.Ch17.A640Standards.TippingBar
import MindFormal.Chapters.Ch17.A640Standards.GameLimits
import MindFormal.Chapters.Ch17.A640Standards.Battery
import MindFormal.Tools.A640Standards.ResponseContinuity
import MindFormal.Tools.A640Standards.AffineExit

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace Tipping

theorem high_load_strictAnti {N g W I : ℝ} (hN : 0 < N) (hg : 0 < g) (hW : 0 < W)
    (hcue : I < N * g * W * (1 - N * g)) :
    StrictAntiOn (barLoad N g W I) (Ici (fold N g W I)) := by
  have hf := (width hN hg hW hcue).2.2
  have hq := (radical hN hg hW hcue).1
  have hqp : 0<Q N g W I := lt_trans (by positivity) (radical hN hg hW hcue).2
  intro x hx y hy hxy
  have hx0 : 0<g+x := add_pos hg (hf.trans_le hx)
  have hy0 : 0<g+y := add_pos hg (hf.trans_le hy)
  have hqx : Q N g W I≤N*W*(g+x) := by
    have hh : Q N g W I/(N*W)≤g+x := by
      change Q N g W I/(N*W)-g ≤ x at hx
      linarith
    simpa only [mul_comm] using (div_le_iff₀ (mul_pos hN hW)).mp hh
  have hqy : Q N g W I<N*W*(g+y) := by
    have hh : Q N g W I/(N*W)<g+y := by
      change Q N g W I/(N*W)-g ≤ x at hx
      linarith
    simpa only [mul_comm] using (div_lt_iff₀ (mul_pos hN hW)).mp hh
  have hp : (Q N g W I)^2 < (N*W*(g+x))*(N*W*(g+y)) := by
    nlinarith [mul_pos (sub_pos.mpr hqy) hqp,
      mul_nonneg (sub_nonneg.mpr hqx) (mul_pos (mul_pos hN hW) hy0).le]
  have hn : 0<N^2*W*(g+x)*(g+y)-(N*g*W-I) := by
    have hh : 0<W*(N^2*W*(g+x)*(g+y)-(N*g*W-I)) := by nlinarith
    exact (mul_pos_iff_of_pos_left hW).mp hh
  have he : barLoad N g W I x-barLoad N g W I y=
      (y-x)*(N^2*W*(g+x)*(g+y)-(N*g*W-I))/((g+x)*(g+y)) := by
    unfold barLoad
    field_simp
    ring
  have hh := div_pos (mul_pos (sub_pos.mpr hxy) hn) (mul_pos hx0 hy0)
  linarith

/-- SM3.10–11 use the original quadratic's roots. The intervening
read cutoff is computed before any native sweep is transferred. -/
@[clause "19.63" 6]
theorem result_read_preemption_19_63_6_L641 {N g W I read : ℝ}
    (hN : 0 < N) (hg : 0 < g) (hW : 0 < W)
    (hcue : I < N * g * W * (1 - N * g))
    (hr : fold N g W I < read)
    (hs : read < symRootHigh N I W (enter N g I) g) :
    leave N g W I-enter N g I=(Q N g W I-N*g*W)^2/(g*W) ∧
    0<fold N g W I ∧
    enter N g I<barLoad N g W I read ∧
    barLoad N g W I read<leave N g W I ∧
    symRootHigh N I W (barLoad N g W I read) g=read ∧
    StrictAntiOn (barLoad N g W I) (Ici (fold N g W I)) := by
  obtain ⟨hw,_,hf⟩ := width hN hg hW hcue
  obtain ⟨hl,hu⟩ := bar_between hN hg hW hcue hr hs
  exact ⟨hw,hf,hl,hu,bar_upper_root hN hg hW hcue hr,
    high_load_strictAnti hN hg hW hcue⟩

/-- SM3.11: if a positive read bar lies below the comparison fold,
every activity at or above that fold passes the bar, every activity below
the bar fails, and zero fails. This elementary ordering needs no fold holds. -/
@[clause "19.63" 6]
theorem result_below_fold_19_63_6_L641 {N g W I read : ℝ}
    (hr : 0 < read) (hf : read < fold N g W I) :
    (∀ x,fold N g W I≤x → read≤x) ∧
      (∀ x,x<read → ¬ read≤x) ∧
      ¬ read≤(0 : ℝ) := by
  exact ⟨fun _ hx ↦ hf.le.trans hx,fun _ hx ↦ not_le.mpr hx,not_le.mpr hr⟩

end Tipping

/-- A fold inherits first failure only from the complete test on the
entire preceding path and the actual reached branch. Reentry is allowed. -/
@[clause "19.63" 6]
theorem result_fold_first_19_63_6_L641 (passes : ℝ≥0 → Prop) (fold : ℝ≥0)
    (inside : ∀ l, 0 < l → l < fold → passes l)
    (outside : ∀ δ : ℝ≥0,0<δ → ∃ l,fold<l ∧ l<fold+δ ∧ ¬ passes l) :
    FirstExit.outward passes=(fold : ℝ≥0∞) := by
  apply le_antisymm
  · by_contra hn
    obtain ⟨b,hb,hout⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_of_not_ge hn)
    have hfb : fold<b := by exact_mod_cast hb
    obtain ⟨l,hfl,hlb,hfail⟩ := outside (b-fold) (tsub_pos_iff_lt.mpr hfb)
    have hlb' : l<b := by simpa only [add_tsub_cancel_of_le hfb.le] using hlb
    have he : FirstExit.outward passes≤(l : ℝ≥0∞) :=
      sInf_le ⟨l,(show 0≤fold from fold.property).trans_lt hfl,hfail,rfl⟩
    exact (not_lt_of_ge he) ((by exact_mod_cast hlb' : (l : ℝ≥0∞)<b).trans hout)
  · apply le_sInf
    rintro x ⟨l,hl,hfail,rfl⟩
    exact_mod_cast (le_of_not_gt (fun h ↦ hfail (inside l hl h)))

/-- Physical sweep separation pays both transition locations. Separate
retention, transition and ensuing-read events in both directions are
intersected below; no infinite noisy residence is asserted. -/
@[clause "19.63" 6]
theorem result_sweep_width_19_63_6_L641
    {entry loss actualEntry actualLoss eEntry eLoss : ℝ}
    (he : |actualEntry - entry| ≤ eEntry) (hl : |actualLoss - loss| ≤ eLoss) :
    loss-entry-eEntry-eLoss≤actualLoss-actualEntry := by
  obtain ⟨he₁,he₂⟩ := abs_le.mp he
  obtain ⟨hl₁,hl₂⟩ := abs_le.mp hl
  linarith

/-- SM3.10-11: under a probability measure, measurable complete records
converging in measure give convergent probabilities for a measurable test
whose frontier has zero limiting-record mass. The record space is a
second-countable metric Borel space; no infinite noisy residence is inferred. -/
@[clause "19.63" 6]
theorem result_continuity_19_63_6_L641
    {Ω R : Type*} [MeasurableSpace Ω] [MetricSpace R] [MeasurableSpace R]
    [BorelSpace R] [SecondCountableTopology R]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (records : ℕ → Ω → R) (limit : Ω → R) (hm : ∀ k, Measurable (records k))
    (hc : TendstoInMeasure μ records atTop limit)
    (test : Set R) (ht : MeasurableSet test)
    (boundary : (μ.map limit) (frontier test) = 0) :
    Tendsto (fun k ↦ μ.real ((records k) ⁻¹' test)) atTop
      (nhds (μ.real (limit ⁻¹' test))) :=
  record_test_probability_continuity μ records limit hm hc test ht boundary

end
end MindFormal.A640Standards
