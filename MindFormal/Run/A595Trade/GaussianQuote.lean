import MindFormal.Run.A595Trade.Receipts
import MindFormal.Tools.A595Trade.GaussianDensity
import MindFormal.Tools.GroupsWorld.CertifiedWaiting
set_option linter.style.header false

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set
open scoped NNReal
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

/-- The actual native output set, including every output rival and no
nonoutput content. Its cardinality is J in TR3.2. -/
abbrev QuotingOutput
    (r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (a : Fin N) := {i : Fin (M a) // (r.member a).reads.outputs i = true}

omit [IsProbabilityMeasure μ] in
/-- A qualified action label belongs to the actual output subtype. The
native mask excludes nonoutputs without a Gaussian or error assumption. -/
theorem native_qualified_output
    (r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (ω : Ω) (a : Fin N) (t : ℝ) (i : Fin (M a))
    (hq : 0 ≤ r.nativeGuard H ω a false t i) :
    (r.member a).reads.outputs i = true := by
  cases hi : (r.member a).reads.outputs i with
  | false =>
    have hmask : r.nativeGuard H ω a false t i = -1 := by
      simp [GroupsWorld.ObservedContinuation.nativeGuard, PhysicalNativeReads.guards, hi]
    rw [hmask] at hq
    norm_num at hq
  | true => rfl

/-- The coupling is on the actual complete path and its actual residual
release. Qualification is a calibrated guard read; the score allowance
includes every actual output and requires no score approximation for
nonoutputs. Earlier eligible marks and the entry/deadline are part of
this same certificate, rather than an independent redraw. -/
structure ReleaseCoupling
    (r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (a : Fin N) (index : ℕ) (entry deadline threshold d : ℝ)
    (Z : Ω → QuotingOutput r a → ℝ) (ω : Ω) : Prop where
  enters : entry ≤ r.nativeRelease H ω a false index
  exits : r.nativeRelease H ω a false index ≤ deadline
  horizon : r.nativeRelease H ω a false index ≤ H
  qualifies : ∀ i : QuotingOutput r a, threshold + d ≤ Z ω i →
    0 ≤ r.nativeGuard H ω a false (r.nativeRelease H ω a false index) i.val
  scores : ∀ i : QuotingOutput r a,
    |r.nativeScore H ω a false (r.nativeRelease H ω a false index) i.val - Z ω i| ≤ d
  earlier : ∀ k, k < index → ((r.records H ω a false).val.val k).2 ≠ Sum.inr () →
    ((r.records H ω a false).val.val k).1 < entry

omit [IsProbabilityMeasure μ] in
theorem ReleaseCoupling.margin
    {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J}
    {H : ℝ≥0} {a : Fin N} {index : ℕ} {entry deadline threshold d : ℝ}
    {Z : Ω → QuotingOutput r a → ℝ} {ω : Ω}
    (hc : ReleaseCoupling r H a index entry deadline threshold d Z ω)
    (hd : 0 < d) (j : QuotingOutput r a) (hz : Z ω ∈ releaseBox j threshold d) :
    FirstMargin r H ω a index j.val entry deadline := by
  let t := r.nativeRelease H ω a false index
  have hw := hz j (mem_univ j)
  simp only [releaseCenter, ite_true] at hw
  have hq : 0 ≤ r.nativeGuard H ω a false t j.val := hc.qualifies j (by linarith [hw.1])
  refine ⟨t, t, hc.enters, hc.exits, ?_, hc.earlier⟩
  refine ⟨le_rfl, hc.horizon, ?_, hq, ?_⟩
  · intro s hs hst
    exact False.elim ((not_lt_of_ge hs) hst)
  · intro s hs i hij hqi
    have hst : s = t := le_antisymm hs.2 hs.1
    subst s
    let output : QuotingOutput r a := ⟨i, native_qualified_output r H ω a t i hqi⟩
    have hne : output ≠ j := fun he ↦ hij (congrArg Subtype.val he)
    have hi := hz output (mem_univ output)
    simp only [releaseCenter, hne, ite_false] at hi
    have hjscore := (abs_le.mp (hc.scores j)).1
    have hiscore := (abs_le.mp (hc.scores output)).2
    exact ⟨hq, by dsimp only [t, output] at *; linarith [hw.1, hi.2]⟩

theorem gaussian_native_quote
    (r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (a : Fin N) (index : ℕ) (entry deadline threshold : ℝ)
    (Z : Ω → QuotingOutput r a → ℝ) (hZ : Measurable Z)
    (mean eigen : QuotingOutput r a → ℝ)
    (U : EuclideanSpace ℝ (QuotingOutput r a) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (QuotingOutput r a))
    (hlaw : μ.map Z = volume.withDensity (fun x ↦
      ENNReal.ofReal (spectralGaussianDensity mean eigen U x)))
    (j : QuotingOutput r a) {d bμ vmin vmax ε : ℝ} (hd : 0 < d) (hb : 0 ≤ bμ)
    (hm : ∀ i, |mean i| ≤ bμ) (hv : 0 < vmin)
    (he : ∀ i, vmin ≤ eigen i ∧ eigen i ≤ vmax)
    (bad : Set Ω) (hbad : μ.real bad ≤ ε)
    (hc : ∀ ω, ω ∉ bad → ReleaseCoupling r H a index entry deadline threshold d Z ω) :
    max 0 (gaussianBoxLower (Fintype.card (QuotingOutput r a)) threshold d bμ vmin vmax - ε) ≤
      μ.real {ω | FirstMark (nativeHistories r H ω) a index j.val entry deadline} := by
  have hbox := gaussian_box_probability μ Z hZ mean eigen U hlaw j (ω := threshold) hd hb hm hv he
  have hsub : Z ⁻¹' releaseBox j threshold d ⊆
      {ω | FirstMark (nativeHistories r H ω) a index j.val entry deadline} ∪ bad := by
    intro ω hω
    by_cases hb : ω ∈ bad
    · exact Or.inr hb
    · exact Or.inl ((hc ω hb).margin hd j hω).mark
  have hm' := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le (μ := μ) _ _)
  exact max_le measureReal_nonneg (by linarith)

end
end MindFormal.A595Trade
