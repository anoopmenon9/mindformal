import MindFormal.Run.A595Trade.EnclosedRace
import MindFormal.Run.A595Trade.CompleteIto
import MindFormal.Tools.A617Transaction.Gaussian

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A617Transaction
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld A595Trade Set
open scoped NNReal symmDiff

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- Qualified-release coupling on the actual path. Every other output is
excluded by its actual guard; both tested outputs qualify. The full score
contrast error, release and earlier marks are bounded on this same path. -/
structure BinaryReleaseCoupling
    (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (a : Fin N) (index : ℕ) (accept refuse : Fin (M a))
    (entry deadline e : ℝ) (D : Ω → ℝ) (ω : Ω) : Prop where
  distinct : accept≠refuse
  enters : entry ≤ r.nativeRelease H ω a false index
  exits : r.nativeRelease H ω a false index ≤ deadline
  horizon : r.nativeRelease H ω a false index ≤ H
  accept_qualifies : 0 ≤ r.nativeGuard H ω a false (r.nativeRelease H ω a false index) accept
  refuse_qualifies : 0 ≤ r.nativeGuard H ω a false (r.nativeRelease H ω a false index) refuse
  rivals : ∀ i, i≠accept → i≠refuse →
    r.nativeGuard H ω a false (r.nativeRelease H ω a false index) i < 0
  contrast : |(r.nativeScore H ω a false (r.nativeRelease H ω a false index) accept-
    r.nativeScore H ω a false (r.nativeRelease H ω a false index) refuse)-D ω| ≤ e
  earlier : ∀ k, k < index → ((r.records H ω a false).val.val k).2 ≠ Sum.inr () →
    ((r.records H ω a false).val.val k).1 < entry

theorem BinaryReleaseCoupling.accepts
    {r : ObservedContinuation μ ℱ (Fin N) M n V Λ J}
    {H : ℝ≥0} {a : Fin N} {index : ℕ} {accept refuse : Fin (M a)}
    {entry deadline e : ℝ} {D : Ω → ℝ} {ω : Ω}
    (hc : BinaryReleaseCoupling r H a index accept refuse entry deadline e D ω)
    (hD : e < D ω) : FirstMark (nativeHistories r H ω) a index accept entry deadline := by
  apply FirstMargin.mark
  let t := r.nativeRelease H ω a false index
  refine ⟨t,t,hc.enters,hc.exits,⟨le_rfl,hc.horizon,?_,hc.accept_qualifies,?_⟩,hc.earlier⟩
  · intro s hs hst
    exact False.elim ((not_lt_of_ge hs) hst)
  · intro s hs i hi hqi
    have he : s=t := le_antisymm hs.2 hs.1
    subst s
    have hir : i=refuse := by
      by_contra hn
      exact (not_lt_of_ge hqi) (hc.rivals i hi hn)
    subst i
    exact ⟨hc.accept_qualifies,by linarith [(abs_le.mp hc.contrast).1]⟩

theorem BinaryReleaseCoupling.refuses
    {r : ObservedContinuation μ ℱ (Fin N) M n V Λ J}
    {H : ℝ≥0} {a : Fin N} {index : ℕ} {accept refuse : Fin (M a)}
    {entry deadline e : ℝ} {D : Ω → ℝ} {ω : Ω}
    (hc : BinaryReleaseCoupling r H a index accept refuse entry deadline e D ω)
    (hD : D ω < -e) : FirstMark (nativeHistories r H ω) a index refuse entry deadline := by
  apply FirstMargin.mark
  let t := r.nativeRelease H ω a false index
  refine ⟨t,t,hc.enters,hc.exits,⟨le_rfl,hc.horizon,?_,hc.refuse_qualifies,?_⟩,hc.earlier⟩
  · intro s hs hst
    exact False.elim ((not_lt_of_ge hs) hst)
  · intro s hs i hi hqi
    have he : s=t := le_antisymm hs.2 hs.1
    subst s
    have hia : i=accept := by
      by_contra hn
      exact (not_lt_of_ge hqi) (hc.rivals i hn hi)
    subst i
    exact ⟨hc.refuse_qualifies,by linarith [(abs_le.mp hc.contrast).2]⟩

theorem BinaryReleaseCoupling.not_accepts
    {r : ObservedContinuation μ ℱ (Fin N) M n V Λ J}
    {H : ℝ≥0} {a : Fin N} {index : ℕ} {accept refuse : Fin (M a)}
    {entry deadline e : ℝ} {D : Ω → ℝ} {ω : Ω}
    (hc : BinaryReleaseCoupling r H a index accept refuse entry deadline e D ω)
    (hD : D ω < -e) : ¬ FirstMark (nativeHistories r H ω) a index accept entry deadline := by
  intro ha
  have hr := hc.refuses hD
  exact hc.distinct (Sum.inl.inj (ha.2.2.1.symm.trans hr.2.2.1))

variable [IsProbabilityMeasure μ]

theorem native_gaussian_bounds
    (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (a : Fin N) (index : ℕ) (accept refuse : Fin (M a))
    (entry deadline e : ℝ) (D : Ω → ℝ) {mean : ℝ} {variance : ℝ≥0}
    (hD : HasLaw D (gaussianReal mean variance) μ) (hDm : Measurable D)
    (hv : variance≠0) (bad : Set Ω) {ε : ℝ} (hb : μ.real bad ≤ ε)
    (hc : ∀ ω, ω ∉ bad → BinaryReleaseCoupling r H a index accept refuse entry deadline e D ω) :
    A617Market.normalCDF ((mean-e)/Real.sqrt variance)-ε ≤
      μ.real {ω | FirstMark (nativeHistories r H ω) a index accept entry deadline} ∧
    μ.real {ω | FirstMark (nativeHistories r H ω) a index accept entry deadline} ≤
      A617Market.normalCDF ((mean+e)/Real.sqrt variance)+ε := by
  apply gaussian_event_bounds hD hDm hv hb
  · intro ω hω
    by_cases hbad : ω ∈ bad
    · exact Or.inr hbad
    · exact Or.inl ((hc ω hbad).accepts hω)
  · intro ω hω
    by_cases hbad : ω ∈ bad
    · exact Or.inr hbad
    · exact Or.inl (le_of_not_gt (fun hlt ↦ (hc ω hbad).not_accepts hlt hω))

theorem native_gaussian_error
    (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (a : Fin N) (index : ℕ) (accept refuse : Fin (M a))
    (entry deadline e : ℝ) (he : 0 ≤ e) (D : Ω → ℝ) {mean : ℝ} {variance : ℝ≥0}
    (hD : HasLaw D (gaussianReal mean variance) μ) (hDm : Measurable D)
    (hv : variance≠0) (bad : Set Ω) {ε : ℝ} (hb : μ.real bad ≤ ε)
    (hc : ∀ ω, ω ∉ bad → BinaryReleaseCoupling r H a index accept refuse entry deadline e D ω) :
    |μ.real {ω | FirstMark (nativeHistories r H ω) a index accept entry deadline}-
        A617Market.normalCDF (mean/Real.sqrt variance)| ≤
      min 1 (ε+A617Market.normalCDF ((e-mean)/Real.sqrt variance)-
        A617Market.normalCDF ((-e-mean)/Real.sqrt variance)) := by
  apply gaussian_event_error hD hDm hv he hb
  intro ω hω
  by_cases hbad : ω ∈ bad
  · exact Or.inl hbad
  · right
    by_contra hstrip
    have hlarge : e < |D ω| := lt_of_not_ge hstrip
    rcases (lt_abs.mp hlarge) with hpos | hneg
    · have ha := (hc ω hbad).accepts hpos
      have hp : 0 < D ω := he.trans_lt hpos
      simp only [mem_symmDiff,mem_ofPred_eq,ha,hp,not_true_eq_false,
        and_false,or_self] at hω
    · have hn := (hc ω hbad).not_accepts (by linarith : D ω < -e)
      have hp : ¬0 < D ω := by linarith
      simp only [mem_symmDiff,mem_ofPred_eq,hn,hp,false_and,or_false] at hω

end
end MindFormal.A617Transaction
