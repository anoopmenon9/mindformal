import MindFormal.Chapters.Ch12.SharedSupportRepresentation
import MindFormal.Example.A617Judgment.SupportReadIntervals
import MindTag
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory ProbabilityTheory Episodes Matrix SupportLearning
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]

omit [NeZero d]

/-- 15.9.56; L620. The separately scoped native SH4 transfer supplementing
the retained SH5 ratio, cycle, clipping and scale results. P: the full S12
two-element native family, any finite description battery, one common
nonnegative-delivery curriculum, one zero initial state, and the original
finite Brownian ground and curriculum clock. H: the strict finite SH4
acquisition/blank/read certificate, evaluated on the computed averaged
block, including its salience branch; no acquired native bank, successful
event, native enclosure, reset or response is a premise. C: one measurable
original event pays occupation and every training/blank/query innovation
once per run without independence, derives acquisition and live slow caps,
and encloses every native activity and score throughout the query. The
full comparison pool and clipped target use the same acquired supports in
every presentation, with equal external input at offered ports and the
specified background. Every calibrated nondecreasing instrument therefore
has the displayed native read interval. All II and both III writers remain
live; input-dependent positive activity noise is retained. This likelihood
transfer asserts no action winner, unconditional SH4 reachability theorem,
or ratio identity for arbitrary noisy means. -/
@[clause "15.9" 56]
theorem result_15_9_56_L620 {F : Type*} [Fintype F]
    (P : Parameters d) (D : Curriculum P)
    (B : EquationGround Ω (Coord d)) (hB : CompletedEquationGround B) (Htotal : ℝ≥0)
    (Q : Generator (Fin d)) (hir : Q.Irreducible) (π : Fin d → ℝ)
    (hπ : π ᵥ* Q.Q = 0) (hπ1 : ∑ i, π i = 1)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i)
    (clock : ClockRealization B q (Q.markLaw q hq hcap))
    (T Lb H : ℝ≥0) (hT : 0 < T) (hLb : 0 < Lb) (hH : 0 < H)
    (htotal : T + Lb + H ≤ Htotal) (K : ℕ) (hTK : (T : ℝ) < K)
    (initial : Fin d) (M : F → Finset (Fin d)) (background : F → ℝ)
    (hb : ∀ k, 0 ≤ background k) (C : AcquisitionCertificate P D Q π T)
    (J : ∀ k, ReadCertificate P D Q π T Lb H (background k) C) :
    let W := fun k ↦ P.programWorld B q (Q.markLaw q hq hcap) clock D K
      (show 0 < (T : ℝ) from hT) hTK Lb initial (M k) (hb k)
    let E := fun k ↦ P.experimentWorld B hB Htotal (W k)
    (∀ i,0 < C.support i) ∧
    (∀ k,pool P.activity.σ ((J k).raw (M k))=
      P.R*(P.activity.σ/P.R+background k+∑ i ∈ M k,C.support i)) ∧
    (∀ k i,(J k).target (M k) (optionPort i)=if i ∈ M k then
      max (C.support i/(P.activity.σ/P.R+background k+∑ j ∈ M k,C.support j)-
        P.activity.g) 0 else 0) ∧
    ∃ A : Set Ω,MeasurableSet A ∧
      1-min 1 (∑ k,(J k).failure q (M k)) ≤ B.μ.real A ∧
      ∀ ω ∈ A,∀ k,(J k).NativeRead (E k) (M k) ω ∧
        ∀ f : ℝ → ℝ,Monotone f → ∀ t ∈ Icc (0 : ℝ) H,∀ i,
          f (max ((J k).curve (M k) t i-(J k).activityError) 0) ≤
            f (mindActivity (((E k).supportHistory ω).state (T+Lb+t)) i) ∧
          f (mindActivity (((E k).supportHistory ω).state (T+Lb+t)) i) ≤
            f ((J k).curve (M k) t i+(J k).activityError) := by
  intro W E
  refine ⟨C.support_pos,fun k ↦ (J k).complete_pool (M k),
    fun k i ↦ (J k).target_option (M k) i,?_⟩
  obtain ⟨A,hm,hprob,hg⟩ := P.native_read_battery D B hB Htotal Q hir π hπ hπ1
    q hq hcap clock T Lb H hT hLb hH htotal K hTK initial M background hb C J
  exact ⟨A,hm,hprob,fun ω hω k ↦ ⟨hg ω hω k,
    fun f hf t ht i ↦ (hg ω hω k).read_interval f hf t ht i⟩⟩

end
end MindFormal.A617Judgment
