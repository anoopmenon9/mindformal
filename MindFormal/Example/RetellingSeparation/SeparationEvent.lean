import MindFormal.Example.RetellingSeparation.PermutationInstance
import MindFormal.Example.RetellingSeparation.FirstFamily
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory ContentPermutation
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def suiteUse : Fin 7 → Use := ![.original,.replacement,.none,.original,.none,.original,.switched]
def suiteQuery : Fin 7 → Bool := ![false,false,false,true,true,false,false]
def suiteHigh (i : Fin 7) : Bool := i==6
def suiteStart (i : Fin 7) : PhysicalState 15 1 Unit Unit :=
  if i=5 then Symmetric.preparation else preparation

variable {Ω : Type*} [MeasurableSpace Ω]
def suiteExperiment (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (i : Fin 7) :=
  experiment s hs G hG (suiteUse i) (suiteQuery i) (suiteHigh i) (suiteStart i)

theorem separation_joint_event (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) {failure : ℝ} (hf : 0 < failure) (hf1 : failure < 1 / 10) :
    let s := noiseSize failure
    let hs := noiseSize_positive hf hf1
    let E := suiteExperiment s hs G hG
    let P := experiment s hs G hG Use.original false false Symmetric.preparation
    ∃ good : Set Ω,MeasurableSet good ∧ 1-failure ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        (∀ i,(E i).own.data.toPhysicalNoiseData.Good ω ∧
          (∀ t ≤ horizon,∀ c,|((E i).supportHistory ω).driver t c| ≤ innovationAllowance) ∧
          ∀ t ≤ horizon,∀ c,((E i).supportHistory ω).driver t c=originalInnovation G s t ω c) ∧
        ∀ swap,
          (permutedSeparationExperiment s hs G hG swap).own.data.toPhysicalNoiseData.Good ω ∧
          ∀ t ≤ horizon,((permutedSeparationExperiment s hs G hG swap).supportHistory ω).driver t=
            state (separationPermutation swap) ((P.supportHistory ω).driver t) := by
  dsimp only
  let s := noiseSize failure
  let hs := noiseSize_positive hf hf1
  let E := suiteExperiment s hs G hG
  let P := experiment s hs G hG Use.original false false Symmetric.preparation
  let Q := permutedSeparationExperiment s hs G hG
  let := G.probability
  obtain ⟨base,hm,hp,hbase⟩ := joint_run_event G hG hf hf1 suiteUse suiteQuery suiteHigh suiteStart
  have hae : ∀ᵐ ω ∂G.μ,∀ swap,
      (Q swap).own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ≤ horizon,∀ c,(Q swap).ownPath t ω c=
          originalInnovation (permutedGround G (sourcePermutation (separationPermutation swap))) s
            t ω c := by
    apply ae_all_iff.mpr
    intro swap
    filter_upwards [physicalBrownian_good_ae (Q swap).own.data.toPhysicalNoiseData,
      permuted_own_innovations s hs G hG swap] with ω h1 h2
    exact ⟨h1,h2⟩
  obtain ⟨good,hgm,hsub,hgood,hgp⟩ := finite_certificate_event G.μ base hm hp
    (fun _ : Fin 0 ↦ (∅:Set Ω)) (fun _ ↦ (0:ℝ)) (by intro i; exact i.elim0) hae
  simp only [Finset.sum_const_zero,add_zero] at hgp
  refine ⟨good,hgm,?_,?_⟩
  · simpa using (le_trans (sub_le_sub_left (min_le_right (1:ℝ) failure) 1) hgp)
  · intro ω hω
    refine ⟨hbase ω (hsub hω),?_⟩
    intro swap
    have hq := (hgood ω hω).1 swap
    refine ⟨hq.1,?_⟩
    intro t ht
    funext c
    rw [(Q swap).own_driver_eq hq.1,hq.2 t ht c,innovation_permutation]
    have hP := (hbase ω (hsub hω) 5).2.2 t ht
    change ∀ c,(P.supportHistory ω).driver t c=originalInnovation G s t ω c at hP
    exact (hP (coord (separationPermutation swap) c)).symm
end
end MindFormal.RetellingSeparation
