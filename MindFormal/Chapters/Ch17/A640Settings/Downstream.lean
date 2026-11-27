import MindFormal.Run.A640Settings.Downstream
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Settings
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- MS1.2, using the two entire native continuations. Every transformed
rival is charged, clipping is tested explicitly, and I retains both
original innovations and the ordinary activity-floor terms. The positive
kernel comparison has its separately charged 2b errors. -/
@[clause "19.64" 3]
theorem result_19_64_3_L646 (hi lo : PhysicalGlobalData N n T Λ) (i : Fin N)
    (hg : hi.data.activity.g=lo.data.activity.g) {t : ℝ} (ht : 0 ≤ t) :
    (let Z := assembledInputs lo.data (lo.input t) (lo.pulse t) (lo.state t)
     let Z' := assembledInputs hi.data (hi.input t) (hi.pulse t) (hi.state t)
     let P := pool lo.data.activity.σ Z
     let P' := pool hi.data.activity.σ Z'
     Z' i/P'-Z i/P = ((P-Z i)*(Z' i-Z i)-Z i*((hi.data.activity.σ-lo.data.activity.σ)+
       ∑ j ∈ Finset.univ.erase i, (Z' j-Z j)))/(P*P')) ∧
    (let Z := assembledInputs lo.data (lo.input t) (lo.pulse t) (lo.state t)
     let Z' := assembledInputs hi.data (hi.input t) (hi.pulse t) (hi.state t)
     let P := pool lo.data.activity.σ Z
     let P' := pool hi.data.activity.σ Z'
     lo.target i t < hi.target i t ↔ P*(Z' i-Z i)>Z i*(P'-P) ∧ hi.data.activity.g<Z' i/P') ∧
    ((mindActivity (hi.state t) i-mindActivity (lo.state t) i)-
      (mindActivity (hi.state 0) i-mindActivity (lo.state 0) i) =
      ((∫ s in (0:ℝ)..t, hi.data.activity.ν*(hi.target i s-mindActivity (hi.state s) i))-
       (∫ s in (0:ℝ)..t, lo.data.activity.ν*(lo.target i s-mindActivity (lo.state s) i)))+
      ((hi.driver t.toNNReal (.inr (.inl i))-hi.driver 0 (.inr (.inl i)))-
       (lo.driver t.toNNReal (.inr (.inl i))-lo.driver 0 (.inr (.inl i))))+
      ((hi.realPush t i-hi.realPush 0 i)-(lo.realPush t i-lo.realPush 0 i))) ∧
    (∀ bhi blo : ℝ,
      (∀ s ∈ Icc 0 t, |hi.driver s.toNNReal (.inr (.inl i))| ≤ bhi) →
      (∀ s ∈ Icc 0 t, |lo.driver s.toNNReal (.inr (.inl i))| ≤ blo) →
      |(mindActivity (hi.state t) i-mindActivity (lo.state t) i)-
        (hi.targetConv i t-lo.targetConv i t)| ≤ 2*(bhi+blo)) := by
  refine ⟨full_fraction_difference lo.data hi.data (lo.input t) (lo.pulse t)
    (hi.input t) (hi.pulse t) (lo.state t) (hi.state t) i,?_,?_,?_⟩
  · dsimp only
    unfold PhysicalGlobalData.target normalizedTarget
    rw [hg]
    exact A641Practice.strict_target_change
      (pool_pos _ _ lo.data.activity.σ_pos (fun _ ↦ lo.data.transform.nonneg _))
      (pool_pos _ _ hi.data.activity.σ_pos (fun _ ↦ hi.data.transform.nonneg _))
  · simpa only [Real.toNNReal_zero] using paired_activity hi lo i le_rfl ht
  · intro bhi blo hhi hlo
    have hh := hi.activity_near_targetConv i hhi t ⟨ht,le_rfl⟩
    have hl := lo.activity_near_targetConv i hlo t ⟨ht,le_rfl⟩
    have h := abs_sub (mindActivity (hi.state t) i-hi.targetConv i t)
      (mindActivity (lo.state t) i-lo.targetConv i t)
    have he : (mindActivity (hi.state t) i-mindActivity (lo.state t) i)-
        (hi.targetConv i t-lo.targetConv i t)=
        (mindActivity (hi.state t) i-hi.targetConv i t)-
        (mindActivity (lo.state t) i-lo.targetConv i t) := by ring
    rw [he]
    linarith only [h,hh,hl]

end
end MindFormal.A640Settings
