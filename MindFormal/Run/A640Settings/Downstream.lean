import MindFormal.Run.A641Practice.Pool
import MindFormal.Run.A640Settings.Credit
import MindFormal.Run.A640Settings.Trace
import MindFormal.Run.ScoreCorridor

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Settings
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {C T Λ : Type*} {n : ℕ} [Fintype C] [DecidableEq C]

/-- MS1.2 before clipping, with every transformed rival and the changed
floor charged to the numerator. The inputs are the complete assembled ones. -/
theorem full_fraction_difference (d d' : MindDriftData C n T Λ)
    (u q u' q' : C → ℝ) (s s' : MindState C n T Λ) (i : C) :
    let Z := assembledInputs d u q s
    let Z' := assembledInputs d' u' q' s'
    let P := pool d.activity.σ Z
    let P' := pool d'.activity.σ Z'
    Z' i/P'-Z i/P =
      ((P-Z i)*(Z' i-Z i)-Z i*((d'.activity.σ-d.activity.σ)+
        ∑ j ∈ Finset.univ.erase i, (Z' j-Z j)))/(P*P') := by
  classical
  dsimp only
  let Z := assembledInputs d u q s
  let Z' := assembledInputs d' u' q' s'
  let P := pool d.activity.σ Z
  let P' := pool d'.activity.σ Z'
  have hP : 0 < P := pool_pos _ _ d.activity.σ_pos (fun _ ↦ d.transform.nonneg _)
  have hP' : 0 < P' := pool_pos _ _ d'.activity.σ_pos (fun _ ↦ d'.transform.nonneg _)
  have hs : (∑ j, (Z' j-Z j)) = (∑ j ∈ Finset.univ.erase i, (Z' j-Z j))+(Z' i-Z i) :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  have hp : P'-P = (Z' i-Z i)+((d'.activity.σ-d.activity.σ)+
      ∑ j ∈ Finset.univ.erase i, (Z' j-Z j)) := by
    dsimp only [P,P',pool]
    rw [Finset.sum_sub_distrib] at hs
    linarith only [hs]
  change Z' i/P'-Z i/P = _
  have he := A641Practice.share_difference (J:=Z i) (dJ:=Z' i-Z i)
    (dP:=P'-P) hP.ne' (by simpa only [add_sub_cancel] using hP'.ne')
  simp only [add_sub_cancel] at he
  rw [he,hp]
  dsimp only [Z,Z',P,P']
  congr 1
  ring

variable {N : ℕ} [Fintype T] [Fintype Λ]

/-- Subtract the actual reflected activity equations. Original innovations
and the ordinary floor pushes are both retained. -/
theorem paired_activity (hi lo : PhysicalGlobalData N n T Λ) (i : Fin N)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    (mindActivity (hi.state t) i-mindActivity (lo.state t) i)-
      (mindActivity (hi.state a) i-mindActivity (lo.state a) i) =
      ((∫ s in a..t, hi.data.activity.ν*(hi.target i s-mindActivity (hi.state s) i))-
       (∫ s in a..t, lo.data.activity.ν*(lo.target i s-mindActivity (lo.state s) i)))+
      ((hi.driver t.toNNReal (.inr (.inl i))-hi.driver a.toNNReal (.inr (.inl i)))-
       (lo.driver t.toNNReal (.inr (.inl i))-lo.driver a.toNNReal (.inr (.inl i))))+
      ((hi.realPush t i-hi.realPush a i)-(lo.realPush t i-lo.realPush a i)) := by
  have hh := hi.activity_increment i ha hat
  have hl := lo.activity_increment i ha hat
  linarith only [hh,hl]

end
end MindFormal.A640Settings
