import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Chapters.Ch05.RetellingWriter
set_option linter.style.header false
namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem symmetric_initial_phi (s : ℝ) (R : PhysicalGlobalData 15 1 Unit Unit)
    (hd : R.data = (mind s).drift) (hz : R.state 0 = Symmetric.preparation.val)
    (qd : R.pulse 0 original = 0 ∧ R.pulse 0 replacement = 0)
    (a b : ℝ) (ha : R.input 0 original = a) (hb : R.input 0 replacement = b) :
    Retelling.detailPhi R original replacement cue 0=(a-b)/2 := by
  have hrows (j : Contents) : Symmetric.initialRelation original j=
      Symmetric.initialRelation replacement j := by
    norm_num [Symmetric.initialRelation,original,replacement,highOne,highTwo,lowOne,lowTwo]
  have hsum : (∑ j ∈ Finset.univ.erase cue,
      (R.W 0 original j-R.W 0 replacement j)*R.x 0 j)=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    change (mindRelation (R.state 0) original j-mindRelation (R.state 0) replacement j)*_=0
    rw [hz]
    change (Symmetric.initialRelation original j-Symmetric.initialRelation replacement j)*_=0
    rw [hrows,sub_self,zero_mul]
  unfold Retelling.detailPhi
  rw [hsum,qd.1,qd.2,ha,hb]
  simp only [PhysicalGlobalData.p, PhysicalGlobalData.r, PhysicalGlobalData.x,
    PhysicalGlobalData.W, hz, hd]
  norm_num [mind,RationalMind.toInstance,data,EquationInstance.drift,Symmetric.preparation,
    Symmetric.preparedState,Symmetric.initialRelation,mindTrace,mindActivity,mindValue,mindRelation,
    initialTrace, initialActivity, initialValue, drive, presence, step, clip, cubic, epsilon,
      Saturation.magnitude, Saturation.ratio,
    cue,original,replacement,event,source,highOne,highTwo,lowOne,lowTwo]
  ring
end
end MindFormal.RetellingSeparation
