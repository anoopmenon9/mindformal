import MindFormal.Example.A617Judgment.LinkBounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment.LinkStrength
noncomputable section
open Set
open scoped BigOperators

/-- The full relation writer is losing the strengthened relation at entry.
Its positive, nonconstant surprise gain multiplies this signed loss; the
finite native answer proof continues to charge this writer and both III kinds. -/
theorem signed_loss (z : Bool) :
    let d := assembledDrift (mind z true).drift (fun i ↦ (input z i : ℝ)) 0
      (start z true) (.inl (fresh z,2))
    d < 0 ∧ 2 * d < d := by
  have hd := (data z true).drift_eval (data_admissible z true)
    (fun i ↦ (input z i : ℝ)) 0 (start z true)
    (fun i l ↦ (start_physical z true).2 i l) (.inl (fresh z,2))
  change assembledDrift (mind z true).drift _ _ _ _ = _ at hd
  dsimp only
  rw [hd]
  cases z <;> norm_num [data,ReadWitness.data,RationalMind.driftE,
    RationalMind.gainE,RationalMind.presenceE,RationalMind.driveE,
    RationalMind.predictionE,RationalMind.actE,RationalMind.relE,
    RationalMind.residualE,RationalMind.presenceRateE,RationalMind.rewardE,
    RationalMind.valE,RationalMind.trE,RationalMind.inpE,RationalMind.focE,
    RExpr.eval,RExpr.eval_sub,RExpr.eval_sumL,RExpr.eval_minC,RExpr.smul,
    start,links,input,old,fresh,ReadWitness.slow,List.finRange_succ]

end
end MindFormal.A617Judgment.LinkStrength
