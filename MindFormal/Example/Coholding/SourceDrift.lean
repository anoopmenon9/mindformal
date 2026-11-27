import MindFormal.Example.Coholding.SourceBranches
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! L85: connect the finite residual to the admitted complete drift.
All input transformations and both positive-part branches are retained. -/
namespace MindFormal.CoholdingSource
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

def explicitInput (joint : Bool) (ε : ℝ) (q : Fin 3 → ℝ) (z : State) (i : Fin 3) : ℝ :=
  sourceDrive joint ε q i+∑ j, mindRelation z i j*mindActivity z j

def explicitDrift (joint : Bool) (ε : ℝ) (q : Fin 3 → ℝ) (z : State) : State := fun c ↦
  match c with
  | .inl (i,j) =>
      (1/2)*mindTrace z j ()*(sourceDrive joint ε q i-∑ l, mindRelation z i l*mindActivity z l)+
      (1/2)*mindActivity z i*(mindTrace z j ()-mindRelation z i j)
  | .inr (.inl i) =>
      max (max (explicitInput joint ε q z i) 0/
        (1+∑ j, max (explicitInput joint ε q z j) 0)-ε/6) 0-mindActivity z i
  | .inr (.inr (.inl (i,_,_))) =>
      mindTrace z i ()*(sourceInput joint ε 0+sourceInput joint ε 1+
        ∑ j, (mindActivity z j-2*mindTrace z j ())*mindValue z j 0 ())
  | .inr (.inr (.inr (i,_))) => mindActivity z i-mindTrace z i ()

theorem explicit_drift (joint : Bool) (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100)
    (e : ℝ) (q : Fin 3 → ℝ) (z : State) (hz : PhysicalMindState z) (c : Coord) :
    assembledDrift (mind joint ε hε hs e).drift (sourceInput joint ε) q z c =
      explicitDrift joint ε q z c := by
  change assembledDrift ((data joint ε).drift (data_admissible joint ε hε hs))
    (sourceInput joint ε) q z c = _
  rw [RationalMind.drift_eval _ _ _ _ _ hz.2]
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,tau⟩ | ⟨i,l⟩))
  all_goals try fin_cases b
  all_goals try cases tau
  all_goals try cases l
  all_goals
    norm_num [RationalMind.driftE,RationalMind.driveE,RationalMind.presenceE,
      RationalMind.predictionE,RationalMind.gainE,RationalMind.targetE,
      RationalMind.poolE,RationalMind.transformedE,RationalMind.residueE,
      RationalMind.residualE,RationalMind.rewardE,RationalMind.presenceRateE,
      RationalMind.actE,RationalMind.relE,RationalMind.valE,RationalMind.trE,
      RationalMind.inpE,RationalMind.focE,RExpr.eval,RExpr.smul,RExpr.sub,
      RExpr.eval_sumL,RationalMind.listSum_finRange,data,sourceInput,sourceDrive,explicitDrift,explicitInput,
      mindRelation,mindActivity,mindValue,mindTrace,Fin.sum_univ_succ]
  all_goals ring_nf
  all_goals simp

def residualDenominator (joint : Bool) (ε t : ℝ) (q : Fin 3 → ℝ) (c : Coord) : ℝ :=
  match c with
  | .inr (.inl i) => if joint = true ∨ i = 0 then referencePool joint ε t q else 1
  | _ => 1

theorem residual_denominator_ge_one (joint : Bool) {ε t : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000))
    (ht : t ∈ Icc (0 : ℝ) (1/25000))
    (q : Fin 3 → ℝ) (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) (c : Coord) :
    1 ≤ residualDenominator joint ε t q c := by
  rcases c with ij | (i | (iba | il)) <;> simp only [residualDenominator] <;> try exact le_rfl
  split_ifs
  · exact (pool_bounds joint hε ht q hq).1
  · exact le_rfl

theorem residual_identity (joint : Bool) {ε t : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000))
    (ht : t ∈ Icc (0 : ℝ) (1/25000))
    (q : Fin 3 → ℝ) (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) (c : Coord) :
    velocity joint ε t c-explicitDrift joint ε q (approximate joint ε t) c =
      residualNumerator joint ε t q c/residualDenominator joint ε t q c := by
  have hr (i : Fin 3) : max (explicitInput joint ε q (approximate joint ε t) i) 0 =
      rawReferenceInput joint ε t q i := max_eq_left (raw_input_nonnegative joint hε ht q hq i)
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,tau⟩ | ⟨i,l⟩))
  · simp only [explicitDrift,residualNumerator,residualDenominator,div_one]
  · simp only [explicitDrift,hr,residualNumerator,residualDenominator]
    change velocity joint ε t (.inr (.inl i))-
      (max (rawReferenceInput joint ε t q i/referencePool joint ε t q-ε/6) 0-
        mindActivity (approximate joint ε t) i) = _
    by_cases hi : joint = true ∨ i = 0
    · simp only [hi,↓reduceIte,max_eq_left (active_branch joint hε ht q hq i hi)]
      have hp : referencePool joint ε t q ≠ 0 := by
        have hh := (pool_bounds joint hε ht q hq).1
        linarith
      field_simp
      ring
    · have hj : joint = false := by cases joint <;> simp_all
      subst joint
      have hi0 : i ≠ 0 := fun he ↦ hi (Or.inr he)
      simp only [hi,↓reduceIte,max_eq_right (inactive_branch hε ht q hq i hi0),div_one]
      have hx : mindActivity (approximate false ε t) i = 0 := by
        fin_cases i <;> simp_all [mindActivity,approximate,coefficient0,coefficient1,coefficient2,reval]
      rw [hx]
      ring
  · simp only [explicitDrift,residualNumerator,residualDenominator,div_one]
  · simp only [explicitDrift,residualNumerator,residualDenominator,div_one]

end
end MindFormal.CoholdingSource
