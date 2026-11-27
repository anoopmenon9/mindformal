import MindFormal.Example.A797RedundantDisplay.Mind
import MindTag

set_option linter.style.header false

/-! 18.21: a redundant display reverses an executed purchase in a complete noisy
mind. The example mind (`Example/A797RedundantDisplay/Mind`) in its plain and
redundant-display arms, on one completed ground with finitely many original
Brownian sources, each arm the complete native run on its own noise, activity
reflected at zero only, links and values unbounded. -/
namespace MindFormal.A797RedundantDisplay
noncomputable section
open Set MeasureTheory RedundantPrice
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The plain (`false`) or redundant-display (`true`) arm. -/
abbrev arm (ε : ℝ) (hε : 0 < ε) (redundant : Bool) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) : StateExperiment Ω 13 2 Unit Unit Coord :=
  experiment ε hε redundant G hG

/-- 18.21's scope: both arms are the same admitted instance on the same ground,
entering the same state and returning primary packets by the same strict-past
rule, with the nonzero cue-to-refusal link; the copies are known copies of the
quoted price; all four parts operate, on one common event of the printed mass. -/
structure Scope (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) : Prop where
  admitted : InstanceAdmission (mind ε)
  same_instance : ∀ redundant, (arm ε hε redundant G hG).mind = mind ε
  same_ground : ∀ redundant, (arm ε hε redundant G hG).ground = G
  same_entering : ∀ redundant ω, ((arm ε hε redundant G hG).supportHistory ω).state 0 = start.val
  same_return : ∀ redundant t h ω,
    (arm ε hε redundant G hG).world.world t h ω = presentation redundant (returnMark h)
  primary_return : ∀ mark (b : Fin 2), presentation false mark (if b=0 then 11 else 12) =
    presentation true mark (if b=0 then 11 else 12)
  link : mindRelation start.val 1 2 = 1
  loadings : ∀ z c j, (mind ε).amplitude z c j = match c with
    | .inr (.inr (.inr _)) => 0
    | _ => if j=c then ε^2 else 0
  rates : (mind ε).η 0 = ε ∧ (mind ε).η 1 = 2*ε
  copies : ∀ k, presentation true none (copyCarrier k) = priceCopies (1/4) k ∧
    presentation false none (copyCarrier k) = 0
  quoted : (inferInstance : MeasurableSpace (ℝ × (Fin 8 → ℝ))).comap
      (fun _ : Ω ↦ ((1/4:ℝ),priceCopies (1/4))) =
    (inferInstance : MeasurableSpace ℝ).comap (fun _ : Ω ↦ (1/4:ℝ))
  gain_varies : (mind ε).gain 0 < (mind ε).gain (fun _ _ ↦ 1)
  execution : ∀ redundant ω, (executed ε hε redundant G hG ω).buyerUnits = 1 ↔
    (arm ε hε redundant G hG).supportRecord 3 false 1 ω = (horizon,Sum.inl 0)
  funded : ∀ redundant ω, 0 ≤ (executed ε hε redundant G hG ω).buyerCash ∧
    0 ≤ (executed ε hε redundant G hG ω).sellerCash ∧
    0 ≤ (executed ε hε redundant G hG ω).buyerUnits ∧
    0 ≤ (executed ε hε redundant G hG ω).reservedUnits ∧
    (executed ε hε redundant G hG ω).buyerCash + (executed ε hε redundant G hG ω).sellerCash = 1 ∧
    (executed ε hε redundant G hG ω).buyerUnits +
      (executed ε hε redundant G hG ω).reservedUnits = 1
  parts : ∃ good : Set Ω, MeasurableSet good ∧
    1-416*Real.exp (-(1/(6*ε^2))) ≤ G.μ.real good ∧
    ∀ ω ∈ good, ∀ redundant, WitnessPath ε hε redundant G hG ω ∧
      ∀ t ∈ Icc (0:ℝ) horizon,
        ((arm ε hε redundant G hG).supportHistory ω).input t = presentation redundant none

theorem scope (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1 / 10000000)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) : Scope ε hε G hG := by
  have F := moving_family ε hε hsmall G hG
  obtain ⟨good,hm,hp,hw⟩ := F.common
  exact {
    admitted := F.admitted
    same_instance := fun _ ↦ rfl
    same_ground := fun _ ↦ rfl
    same_entering := fun r ω ↦ actual_start ε hε r G hG ω
    same_return := fun _ _ _ _ ↦ rfl
    primary_return := same_material
    link := (entering_spec.1 1 2).trans (by simp)
    loadings := F.original_loadings
    rates := ⟨(mind_spec ε).2.2.2.2.1,(mind_spec ε).2.2.2.2.2.1⟩
    copies := F.copied_inputs
    quoted := F.quoted_information
    gain_varies := F.gain_varies
    execution := F.execution_rule
    funded := fun r ω ↦ by
      obtain ⟨h1,h2,h3,h4,h5,h6,-⟩ :=
        funded_execution (@decide (ω ∈ purchase ε hε r G hG) (Classical.propDecidable _))
      exact ⟨h1,h2,h3,h4,h5,h6⟩
    parts := ⟨good,hm,hp,fun ω hω r ↦ ⟨hw ω hω r,
      test_input ε hε r G hG ω (hw ω hω r).good⟩⟩ }

/-- The response event: at the test time `H = log 16` the plain arm's first test
response is the refusal and the redundant-display arm's is the acceptance. -/
def response (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) : Set Ω :=
  {ω | (arm ε hε false G hG).supportRecord 3 false 1 ω = (horizon,Sum.inl 1) ∧
    (arm ε hε true G hG).supportRecord 3 false 1 ω = (horizon,Sum.inl 0)}

/-- The awareness event: at the test time the private cue is above the awareness
bar `α = 23/100` in the plain arm and below it in the redundant-display arm. -/
def awareness (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) : Set Ω :=
  {ω | (23/100:ℝ) < mindActivity (((arm ε hε false G hG).supportHistory ω).state horizon) 2 ∧
    mindActivity (((arm ε hε true G hG).supportHistory ω).state horizon) 2 < 23/100}

theorem response_inter_awareness (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    response ε hε G hG ∩ awareness ε hε G hG = joint ε hε G hG := by
  ext ω
  simp only [response,awareness,joint,mem_inter_iff,mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hr,hp⟩,ha,hu⟩
    have hn : ω ∉ purchase ε hε false G hG := by
      intro hn
      change (experiment ε hε false G hG).supportRecord 3 false 1 ω=_ at hn
      rw [hr] at hn
      norm_num at hn
    exact ⟨hr,hp,ha,hu,by simp [executed,hn,settle],(executed_iff ε hε true G hG ω).mpr hp⟩
  · rintro ⟨hr,hp,ha,hu,-,-⟩
    exact ⟨⟨hr,hp⟩,ha,hu⟩

theorem response_inter_awareness_law (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1 / 10000000)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    MeasurableSet (response ε hε G hG ∩ awareness ε hε G hG) ∧
      1-416*Real.exp (-(1/(6*ε^2))) ≤ G.μ.real (response ε hε G hG ∩ awareness ε hε G hG) := by
  rw [response_inter_awareness]
  have hj := joint_law ε hε hsmall G hG
  exact ⟨hj.1,hj.2.1⟩

theorem response_measurable (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) : MeasurableSet (response ε hε G hG) :=
  ((arm ε hε false G hG).support_record_measurable 3 false 1
    (measurableSet_singleton _)).inter (purchase_measurable ε hε true G hG)

theorem awareness_measurable (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) : MeasurableSet (awareness ε hε G hG) :=
  (measurableSet_lt measurable_const (cue_measurable ε hε false G hG)).inter
    (measurableSet_lt (cue_measurable ε hε true G hG) measurable_const)

theorem mass_of_superset (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1 / 10000000)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) {S : Set Ω}
    (hS : response ε hε G hG ∩ awareness ε hε G hG ⊆ S) :
    1-416*Real.exp (-(1/(6*ε^2))) ≤ G.μ.real S := by
  let := G.probability
  exact (response_inter_awareness_law ε hε hsmall G hG).2.trans (measureReal_mono hS)

/-- 18.21.1 (Claim: "The same executable offer is refused with the plain display
and purchased with the redundant display … with joint probability at least
`1-416e^{-1/(6ε²)}` for `0<ε≤10⁻⁷`. Both streams use the same admitted
instance, entering state and primary-return rule, including a nonzero
private-cue-to-refusal link; all four parts operate. Scope: the example mind.")
For every `0 < ε ≤ 10⁻⁷` and every completed ground `G` with finitely many
original Brownian sources (`hG`), the two arms of the example mind (MK16.4's
(4.1), `mind_spec`, `entering_spec`, `streams_spec`) meet `Scope`: one admitted
instance, one ground, one entering state, one strict-past primary-return rule,
the unit cue-to-refusal link, positive loading `ε²` on all 208 activity, relation
and value coordinates, value rates `ε` and `2ε`, known copies of the quoted
price with unchanged information, a nonconstant gain, one executable offer
(the buyer funded, the seller's unit reserved, cash and units conserved) whose
transfer happens exactly on the native acceptance, and a common
event of mass at least `1-416e^{-1/(6ε²)}` on which every path in both arms is a
`WitnessPath` (IV focuses the primary carrier at zero, V accepts at zero and
starts the offer, the cue link writes `761/5000 > 0`, the value writes, the full
enclosure, and the received stream is the arm's display through `H`). On every
path, in both arms, V's first act is the acceptance at zero, its next release
is `H = log 16` and no V act falls before `H`. The response event (the plain
arm's first test act at `H` the refusal, the redundant arm's the acceptance) is
measurable with mass at least `1-416e^{-1/(6ε²)}`; on it the plain arm executes
no transfer and the redundant arm buys the unit. The marginal purchase
probabilities are at most and at least `1-` that bound. Boundary: compatibility
with I–V on this calibrated example, not acquisition, a human effect size, an
equilibrium or awareness as the sole cause. Steps: none. -/
@[clause "18.21" 1]
theorem result_18_21_1_L797 (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1 / 10000000)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    Scope ε hε G hG ∧
    (∀ redundant ω,
      (arm ε hε redundant G hG).supportRecord 3 false 0 ω = (0,Sum.inl 0) ∧
      (((arm ε hε redundant G hG).supportHistory ω).native 3 false).release 1 = horizon ∧
      ∀ (K : ℝ≥0) (t : ℝ) (i : Fin 13),
        ((((arm ε hε redundant G hG).supportHistory ω).native K false).search 1).event =
          some (t,i) → horizon ≤ t) ∧
    MeasurableSet (response ε hε G hG) ∧
    1-416*Real.exp (-(1/(6*ε^2))) ≤ G.μ.real (response ε hε G hG) ∧
    (∀ ω ∈ response ε hε G hG, (executed ε hε false G hG ω).buyerUnits = 0 ∧
      (executed ε hε true G hG ω).buyerUnits = 1) ∧
    G.μ.real (purchase ε hε false G hG) ≤ 416*Real.exp (-(1/(6*ε^2))) ∧
    1-416*Real.exp (-(1/(6*ε^2))) ≤ G.μ.real (purchase ε hε true G hG) := by
  have hj := joint_law ε hε hsmall G hG
  refine ⟨scope ε hε hsmall G hG,fun r ω ↦ ⟨first_act ε hε r G hG ω 3,
      test_release ε hε r G hG ω 3,fun K t i he ↦ ?_⟩,response_measurable ε hε G hG,
    mass_of_superset ε hε hsmall G hG inter_subset_left,fun ω hω ↦ ?_,hj.2.2.1,hj.2.2.2.1⟩
  · have hh := ((((arm ε hε r G hG).supportHistory ω).native K false).search 1).attained t i he
    rw [test_release ε hε r G hG ω K] at hh
    exact hh.1
  · have hn : ω ∉ purchase ε hε false G hG := by
      intro hn
      change (experiment ε hε false G hG).supportRecord 3 false 1 ω=_ at hn
      rw [hω.1] at hn
      norm_num at hn
    exact ⟨by simp [executed,hn,settle],(executed_iff ε hε true G hG ω).mpr hω.2⟩

/-- 18.21.2 (Claim: "its initially aware private cue remains aware only in the
plain arm at the test time, with joint probability at least `1-416e^{-1/(6ε²)}`
for `0<ε≤10⁻⁷`", with the Claim's same scope). For every `0 < ε ≤ 10⁻⁷` and
every completed ground `G` with finitely many original Brownian sources, the two
arms meet `Scope` (as in 18.21.1). On every path in both arms the private cue
enters aware: its activity `13/50` exceeds the awareness bar `α = 23/100`
(`mind_spec`). The awareness event (at the test time `H = log 16` the cue's
activity above `α` in the plain arm, so in its aware set `{x ≥ α}`, and below `α`
in the redundant-display arm, so outside it) is measurable with mass at least
`1-416e^{-1/(6ε²)}`. These are finite-time activity inequalities of the native
run, not target inequalities; awareness is not asserted as the sole cause of
the changed purchase. Steps: none. -/
@[clause "18.21" 2]
theorem result_18_21_2_L797 (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1 / 10000000)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    Scope ε hε G hG ∧
    (∀ redundant ω, (mind ε).reads.awarenessBar <
      mindActivity (((arm ε hε redundant G hG).supportHistory ω).state 0) 2) ∧
    MeasurableSet (awareness ε hε G hG) ∧
    1-416*Real.exp (-(1/(6*ε^2))) ≤ G.μ.real (awareness ε hε G hG) :=
  ⟨scope ε hε hsmall G hG,fun r ω ↦ (cue_initially_aware ε hε r G hG ω).1,
    awareness_measurable ε hε G hG,mass_of_superset ε hε hsmall G hG inter_subset_right⟩

/-- 18.21.3 (Claim: "with joint probability at least `1-416e^{-1/(6ε²)}` for
`0<ε≤10⁻⁷`", with the Claim's same scope). For every `0 < ε ≤ 10⁻⁷` and every
completed ground `G` with finitely many original Brownian sources, the two arms
meet `Scope` (as in 18.21.1), and the joint event — 18.21.1's response event (the
plain arm refuses and the redundant-display arm accepts at the test time
`H = log 16`) together with 18.21.2's awareness event (the cue aware at `H` in
the plain arm only) — is measurable with probability at least
`1-416e^{-1/(6ε²)}`. The bound is derived from the original innovations: one
common event through `H < 3`, each of the 208 loaded innovation paths within
`ε`, counted once for the coupled arms, with no independence assumed; neither
the event nor its mass is a hypothesis. Steps: none. -/
@[clause "18.21" 3]
theorem result_18_21_3_L797 (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1 / 10000000)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    Scope ε hε G hG ∧
    MeasurableSet (response ε hε G hG ∩ awareness ε hε G hG) ∧
    1-416*Real.exp (-(1/(6*ε^2))) ≤ G.μ.real (response ε hε G hG ∩ awareness ε hε G hG) :=
  ⟨scope ε hε hsmall G hG,response_inter_awareness_law ε hε hsmall G hG⟩

end
end MindFormal.A797RedundantDisplay
