import MindFormal.Example.ContractCompletion.LearnedLoads

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ContractCompletion
noncomputable section
open Set MeasureTheory ContractPresentation
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The semantic amount is represented by the installed input at content 2.
It is not defined to be activity, relation weight, or the support pool. -/
def representedAmount : ℝ := 1/4

theorem amount_in_world (mark : Option Bool) :
    presentation false true mark 2 = representedAmount := by
  norm_num [presentation,favored,opposed,representedAmount]

abbrev loaded (ε : ℝ) (hε : 0 < ε) (b : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :=
  learnedExperiment ε hε b (1/100) (by norm_num) G hG
abbrev unloaded (ε : ℝ) (hε : 0 < ε) (b : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :=
  learnedExperiment ε hε b 0 (by norm_num) G hG

structure SameAmountPair (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) : Prop where
  amount : ∀ b : Bool, ((loaded ε hε b G hG).supportHistory ω).input 0 2 = representedAmount
  same_world : (loaded ε hε false G hG).world.world = (loaded ε hε true G hG).world.world
  same_activity : ∀ i, mindActivity (((loaded ε hε false G hG).supportHistory ω).state 0) i =
    mindActivity (((loaded ε hε true G hG).supportHistory ω).state 0) i
  same_values : ∀ i b a, mindValue (((loaded ε hε false G hG).supportHistory ω).state 0) i b a =
    mindValue (((loaded ε hε true G hG).supportHistory ω).state 0) i b a
  column : ∀ b : Bool,
    let R := (loaded ε hε b G hG).supportHistory ω
    (mindRelation (R.state 0) 0 2-mindRelation (R.state 0) 1 2)*
      mindActivity (R.state 0) 2 = if b then -1/100 else 1/100
  entire_support : ∀ b : Bool, ∀ i,
    ((loaded ε hε b G hG).supportHistory ω).J 0 i = openingSupport ε b (1/100) i
  pool : ∀ b : Bool, (loaded ε hε b G hG).supportPool ω 0 =
    6+41*ε/60+(if b then 2/100 else 1/100)
  marginal_load : ∀ b : Bool,
    (loaded ε hε b G hG).supportPool ω 0-(unloaded ε hε b G hG).supportPool ω 0 =
      if b then 2/100 else 1/100
  branches : ∀ b : Bool, ∀ i ∈ ({0,1}:Set (Fin 12)),
    (mind ε).activity.g ≤ ((loaded ε hε b G hG).supportHistory ω).J 0 i/
      (loaded ε hε b G hG).supportPool ω 0
  first : ∀ b c : Bool, (loaded ε hε b G hG).supportRecord 3 c 0 ω = (0,Sum.inl 0)
  continuation : ∀ b : Bool, ∀ t : ℝ, 0 ≤ t → ∀ c : Coord,
    let R := (loaded ε hε b G hG).supportHistory ω
    R.state t c = R.state 0 c+
      (∫ s in (0:ℝ)..t, assembledDrift R.data (R.input s) (R.pulse s) (R.state s) c)+
      R.driver t.toNNReal c+(match c with | .inr (.inl i) => R.realPush t i | _ => 0)

/-- A function of the represented amount cannot recover either of the two
actual learned quantities across these same-world preparations. -/
def AmountAloneFails (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) : Prop :=
  (¬∃ f : ℝ → ℝ, ∀ b : Bool,
    let R := (loaded ε hε b G hG).supportHistory ω
    f (R.input 0 2) = (mindRelation (R.state 0) 0 2-mindRelation (R.state 0) 1 2)*
      mindActivity (R.state 0) 2) ∧
  (¬∃ f : ℝ → ℝ, ∀ b : Bool,
    f (((loaded ε hε b G hG).supportHistory ω).input 0 2) =
      (loaded ε hε b G hG).supportPool ω 0-(unloaded ε hε b G hG).supportPool ω 0)

theorem SameAmountPair.amount_alone_fails {ε : ℝ} {hε : 0 < ε}
    {G : EquationGround Ω Coord} {hG : CompletedEquationGround G} {ω : Ω}
    (pair : SameAmountPair ε hε G hG ω) : AmountAloneFails ε hε G hG ω := by
  constructor
  · rintro ⟨f,hf⟩
    have h0 := hf false
    have h1 := hf true
    dsimp only at h0 h1
    rw [pair.amount false,pair.column false] at h0
    rw [pair.amount true,pair.column true] at h1
    norm_num at h0 h1
    linarith
  · rintro ⟨f,hf⟩
    have h0 := hf false
    have h1 := hf true
    rw [pair.amount false,pair.marginal_load false] at h0
    rw [pair.amount true,pair.marginal_load true] at h1
    norm_num at h0 h1
    linarith

set_option maxHeartbeats 600000 in
-- The complete four-preparation native instance requires the larger elaboration allowance.
/-- Four actual complete preparations pay one common null exceptional set.
Positive noise, both writers, all values and strict-past returned streams
continue after the conditioned start in each preparation. -/
theorem same_amount_counterpair (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, SameAmountPair ε hε G hG ω := by
  have hp0 := physicalBrownian_good_ae (loaded ε hε false G hG).own.data.toPhysicalNoiseData
  have hp1 := physicalBrownian_good_ae (loaded ε hε true G hG).own.data.toPhysicalNoiseData
  have hz0 := physicalBrownian_good_ae (unloaded ε hε false G hG).own.data.toPhysicalNoiseData
  have hz1 := physicalBrownian_good_ae (unloaded ε hε true G hG).own.data.toPhysicalNoiseData
  filter_upwards [hp0,hp1,hz0,hz1] with ω hω0 hω1 hzero0 hzero1
  have hu (b : Bool) : ((loaded ε hε b G hG).supportHistory ω).input 0 =
      presentation false true none := by
    apply learned_input_zero ε hε b (1/100) (by norm_num) (by norm_num) G hG ω
    cases b
    · exact hω0
    · exact hω1
  have huz (b : Bool) : ((unloaded ε hε b G hG).supportHistory ω).input 0 =
      presentation false true none := by
    apply learned_input_zero ε hε b 0 (by norm_num) (by norm_num) G hG ω
    cases b
    · exact hzero0
    · exact hzero1
  have hpool (b : Bool) := learned_pool ε hε hsmall b (1/100)
    (by norm_num) (by norm_num) G hG ω (hu b)
  refine {
    amount := fun b ↦ by rw [hu b]; exact amount_in_world none
    same_world := rfl
    same_activity := ?_
    same_values := ?_
    column := ?_
    entire_support := fun b i ↦ learned_support ε hε hsmall b (1/100)
      (by norm_num) (by norm_num) G hG ω (hu b) i
    pool := ?_
    marginal_load := ?_
    branches := ?_
    first := fun b c ↦ learned_first ε hε b c (1/100) (by norm_num) (by norm_num) G hG ω 3
    continuation := fun b t ht c ↦ by
      dsimp only
      convert physicalGlobal_coordinate_equation ((loaded ε hε b G hG).supportHistory ω) t ht c using 1
      rcases c with c | (c | (c | c)) <;> rfl }
  · intro i
    rw [learned_start,learned_start]
    rfl
  · intro i b a
    rw [learned_start,learned_start]
    rfl
  · intro b
    dsimp only
    rw [learned_start]
    cases b <;> norm_num [learnedStart,mindRelation,mindActivity]
  · intro b
    simpa only [mul_one_div] using hpool b
  · intro b
    rw [hpool,learned_pool ε hε hsmall b 0 (by norm_num) (by norm_num) G hG ω (huz b)]
    cases b <;> norm_num
  · intro b i hi
    rw [learned_support ε hε hsmall b (1/100) (by norm_num) (by norm_num) G hG ω (hu b),hpool]
    have hh := opening_branches ε hε hsmall b (1/100) (by norm_num) (by norm_num) i hi
    convert hh using 1
    norm_num [mind,RationalMind.toInstance,data]

end
end MindFormal.ContractCompletion
