import MindFormal.Example.A695LogicPaper.GroupChoice

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Grouped
noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
open Set MeasureTheory Matrix A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped NNReal BigOperators
variable {G J : ℕ} [NeZero G] [NeZero J] {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord (G*J))) (hB : CompletedEquationGround B)
    {fast slow : ℝ} (hf : 0 < fast) (hs : 0 < slow)
    (clock : ClockRealization B ⟨fast+slow,by positivity⟩
      ((generator (G := G) (J := J) hf hs).markLaw (fast+slow) (by positivity)
        (rate_cap hf hs)))
    (C : TrainingRead (generator (G := G) (J := J) hf hs) (occupancy (G := G) (J := J)))

/-- The strict neutral group table is an event on the actually constructed
training/blank/query run, charged to its original acquisition/read price.
It retains the all-time core and driver bounds needed by the live transfer. -/
theorem neutral_group_event (m : ℕ) {γ : ℝ}
    (budgets : PrimitiveBudget (G := G) (J := J) m C.P.activity.σ C.P.activity.g γ)
    (hA : (3/8:ℝ) ≤ amplitude C.P C.D.U) (hA1 : amplitude C.P C.D.U ≤ 1)
    (hpositive : ∀ i j,0 < C.G i j)
    (hgap : ∀ i j,|C.G i j-amplitude C.P C.D.U*within (G := G) (J := J) i j| ≤ γ)
    (hread : NativeRead.error C < bar (J := J) (amplitude C.P C.D.U) C.P.activity.σ m/16)
    (hM : C.J.M=2) (hK1 : C.J.K1=4) (hX : C.J.X=3/2) (hKw : C.D.Kw=3)
    (S : Finset (Port G J)) (hS : S.card ≤ m) :
    let u := display C.P.activity.σ S
    let hu0 : ∀ i,0 ≤ u i := display_nonneg C.P.activity.σ_pos.le S
    let hu : ∀ i,u i ≤ C.P.activity.σ := display_le C.P.activity.σ_pos.le S
    let E := NativeRead.experiment B hB _ _ ⟨fast+slow,by positivity⟩
      (by change 0 < fast+slow; positivity) (rate_cap hf hs) clock C 0 u hu0 hu
    let α := bar (J := J) (amplitude C.P C.D.U) C.P.activity.σ m
    ∃ A : Set Ω,MeasurableSet A ∧ 1-C.price ⟨fast+slow,by positivity⟩ ≤ B.μ.real A ∧
      ∀ ω ∈ A,E.own.data.toPhysicalNoiseData.Good ω ∧ Clock.Simple (clock.sample ω) ∧
        (∀ t ∈ Icc (0:ℝ) (NativeRead.horizon C),∀ i,
          |(E.supportHistory ω).driver t.toNNReal (.inr (.inl i))| ≤ C.D.bx+C.J.bq) ∧
        (∀ t ∈ Icc (0:ℝ) (NativeRead.horizon C),
          ‖NativeCore.coreState ((E.supportHistory ω).state t)‖ ≤ 4) ∧
        (∀ t ∈ Icc (0:ℝ) (NativeRead.horizon C),(E.supportHistory ω).pulse t=0) ∧
        (∀ i,if represented S i then
          α+α/4 ≤ mindActivity ((E.supportHistory ω).state (NativeRead.horizon C)) i
        else mindActivity ((E.supportHistory ω).state (NativeRead.horizon C)) i+α/4 ≤ α) := by
  intro u hu0 hu E α
  have hA0 : 0 < amplitude C.P C.D.U := by linarith
  have hJ : 0 < (J:ℝ) := Nat.cast_pos.mpr (NeZero.pos J)
  have hσ : 0 < C.P.activity.σ := C.P.activity.σ_pos
  have hα : 0 < α := by dsimp [α,bar]; positivity
  change NativeRead.error C < α/16 at hread
  have hmono0 := bar_mono (J := J) C.P.activity.σ_pos m hA
  have hmono1 := bar_mono (J := J) C.P.activity.σ_pos m hA1
  have hbank : γ ≤ amplitude C.P C.D.U/(32*(J:ℝ)) :=
    budgets.bank.trans (div_le_div_of_nonneg_right hA (by positivity))
  have hγ : 0 ≤ γ := by
    have hh := hgap (0 : Port G J) 0
    exact (abs_nonneg _).trans hh
  have hsmall : (G*J:ℕ)*γ+4/C.P.activity.σ ≤ α*C.P.activity.σ/8 := by
    have hh := mul_le_mul_of_nonneg_right hmono0 C.P.activity.σ_pos.le
    exact budgets.small.trans (div_le_div_of_nonneg_right hh (by norm_num))
  have hgbar : C.P.activity.g ≤ α/32 :=
    budgets.offset_bar.trans (div_le_div_of_nonneg_right hmono0 (by norm_num))
  have hbar : α*(1+m:ℝ) ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right hmono1 (by positivity)).trans budgets.bar_small
  have hrow (i : Port G J) : (∑ j,C.G i j) ≤ 2 := by
    have hh := C.J.row_bound i
    rw [hM] at hh
    exact (Finset.sum_le_sum fun j _ ↦ le_abs_self _).trans hh
  obtain ⟨A,hAm,hAp,hpoint⟩ := NativeRead.event B hB _
    (irreducible (G := G) (J := J) hf hs) _ (stationary (G := G) (J := J) hf hs)
    (occupancy_sum (G := G) (J := J)) (occupancy_positive (G := G) (J := J))
    ⟨fast+slow,by positivity⟩ (by change 0 < fast+slow; positivity) (rate_cap hf hs)
    clock C 0 u hu0 hu (by rw [hKw]; norm_num) (by rw [hK1])
    (by rw [hX]; norm_num)
  refine ⟨A,hAm,hAp,?_⟩
  intro ω hω
  obtain ⟨hg,hsimple,_,hnoise,hcore,hquiet,z,hfix,hz,hnear⟩ := hpoint ω hω
  obtain ⟨hon,hoff⟩ := read_margins S m hS hA0 C.P.activity.σ_pos C.P.activity.g_pos
    hγ hbank budgets.pool budgets.offset hsmall hgbar hbar C.G
    (fun i j ↦ (hpositive i j).le) hrow hgap z hfix hz
  refine ⟨hg,hsimple,hnoise,hcore,hquiet,?_⟩
  intro i
  have he := hnear i
  change |mindActivity ((E.supportHistory ω).state (NativeRead.horizon C)) i-z i| ≤
    NativeRead.error C at he
  by_cases hi : represented S i
  · simp only [hi,↓reduceIte]
    have hh := hon i hi
    change 3*α/2 ≤ z i at hh
    linarith only [hread,hα,hh,(abs_le.mp he).1]
  · simp only [hi,↓reduceIte]
    have hh := hoff i hi
    change z i ≤ α/8 at hh
    linarith only [hread,hα,hh,(abs_le.mp he).2]

end
end MindFormal.A695LogicPaper.Grouped
