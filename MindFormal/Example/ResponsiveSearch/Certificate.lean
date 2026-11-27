import MindFormal.Example.ResponsiveSearch.Coefficients
import MindFormal.Example.ResponsiveSearch.Worlds

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! The source's common finite own-noise certificate. All native focus modes
and all chronological action histories are priced before the run is constructed. -/
namespace MindFormal.ResponsiveSearch
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Every world presentation obeys the same complete-pool envelope. -/
theorem presentation_mem (k : Fin 3) : presentation k ∈ inputRange := by
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · fin_cases k <;> fin_cases i <;> norm_num [presentation]
  · fin_cases k <;> norm_num [presentation]
  · fin_cases k <;> norm_num [presentation,Fin.sum_univ_succ]

/-- The proposed deviations imply the coefficient box used by SR16. -/
theorem box_coefficients (xj : ℝ) (s : MindState (Fin 3) 2 Unit Unit)
    (hs : InCorridorBox (start xj).val 1 1 (9/1000) (4/5) s) :
    (∀ i, mindActivity s i ∈ Icc (0 : ℝ) 1) ∧
    (∀ i, mindTrace s i () ∈ Icc (0 : ℝ) 1) ∧
    (∀ i j, |mindRelation s i j| ≤ 1/100) ∧
    (∀ i b, |mindValue s i b ()| ≤ 1) := by
  refine ⟨hs.1,fun i ↦ hs.2.1 i (),?_,?_⟩
  · intro i j
    have hw := hs.2.2.1 i j
    have h := (abs_sub_le_iff.mp hw).2
    have h' := (abs_sub_le_iff.mp hw).1
    norm_num [start,mindRelation] at h h'
    dsimp only [mindRelation]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro i b
    have hv := hs.2.2.2 i b ()
    have h := (abs_sub_le_iff.mp hv).2
    have h' := (abs_sub_le_iff.mp hv).1
    dsimp only [mindValue]
    fin_cases b <;> norm_num [start,mindValue] at h h' ⊢ <;>
      exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Exactly the 18 source loading rows; D4 contributes no independent noise. -/
def loading (χ : ℝ) : Coord → ℝ
  | .inr (.inr (.inr _)) => 0
  | _ => χ

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Primitive certificate, without an assumed path enclosure or future winner. -/
def box (χ : ℝ) (hχ : 0 < χ) (a : ℚ) (xj : ℝ) (hxj : xj ≤ 4/5)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (select : Bool → ℝ → FiniteActionHistory (Fin 3) → Fin 3)
    (hs : ∀ b, Measurable (Function.uncurry (select b)))
    (draw : Ω → Bool) (hd : Measurable[G.filtration 0] draw) :
    OwnBox (experiment χ hχ a xj G hG (world χ a G select hs draw hd)) 1 where
  starts := {start xj}
  inputs := inputRange
  X := 1
  Xr := 1
  ρW := 9/1000
  ρv := 4/5
  KW := 771/1000000
  Kv := 22/1000
  ϖx := 1/1000
  ϖW := 1/1000
  ϖv := 1/1000
  lam := 1
  allowance := fun _ ↦ 1/1000
  loading := loading χ
  allowance_pos := by intro c; norm_num
  allowance_x := by intro i; rfl
  allowance_W := by intro i j; rfl
  allowance_v := by intro i b t; rfl
  trace_cap := le_rfl
  trace_start := by rintro _ rfl i l; norm_num [start,mindTrace]
  rate_cap := by
    intro l
    norm_num [experiment,mind,EquationInstance.drift,RationalMind.toInstance,data]
  KW_nonneg := by norm_num
  Kv_nonneg := by norm_num
  relation_cap := by
    rintro _ rfl s hb u q _ hu hq i j
    obtain ⟨hx,hr,hW,hv⟩ := box_coefficients xj s hb
    exact (writer_bounds χ a s hx hr hW hv u q hu hq).1 i j
  value_cap := by
    rintro _ rfl s hb u q _ hu hq i b t
    obtain ⟨hx,hr,hW,hv⟩ := box_coefficients xj s hb
    cases t
    exact (writer_bounds χ a s hx hr hW hv u q hu hq).2 i b
  loading_cap := by
    intro s0 _ s _ _ u q _ _ _ c
    change ∑ j, ((mind χ a).amplitude (s,u,q) c j)^2 ≤ _
    simp only [amplitude_eq]
    rcases c with c | (c | (c | c)) <;> simp [loading]
  close_W := by norm_num
  close_v := by norm_num
  close_x := by
    rintro _ rfl i
    have hm : max xj 0 ≤ (4/5:ℝ) := max_le hxj (by norm_num)
    change max (mindActivity (start xj).val i) (1-((1/20:ℚ):ℝ))+2*(1/1000:ℝ) ≤ 1
    fin_cases i <;> norm_num [mindActivity,start]
    linarith [max_le (show max xj 0 ≤ (19/20:ℝ) by linarith) (le_refl (19/20:ℝ))]
  stream := univ
  stream_measurable := MeasurableSet.univ
  failure := 0
  stream_mass := by let := G.probability; simp [experiment]
  start_mem := by intro ω _; rfl
  world_mem := by
    intro ω _ h _ t _
    exact presentation_mem _

/-- The error is the source's eighteen two-sided scalar bills. -/
theorem box_error (χ : ℝ) (hχ : 0 < χ) (a : ℚ) (xj : ℝ) (hxj : xj ≤ 4/5)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (select : Bool → ℝ → FiniteActionHistory (Fin 3) → Fin 3)
    (hs : ∀ b, Measurable (Function.uncurry (select b)))
    (draw : Ω → Bool) (hd : Measurable[G.filtration 0] draw) :
    (box χ hχ a xj hxj G hG select hs draw hd).errorProbability =
      min 1 (36*Real.exp (-(1/1000000/(2*χ^2)))) := by
  simp [OwnBox.errorProbability,box,Finset.sum_filter,loading,hχ.ne',Fintype.sum_sum_type]
  congr 1
  ring_nf

/-- SR16, on the actual native run with its own innovation, for either D10 rule. -/
theorem finite_event (χ : ℝ) (hχ : 0 < χ) (a : ℚ) (xj : ℝ) (hxj : xj ≤ 4/5)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (select : Bool → ℝ → FiniteActionHistory (Fin 3) → Fin 3)
    (hs : ∀ b, Measurable (Function.uncurry (select b)))
    (draw : Ω → Bool) (hd : Measurable[G.filtration 0] draw) :
    let E := experiment χ hχ a xj G hG (world χ a G select hs draw hd)
    ∃ good : Set Ω, MeasurableSet good ∧
      1-min 1 (36*Real.exp (-(1/1000000/(2*χ^2)))) ≤ G.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          InCorridorBox (start xj).val 1 1 (9/1000) (4/5) ((E.supportHistory ω).state t) ∧
          ∀ c, |(E.supportHistory ω).driver t.toNNReal c| < 1/1000 := by
  dsimp only
  obtain ⟨good,hm,_,hp,hgood⟩ :=
    (box χ hχ a xj hxj G hG select hs draw hd).event (by rfl)
  rw [box_error] at hp
  exact ⟨good,hm,hp,hgood⟩

end
end MindFormal.ResponsiveSearch
