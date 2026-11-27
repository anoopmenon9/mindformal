import MindFormal.Example.CashDirect.Calendar

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CashDirect
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

def inputSet : Set (Content → ℝ) := {u | (∀ i, 0 ≤ u i ∧ u i ≤ 2) ∧ u 3 = 0}

theorem box_arrays {s : MindState Content 2 Unit Unit}
    (hs : InCorridorBox start.val 1 3 (1/1000000000000) 2 s) :
    PhysicalMindState s ∧ (∀ i, |mindActivity s i| ≤ 1) ∧
    (∀ i, |mindTrace s i ()| ≤ 3) ∧ (∀ i j, |mindRelation s i j| ≤ 1) ∧
    ∀ i b, |mindValue s i b ()| ≤ 221/100 := by
  refine ⟨⟨fun i ↦ (hs.1 i).1,fun i l ↦ (hs.2.1 i l).1⟩,
    fun i ↦ ?_,fun i ↦ ?_,fun i j ↦ ?_,fun i b ↦ ?_⟩
  · rw [abs_of_nonneg (hs.1 i).1]
    exact (hs.1 i).2
  · rw [abs_of_nonneg (hs.2.1 i ()).1]
    exact (hs.2.1 i ()).2
  · have h := hs.2.2.1 i j
    rw [start_arrays.2.1 i j,sub_zero] at h
    exact h.trans (by norm_num)
  · have h0 : |mindValue start.val i b ()| ≤ 21/100 := by
      fin_cases i <;> fin_cases b <;>
        norm_num [start,data,mindValue]
    calc
      _ ≤ |mindValue s i b ()-mindValue start.val i b ()|+
          |mindValue start.val i b ()| := by
        simpa only [sub_add_cancel] using
          (abs_add_le (mindValue s i b ()-mindValue start.val i b ())
            (mindValue start.val i b ()))
      _ ≤ 2+21/100 := add_le_add (hs.2.2.2 i b ()) h0
      _ = _ := by norm_num

theorem relation_cap {s : MindState Content 2 Unit Unit}
    (hs : InCorridorBox start.val 1 3 (1/1000000000000) 2 s)
    (u q : Content → ℝ) (hu : u ∈ inputSet) (hq : ∀ i, q i ∈ ({0,1}:Set ℝ))
    (i j : Content) :
    |assembledDrift mind.drift u q s (.inl (i,j))| ≤ 1/100000000000000000000 := by
  obtain ⟨_,hx,hr,hW,_⟩ := box_arrays hs
  have hq' (i : Content) : |q i| ≤ 1 := by
    rcases hq i with h | h <;> simp_all
  have hd : |mind.drift.drive (u i) (q i) (mindValue s i)| ≤ 3 := by
    rw [drive_eq]
    calc
      _ ≤ |u i|+|small*q i| := abs_add_le _ _
      _ ≤ 2+small*1 := add_le_add
        (by rw [abs_of_nonneg (hu.1 i).1]; exact (hu.1 i).2)
        (by rw [abs_mul,abs_of_nonneg (by norm_num [small])];
            exact mul_le_mul_of_nonneg_left (hq' i) (by norm_num [small]))
      _ ≤ 3 := by norm_num [small]
  have hp : |∑ l, mindRelation s i l*mindActivity s l| ≤ 4 := by
    calc
      _ ≤ ∑ l, |mindRelation s i l*mindActivity s l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Content, (1:ℝ)*1 := Finset.sum_le_sum fun l _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hW i l) (hx l) (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num [Content]
  have ha : |mind.drift.drive (u i) (q i) (mindValue s i)-
      ∑ l, mindRelation s i l*mindActivity s l| ≤ 7 :=
    (abs_sub _ _).trans (by linarith)
  have hb : |mindTrace s j ()-mindRelation s i j| ≤ 4 :=
    (abs_sub _ _).trans (by linarith [hr j,hW i j])
  have hg := gain_bound (fun a b ↦ |assembledResidual mind.drift u s a b|)
    (fun _ _ ↦ abs_nonneg _)
  change |((1-mind.drift.β)*mind.drift.presence (mindTrace s j)*
      (mind.drift.drive (u i) (q i) (mindValue s i)-
        ∑ l, mindRelation s i l*mindActivity s l)+
      mind.drift.β*mindActivity s i*(mind.drift.presence (mindTrace s j)-
        mindRelation s i j))*mind.drift.gain _| ≤ _
  rw [presence_eq,abs_mul]
  have hβ : mind.drift.β = 1/2 := by
    norm_num [mind,data,RationalMind.toInstance,EquationInstance.drift]
  rw [hβ]
  have hpre : |(1-(1/2:ℝ))*mindTrace s j ()*
      (mind.drift.drive (u i) (q i) (mindValue s i)-
        ∑ l, mindRelation s i l*mindActivity s l)+
      (1/2)*mindActivity s i*(mindTrace s j ()-mindRelation s i j)| ≤ 13 := by
    calc
      _ ≤ |(1-(1/2:ℝ))*mindTrace s j ()*
          (mind.drift.drive (u i) (q i) (mindValue s i)-
            ∑ l, mindRelation s i l*mindActivity s l)|+
          |(1/2)*mindActivity s i*(mindTrace s j ()-mindRelation s i j)| := abs_add_le _ _
      _ ≤ (1/2)*3*7+(1/2)*1*4 := by
        simp only [abs_mul]
        simp only [show |1-(1/2:ℝ)| = 1/2 by norm_num,
          show |(1/2:ℝ)| = 1/2 by norm_num]
        gcongr
        · exact hr j
        · exact hx i
      _ ≤ 13 := by norm_num
  exact (mul_le_mul hpre hg (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem value_cap {s : MindState Content 2 Unit Unit}
    (hs : InCorridorBox start.val 1 3 (1/1000000000000) 2 s)
    (u q : Content → ℝ) (hu : u ∈ inputSet) (i : Content) (b : Fin 2) :
    |assembledDrift mind.drift u q s (.inr (.inr (.inl (i,b,()))))| ≤ 11 := by
  obtain ⟨hphys,hx,hr,_,hv⟩ := box_arrays hs
  have hrate (j : Content) : |assembledPresenceRate mind.drift s j| ≤ 1/1000 := by
    rw [presence_rate s hphys,abs_mul,abs_of_nonneg (by norm_num [small])]
    exact (mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add (hx j) (hr j)))
      (by norm_num [small])).trans (by norm_num [small])
  have ht : mind.drift.τ () = 1 := by
    norm_num [mind,data,RationalMind.toInstance,EquationInstance.drift]
  have hc (j : Content) : |assembledPresenceRate mind.drift s j-
      mind.drift.presence (mindTrace s j)/mind.drift.τ ()| ≤ 3001/1000 := by
    rw [ht,div_one,presence_eq]
    exact (abs_sub _ _).trans (by linarith [hr j,hrate j])
  have hδ : |assembledResidual mind.drift u s () b| ≤ 27 := by
    rw [assembledResidual,reward_silent u hu.2,zero_add]
    calc
      _ ≤ ∑ j, |(assembledPresenceRate mind.drift s j-
          mind.drift.presence (mindTrace s j)/mind.drift.τ ())*mindValue s j b ()| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Content, (3001/1000:ℝ)*(221/100) := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hc j) (hv j b) (abs_nonneg _) (by norm_num)
      _ ≤ 27 := by norm_num [Content]
  change |mind.drift.presence (mindTrace s i)*mind.drift.η b*
    mind.drift.response (assembledResidual mind.drift u s ()) b| ≤ _
  rw [presence_eq,response_eq,abs_mul,abs_mul]
  exact (mul_le_mul (mul_le_mul (hr i) (eta_bound b) (abs_nonneg _) (by norm_num))
    hδ (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem presentation_primary (changed : Bool) (t : ℝ) : presentation changed t 3 = 0 := by
  unfold presentation
  split_ifs <;> norm_num [fullSupport]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem world_inputs (changed : Bool)
    (t : ℝ) (h : FiniteActionHistory Content) :
    feedbackInput (presentation changed) horizon
      small 0 1 2 (t,h) ∈ inputSet := by
  have hb := feedback_bounds (scale := small) (cap := 1)
    (presentation_bounds changed) (by norm_num [small])
    horizon 0 1 2 (t,h)
  constructor
  · intro i
    exact ⟨(hb i).1,(hb i).2.trans (by norm_num [small])⟩
  · simp [feedbackInput,presentation_primary]

/-- Primitive coefficient closure, uniformly over all histories and focus
modes. No enclosure of an actual path is provided as data. -/
def box (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (changed : Bool) :
    OwnBox (experiment G hG changed) horizon where
  starts := {start}
  inputs := inputSet
  X := 1
  Xr := 3
  ρW := 1/1000000000000
  ρv := 2
  KW := 1/100000000000000000000
  Kv := 11
  ϖx := allowance
  ϖW := allowance
  ϖv := allowance
  lam := small
  allowance := fun _ ↦ allowance
  loading := fun _ ↦ epsilon
  allowance_pos := fun _ ↦ by norm_num [allowance]
  allowance_x := fun _ ↦ le_rfl
  allowance_W := fun _ _ ↦ le_rfl
  allowance_v := fun _ _ _ ↦ le_rfl
  trace_cap := by norm_num
  trace_start := by
    intro s0 hs i l
    rcases Set.mem_singleton_iff.mp hs with rfl
    rw [start_arrays.2.2.1]
    split_ifs <;> norm_num
  rate_cap := fun _ ↦ by
    norm_num [experiment,mind,data,RationalMind.toInstance,EquationInstance.drift,small]
  KW_nonneg := by norm_num
  Kv_nonneg := by norm_num
  relation_cap := by
    intro s0 hs s hbox u q _ hu hq i j
    rcases Set.mem_singleton_iff.mp hs with rfl
    exact relation_cap hbox u q hu hq i j
  value_cap := by
    intro s0 hs s hbox u q _ hu _ i b t
    rcases Set.mem_singleton_iff.mp hs with rfl
    exact value_cap hbox u q hu i b
  loading_cap := by
    intro s0 hs s _ _ u q _ _ _ c
    change (∑ j, (epsilon*(data.loading c j : ℝ))^2) ≤ epsilon^2
    exact loading_square c
  close_W := by norm_num [horizon,allowance]
  close_v := by norm_num [horizon,allowance]
  close_x := by
    intro s0 hs i
    rcases Set.mem_singleton_iff.mp hs with rfl
    rw [start_arrays.1]
    norm_num [experiment,mind,data,RationalMind.toInstance,EquationInstance.drift,allowance]
  stream := univ
  stream_measurable := MeasurableSet.univ
  failure := 0
  stream_mass := by
    let := G.probability
    change 1-0 ≤ G.μ.real univ
    simp
  start_mem := fun _ _ ↦ rfl
  world_mem := by
    intro ω _ h _ t _
    exact world_inputs changed t (actionPast t h)

theorem error_small (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (changed : Bool) : (box G hG changed).errorProbability < 1/100 := by
  have hlarge : (100000:ℝ) ≤ Real.exp (allowance^2/(2*epsilon^2*(horizon:ℝ))) := by
    have he := Real.add_one_le_exp (allowance^2/(2*epsilon^2*(horizon:ℝ)))
    norm_num [allowance,epsilon,horizon] at he ⊢
    linarith
  have he : Real.exp (-(allowance^2/(2*epsilon^2*(horizon:ℝ)))) ≤ 1/100000 := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hlarge
  have hform : (box G hG changed).errorProbability = min 1
      (32*(2*Real.exp (-(allowance^2/(2*epsilon^2*(horizon:ℝ)))))) := by
    simp [OwnBox.errorProbability,box,epsilon,Coord,Content,Fintype.card_sum,
      Fintype.card_prod]
  rw [hform]
  exact (min_le_right _ _).trans_lt (by linarith)

def GoodRun (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (changed : Bool) (ω : Ω) : Prop :=
  (experiment G hG changed).own.data.toPhysicalNoiseData.Good ω ∧
    ∀ t ∈ Icc (0:ℝ) horizon,
      InCorridorBox start.val 1 3 (1/1000000000000) 2
        (((experiment G hG changed).supportHistory ω).state t) ∧
      ∀ c, |((experiment G hG changed).supportHistory ω).driver t.toNNReal c| < allowance

theorem good_event (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (changed : Bool) :
    ∃ good : Set Ω, MeasurableSet good ∧
      99/100 < G.μ.real good ∧ ∀ ω ∈ good, GoodRun G hG changed ω := by
  obtain ⟨good,hm,_,hmass,hgood⟩ := (box G hG changed).event le_rfl
  refine ⟨good,hm,?_,hgood⟩
  have he := error_small G hG changed
  change 1-(box G hG changed).errorProbability ≤ G.μ.real good at hmass
  linarith

end
end MindFormal.CashDirect
