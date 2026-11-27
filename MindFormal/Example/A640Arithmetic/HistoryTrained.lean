import MindFormal.Example.A640Arithmetic.HistoryReference
import MindFormal.Example.A640Arithmetic.HistoryNative

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Arithmetic.History
noncomputable section
open Set MeasureTheory TaskPreparations
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem query_error_budget {t : ℝ} (ht : t ≤ 10) :
    (20000*rootTiny+4*tiny+10000*rootTiny*10)*Real.exp ((7/2)*t) < 1/(10:ℝ)^(10:ℕ) := by
  have hp : Real.exp 35 ≤ (3:ℝ)^(35:ℕ) := by
    calc
      _ = Real.exp 1^(35:ℕ) := by rw [← Real.exp_nat_mul];norm_num
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _
  have he := (Real.exp_le_exp.mpr (show (7/2)*t ≤ 35 by linarith)).trans hp
  have hh := mul_le_mul_of_nonneg_left he
    (show 0 ≤ 20000*rootTiny+4*tiny+10000*rootTiny*10 by norm_num [rootTiny,tiny])
  exact hh.trans_lt (by norm_num [rootTiny,tiny])

namespace Corridor
variable {G : PhysicalGlobalData 8 2 Unit Unit} (C : Corridor G true)
include C

theorem trained_target {t : ℝ} (ht : t∈Ioc (0:ℝ) 10)
    (htube : ‖mindActivity (G.state (101+t))-queryReference t‖ ≤ 1/10000) (i : Fin 8) :
    |G.target i (101+t)-checkingTarget (3/2) (1/10) t i| ≤
      10000*rootTiny+(7/2)*‖mindActivity (G.state (101+t))-queryReference t‖ := by
  let x := mindActivity (G.state (101+t))
  let W := fun i j ↦ (checkingLinks (3/2) i j : ℝ)
  let U := checkingCoreInput (1/10)
  let b := queryRaw true x
  have hrows : ∀ i,∑ j,|W i j| ≤ 350 := checking_rows (3/2) (by norm_num)
  have hb0 : ∀ i,0 ≤ b i := by
    have hh := reference_tube_nonnegative U W hrows x (queryReference t) htube
      (query_reference_branch ht.1.le)
    simpa only [b,queryRaw,post_trained,W,U] using hh
  have hsum : ∑ i,b i=90 := by
    dsimp only [b,queryRaw]
    rw [post_trained]
    exact balanced_raw_sum U W (checking_input_sum _) (checking_columns _) x
  have hb : ∀ i,b i∈Icc (0:ℝ) 100 := by
    intro i
    refine ⟨hb0 i,?_⟩
    have hh : b i ≤ ∑ j,b j := Finset.single_le_sum (fun j _ ↦ hb0 j) (Finset.mem_univ i)
    linarith
  have hpool : pool 10 b=100 := by unfold pool;rw [hsum];norm_num
  have hpert := normalized_error
    (fun j ↦ raw (G.state (101+t)) (G.input (101+t)) (G.pulse (101+t)) j) b
    (error:=10000*rootTiny) (by norm_num [rootTiny]) (by norm_num [rootTiny]) hb
    (by rw [hpool];norm_num) (fun j ↦ C.query_raw_error
      (t:=101+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩ j) i
  have hbeq : normalizedTarget 10 (1/100) b i=referenceTarget U W x i := by
    change max (b i/pool 10 b-1/100) 0=max ((U i+∑ j,W i j*x j)/100-1/100) 0
    rw [hpool]
    dsimp only [b,queryRaw]
    rw [post_trained]
  rw [← C.target,hbeq] at hpert
  have hl := referenceTarget_lipschitz U W hrows x (queryReference t) i
  rw [query_reference_target ht.1.le] at hl
  exact (abs_sub_le _ (referenceTarget U W x i) _).trans (add_le_add hpert hl)

theorem trained_activity {t : ℝ} (ht : t∈Icc (0:ℝ) 10) :
    ‖mindActivity (G.state (101+t))-queryReference t‖ < 1/(10:ℝ)^(10:ℕ) := by
  have hh := activity_window_closed G queryReference (checkingTarget (3/2) (1/10))
    query_reference_continuous (checking_reference_continuous (3/2) (1/10)).2 query_reference_conv
    (a:=101) (initial:=20000*rootTiny) (noise:=tiny) (forcing:=10000*rootTiny) (L:=7/2)
    (clearance:=1/10000) 10 (by norm_num) (by norm_num [rootTiny]) tiny_pos.le
    (by norm_num [rootTiny]) (by norm_num) (by rw [C.data,nu]) (by norm_num [rootTiny])
    (fun i ↦ by rw [query_reference_start];exact (C.entering_activity i).le)
    (fun r hr i ↦ C.noise r (by norm_num at hr;exact hr) (.inr (.inl i)))
    (fun r hr ↦ C.trained_target hr) (by
      have hh := query_error_budget (t:=10) le_rfl
      norm_num at hh ⊢
      linarith)
  exact (hh t ht).trans_lt (query_error_budget ht.2)

theorem trained_scores {t : ℝ} (ht : t∈Icc (0:ℝ) 10) (i : Fin 8) :
    |G.reads.scores false (G.realPath (101+t)) i-queryReference t i| < 1/1000000 := by
  have ht' : 101+t∈Icc (0:ℝ) 111 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hx : |mindActivity (G.state (101+t)) i-queryReference t i| < 1/(10:ℝ)^(10:ℕ) :=
    (show |mindActivity (G.state (101+t)) i-queryReference t i| ≤
      ‖mindActivity (G.state (101+t))-queryReference t‖ from
        by simpa only [Pi.sub_apply,Real.norm_eq_abs] using
          norm_le_pi_norm (mindActivity (G.state (101+t))-queryReference t) i).trans_lt
        (C.trained_activity ht)
  have h0 := C.value_coordinate ht' i 0
  have h1 := C.value_coordinate ht' i 1
  rw [C.score]
  rw [show mindActivity (G.state (101+t)) i+mindValue (G.state (101+t)) i 0 ()-
    mindValue (G.state (101+t)) i 1 ()-queryReference t i=
      (mindActivity (G.state (101+t)) i-queryReference t i)+mindValue (G.state (101+t)) i 0 ()-
        mindValue (G.state (101+t)) i 1 () by ring]
  have hh := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hx.le h0.le)) h1.le)
  have hs : 1/(10:ℝ)^(10:ℕ)+20000*tiny < 1/1000000 := by norm_num [tiny]
  linarith

/-- The first eligible query act follows the physically carried
preparation act and selects the prepared five-cent code. -/
theorem trained_first_task : ∃ t∈Ioc (101:ℝ) 111,
    ((G.native horizon false).search 1).event=some (t,4) := by
  have hm := checking_good_margins (by norm_num : (21/200:ℝ) ≤ (3/2)*(1/10))
  apply C.first_task_by_margins 4 (Or.inr rfl)
  · have hh := (abs_lt.mp (C.trained_scores (t:=10) (by norm_num) 4)).1
    norm_num [queryReference,checkingRef,conclusion] at hh hm
    linarith [hm.1]
  · intro t ht j hj ho
    have he : j=3 := ho.resolve_right hj
    subst j
    have htime : t-101∈Icc (0:ℝ) 10 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hs := (abs_lt.mp (C.trained_scores htime 3)).2
    have heq : 101+(t-101)=t := by ring
    rw [heq] at hs
    have hb := hm.2.2 (t-101) htime
    norm_num [queryReference,checkingRef,lure] at hs
    dsimp only [lure] at hb
    linarith

end Corridor
end
end MindFormal.A640Arithmetic.History
