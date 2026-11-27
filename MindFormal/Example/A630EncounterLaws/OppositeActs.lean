import MindFormal.Example.A630EncounterLaws.OppositeWindows
import MindFormal.Example.A630EncounterLaws.OppositePerturbation
import MindFormal.Run.ConditionalRoutes.Native

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency true

namespace MindFormal.A630EncounterLaws.Opposite
noncomputable section
open Set MeasureTheory A595Carried A640Settings
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem score_error (k : Fin 3) (up : Bool) (x y : State) {δ : ℝ}
    (hδ : 0<δ) (he : ‖x-y‖<δ) : |score k up x-score k up y|<2*δ := by
  have hx := (norm_le_pi_norm (x-y) (.inr (.inl (port up)))).trans_lt he
  have hv := (norm_le_pi_norm (x-y) (.inr (.inr (.inl (port up,0,()))))).trans_lt he
  have hw := (norm_le_pi_norm (x-y) (.inr (.inr (.inl (port up,1,()))))).trans_lt he
  change |mindActivity x (port up)-mindActivity y (port up)|<δ at hx
  change |mindValue x (port up) 0 ()-mindValue y (port up) 0 ()|<δ at hv
  change |mindValue x (port up) 1 ()-mindValue y (port up) 1 ()|<δ at hw
  unfold score
  split_ifs
  · rcases abs_lt.mp hx with ⟨hx1,hx2⟩
    rcases abs_lt.mp hv with ⟨hv1,hv2⟩
    rcases abs_lt.mp hw with ⟨hw1,hw2⟩
    apply abs_lt.mpr
    constructor <;> linarith
  · simpa only [add_zero] using hx.trans (by linarith)

theorem native_guard (G : PhysicalGlobalData 3 2 Unit Unit)
    (k : Fin 3) (up high : Bool) (ε bar : ℝ)
    (hr : G.reads=(mind k up high ε bar).reads) (t : ℝ) (i : Fin 3) :
    G.reads.guards false (G.realPath t) i=
      if i=port up then score k up (G.state t)-bar else -1 := by
  rw [hr]
  fin_cases k <;> cases up <;> fin_cases i <;>
    norm_num [mind,Source.withGain,RationalMind.toInstance,data,Nonidentification.data,
      PhysicalNativeReads.guards,physicalReadState,RationalMind.readMap,linearRead_apply,
      score,port,Fin.sum_univ_succ]
  all_goals
    simp only [PhysicalGlobalData.state,ContinuousMap.coe_mk] <;> ring

def actEvent {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
    (hB : CompletedEquationGround B) (k : Fin 3) (up high : Bool) (ε bar : ℝ)
    (hε : 0<ε) (h : ℝ≥0) : Set Ω :=
  ConditionalRoutes.answerEvent (experiment B hB k up high ε bar hε horizon) h 0 h (port up)

theorem actEvent_measurable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
    (hB : CompletedEquationGround B) (k : Fin 3) (up high : Bool) (ε bar : ℝ)
    (hε : 0<ε) (h : ℝ≥0) : MeasurableSet (actEvent B hB k up high ε bar hε h) :=
  ConditionalRoutes.answerEvent_measurable _ _ _ _ _

/-- Each knob admits a strict probability increase and a strict decrease
toward a named output. The bar, initial state, world, other primitives and
positive original noise amplitude agree within each low/high pair. -/
theorem opposite_act_probabilities {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (k : Fin 3) (up : Bool) :
    ∃ h : ℝ≥0,∃ bar ε : ℝ,∃ hε : 0<ε,
      0<h ∧ h<horizon ∧
      B.μ.real (actEvent B hB k up (!up) ε bar hε h)≤1/100 ∧
      99/100≤B.μ.real (actEvent B hB k up up ε bar hε h) := by
  let := B.probability
  obtain ⟨h,bar,δ,hh,hhH,hδ,hsmall,hlarge⟩ := reference_window k up
  let H : ℝ≥0 := ⟨h,hh.le⟩
  obtain ⟨ε,hε,good,hgm,hgp,hgood⟩ := paired_event B hB k up hδ
    (p:=1/100) (by norm_num) bar
  have he (z : Ω) (hz : z∈good) (high : Bool) (t : ℝ) (ht : t∈Icc 0 h) :
      |score k up (((experiment B hB k up high ε bar hε horizon).supportHistory z).state t)-
        curve k up high t|<2*δ := by
    have htH : t∈Icc (0:ℝ) horizon := ⟨ht.1,ht.2.trans hhH.le⟩
    have hc : curve k up high t=score k up ((reference k up high).state t) := by
      rw [curve,comparison_state _ _ _ t htH]
    rw [hc]
    exact score_error k up _ _ hδ ((hgood z hz high).2 t htH)
  have hsubset : good⊆actEvent B hB k up up ε bar hε H := by
    intro z hz
    let E := experiment B hB k up up ε bar hε horizon
    let G := E.supportHistory z
    have hscore : bar<score k up (G.state h) := by
      have hp := (abs_lt.mp (he z hz up h ⟨hh.le,le_rfl⟩)).1
      linarith
    have hq : 0≤G.reads.guards false (G.realPath h) (port up) := by
      rw [native_guard G k up up ε bar rfl,ite_eq_left rfl]
      linarith
    obtain ⟨t,i,hi,ht⟩ := native_qualified_by ((G.native H false).search 0)
      (by rw [(G.native H false).initial_release];exact ⟨hh.le,le_rfl⟩) (port up) hq
    have ha := ((G.native H false).search 0).attained t i hi
    have hip : i=port up := by
      have hg := ha.2.2
      change 0≤G.reads.guards false (G.realPath t) i at hg
      rw [native_guard G k up up ε bar rfl] at hg
      split_ifs at hg with hip
      · exact hip
      · norm_num at hg
    subst i
    apply (ConditionalRoutes.answerEvent_iff_native E H 0 H (port up) z).mpr
    refine ⟨0,t,⟨?_,ha.2.1⟩,hi⟩
    simpa only [(G.native H false).initial_release] using ha.1
  have hexclude : actEvent B hB k up (!up) ε bar hε H⊆goodᶜ := by
    intro z hz hzg
    let E := experiment B hB k up (!up) ε bar hε horizon
    let G := E.supportHistory z
    obtain ⟨j,t,ht,hact⟩ :=
      (ConditionalRoutes.answerEvent_iff_native E H 0 H (port up) z).mp hz
    have ha := ((G.native H false).search j).attained t (port up) hact |>.2.2
    have hp := (abs_lt.mp (he z hzg (!up) t ht)).2
    have hm := hsmall t ht
    change 0≤G.reads.guards false (G.realPath t) (port up) at ha
    rw [native_guard G k up (!up) ε bar rfl,ite_eq_left rfl] at ha
    linarith
  refine ⟨H,bar,ε,hε,hh,hhH,?_,?_⟩
  · have hm := measureReal_mono (μ:=B.μ) hexclude
    rw [measureReal_compl hgm] at hm
    rw [probReal_univ] at hm
    linarith
  · have hm := measureReal_mono (μ:=B.μ) hsubset
    linarith

end
end MindFormal.A630EncounterLaws.Opposite
