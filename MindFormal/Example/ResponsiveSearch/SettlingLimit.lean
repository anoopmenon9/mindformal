import MindFormal.Example.ResponsiveSearch.SettlingWorld
import MindFormal.Run.ResponsivePerturbation.LimitIncrements
import MindFormal.Run.ActualWriting
import MindFormal.Run.SupportHistory

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! The complete one-content reference cannot settle. D4 first identifies
any hypothetical limiting activity and trace; III then compares the two
native input phases; I finally excludes their common zero limit. -/
namespace MindFormal.ResponsiveSearch.Settling
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal

abbrev R := referenceData

def phaseStart (b : Bool) (k : ℕ) : ℝ :=
  (2*(k:ℝ)+(if b then 1 else 0))/5+1/20

theorem phaseStart_nonnegative (b : Bool) (k : ℕ) : 0 ≤ phaseStart b k := by
  cases b <;> simp only [phaseStart,Bool.false_eq_true,ite_false,ite_true] <;> positivity

theorem phaseStart_limit (b : Bool) : Tendsto (phaseStart b) atTop atTop := by
  have hh : Tendsto (fun k : ℕ ↦ (2:ℝ)*(k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  exact (((hh.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num)).atTop_add
    tendsto_const_nhds)

theorem phase_input (b : Bool) (k : ℕ) (t : ℝ)
    (ht : t ∈ Icc (phaseStart b k) (phaseStart b k+1/10)) :
    R.input t 0 = if b then 1 else 4 := by
  cases b
  · have hh := input_phase (2*k) t (by dsimp [phaseStart] at ht; push_cast; linarith [ht.1])
      (by dsimp [phaseStart] at ht; push_cast; linarith [ht.2])
    have he : ¬ Even (2*k+1) := by rw [Nat.even_iff]; omega
    simpa only [he,ite_false,Bool.false_eq_true] using hh
  · have hh := input_phase (2*k+1) t
      (by dsimp [phaseStart] at ht; push_cast; linarith [ht.1])
      (by dsimp [phaseStart] at ht; push_cast; linarith [ht.2])
    have he : Even (2*k+1+1) := by rw [Nat.even_iff]; omega
    simpa only [he,ite_true] using hh

/-- Full III for the first element, retaining both D4 and value prediction. -/
theorem value_drift (s : MindState (Fin 1) 2 Unit Unit) (hp : PhysicalMindState s)
    (u q : Fin 1 → ℝ) :
    assembledDrift R.data u q s (.inr (.inr (.inl (0,0,())))) =
      mindTrace s 0 ()/1000*(u 0+(mindActivity s 0-2*mindTrace s 0 ())*mindValue s 0 0 ()) := by
  have hpres : R.data.presenceDerivative (mindTrace s 0) () = 1 := by
    have hh := (data (-3/100)).presenceDerivative_eq (data_admissible (-3/100))
      (mindTrace s 0) (hp.2 0) ()
    rw [show R.data.presenceDerivative =
      ((data (-3/100)).drift (data_admissible (-3/100))).presenceDerivative from rfl]
    convert hh using 1; norm_num [data]
  simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl]
  have hresponse (z : Fin 2 → ℝ) : R.data.response z 0 = z 0 := by
    simp [R,referenceData,mind,EquationInstance.drift,RationalMind.toInstance,data]
  rw [hresponse]
  have hreward : R.data.reward u 0 = u 0 := by
    simp [R,referenceData,mind,EquationInstance.drift,RationalMind.toInstance,
      data]
  simp only [assembledResidual,hreward,assembledPresenceRate,
    Fintype.sum_unique]
  simp only [show (default:Fin 1) = 0 from Subsingleton.elim _ _,
    show (default:Unit) = () from rfl]
  rw [hpres]
  norm_num [R,referenceData,mind,EquationInstance.drift,RationalMind.toInstance,data]
  ring

/-- Each continuous phase drift is a polynomial of the complete state. -/
def phaseDrift (u : ℝ) (s : MindState (Fin 1) 2 Unit Unit) : ℝ :=
  mindTrace s 0 ()/1000*(u+(mindActivity s 0-2*mindTrace s 0 ())*mindValue s 0 0 ())

theorem phaseDrift_continuous (u : ℝ) : Continuous (phaseDrift u) := by
  unfold phaseDrift mindTrace mindActivity mindValue
  fun_prop

theorem value_phase_increment (b : Bool) (k : ℕ) :
    mindValue (R.state (phaseStart b k+1/10)) 0 0 ()-
      mindValue (R.state (phaseStart b k)) 0 0 () =
      ∫ s in phaseStart b k..phaseStart b k+1/10,
        phaseDrift (if b then 1 else 4) (R.state s) := by
  have hh := physicalGlobal_increment R (.inr (.inr (.inl (0,0,())))) rfl
    (phaseStart_nonnegative b k) (show phaseStart b k ≤ phaseStart b k+1/10 by linarith)
  have hz (t : ℝ) : R.driver t.toNNReal (.inr (.inr (.inl (0,0,())))) = 0 := rfl
  rw [hz,hz,sub_self,add_zero] at hh
  change mindValue _ _ _ _-mindValue _ _ _ _ = _ at hh
  rw [hh]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (show phaseStart b k ≤ phaseStart b k+1/10 by linarith)] at ht
  calc
    _ = phaseDrift (R.input t 0) (R.state t) :=
      value_drift (R.state t) (R.realPath t).property (R.input t) (R.pulse t)
    _ = _ := by rw [phase_input b k t ht]

/-- D4 forces any finite limiting activity and trace to agree. -/
theorem limiting_trace (s : MindState (Fin 1) 2 Unit Unit)
    (hs : Tendsto R.state atTop (𝓝 s)) : mindActivity s 0 = mindTrace s 0 () := by
  have hx := ((continuous_apply (.inr (.inl (0:Fin 1)))).tendsto s).comp hs
  have hr := ((continuous_apply (.inr (.inr (.inr ((0:Fin 1),()))))).tendsto s).comp hs
  have hlim := hx.sub hr
  have hh := ResponsivePerturbation.window_drift_limit_zero
    (fun t ↦ mindTrace (R.state t) 0 ())
    (fun t ↦ mindActivity (R.state t) 0-mindTrace (R.state t) 0 ())
    (fun k : ℕ ↦ (k:ℝ)) 1 (mindTrace s 0 ())
    (mindActivity s 0-mindTrace s 0 ()) (by norm_num) hr hlim tendsto_natCast_atTop_atTop
    (fun k ↦ (((continuous_apply _).comp R.state.continuous).sub
      ((continuous_apply _).comp R.state.continuous)).intervalIntegrable _ _) (by
      intro k
      have hi := physicalGlobal_increment R (.inr (.inr (.inr (0,())))) rfl
        (Nat.cast_nonneg k) (show (k:ℝ) ≤ k+1 by linarith)
      have hrate : R.data.rate () = 1 := by
        norm_num [R,referenceData,mind,EquationInstance.drift,RationalMind.toInstance,data]
      change mindTrace (R.state ((k:ℝ)+1)) 0 ()-mindTrace (R.state k) 0 () =
        (∫ t in (k:ℝ)..k+1, R.data.rate ()*
          (mindActivity (R.state t) 0-mindTrace (R.state t) 0 ()))+(0-0) at hi
      simpa only [hrate,one_mul,add_zero,sub_zero] using hi)
  linarith

/-- Comparing the two native phase equations forces any hypothetical finite
limit to have zero trace and hence zero activity. -/
theorem limiting_zero (s : MindState (Fin 1) 2 Unit Unit)
    (hs : Tendsto R.state atTop (𝓝 s)) : mindActivity s 0 = 0 ∧ mindTrace s 0 () = 0 := by
  have hv := ((continuous_apply (.inr (.inr (.inl ((0:Fin 1),(0:Fin 2),()))))).tendsto s).comp hs
  have hp (b : Bool) : phaseDrift (if b then 1 else 4) s = 0 := by
    exact ResponsivePerturbation.window_drift_limit_zero
      (fun t ↦ mindValue (R.state t) 0 0 ())
      (fun t ↦ phaseDrift (if b then 1 else 4) (R.state t)) (phaseStart b) (1/10)
      (mindValue s 0 0 ()) (phaseDrift (if b then 1 else 4) s) (by norm_num) hv
      (((phaseDrift_continuous _).tendsto s).comp hs) (phaseStart_limit b)
      (fun _ ↦ ((phaseDrift_continuous _).comp R.state.continuous).intervalIntegrable _ _)
      (value_phase_increment b)
  have h1 := hp true
  have h4 := hp false
  simp only [Bool.false_eq_true,ite_false,ite_true,phaseDrift] at h1 h4
  have he := limiting_trace s hs
  constructor <;> nlinarith

/-- Every late input still has at least one unit; the vanishing recurrent
term at a zero activity limit cannot suppress its positive normalized target. -/
theorem positive_target_of_zero_limit (s : MindState (Fin 1) 2 Unit Unit)
    (hs : Tendsto R.state atTop (𝓝 s)) (hx : mindActivity s 0 = 0) :
    ∀ᶠ t in atTop, (2/5:ℝ) ≤ R.target 0 t := by
  have hWx := (((continuous_apply (.inl ((0:Fin 1),(0:Fin 1)))).tendsto s).comp hs).mul
    (((continuous_apply (.inr (.inl (0:Fin 1)))).tendsto s).comp hs)
  change Tendsto (fun t ↦ mindRelation (R.state t) 0 0*mindActivity (R.state t) 0)
    atTop (𝓝 (mindRelation s 0 0*mindActivity s 0)) at hWx
  rw [hx,mul_zero] at hWx
  have hlate := (tendsto_order.mp hWx).1 (-1/10) (by norm_num)
  filter_upwards [hlate,eventually_ge_atTop (0:ℝ)] with t hWt ht
  have hin : 1 ≤ R.input t 0 := by
    rw [physicalGlobal_input_eq R t.toNNReal t ⟨ht,Real.le_coe_toNNReal t⟩]
    exact (input_bounds _ 0).1
  have hu0 : 0 ≤ R.input t 0 := by linarith
  have hdrive := (drive_bounds hu0 (R.pulse_mem t 0) (mindValue (R.state t) 0)).1
  have hr0 := (R.realPath t).property.2 0 ()
  let J := assembledInputs R.data (R.input t) (R.pulse t) (R.state t) 0
  have hJe : J = max (drive (R.input t 0) (R.pulse t 0) (mindValue (R.state t) 0)+
      mindTrace (R.state t) 0 ()/100+
        mindRelation (R.state t) 0 0*mindActivity (R.state t) 0) 0 := by
    have htransform (z : ℝ) : R.data.transform.ψ z = max z 0 := rfl
    have hD : R.data.drive = drive := rfl
    have hres (r : Unit → ℝ) : R.data.residue r = r ()/100 := by
      norm_num [R,referenceData,mind,EquationInstance.drift,RationalMind.toInstance,data]
      ring
    simp only [J,assembledInputs,htransform,rawInput,hD,hres,Fin.sum_univ_one]
  have hJ : (9/10:ℝ) ≤ J := by
    rw [hJe]
    change 0 ≤ mindTrace (R.state t) 0 () at hr0
    exact (show (9/10:ℝ) ≤ _ by linarith).trans (le_max_left _ _)
  have htarg : R.target 0 t = max (J/(1+J)-1/20) 0 := by
    have hσ : R.data.activity.σ = 1 := by
      norm_num [R,referenceData,mind,EquationInstance.drift,RationalMind.toInstance,data]
    have hg : R.data.activity.g = (1/20:ℝ) := by
      norm_num [R,referenceData,mind,EquationInstance.drift,RationalMind.toInstance,data]
    simp only [PhysicalGlobalData.target,normalizedTarget,pool,Fin.sum_univ_one]
    rw [hσ,hg]
  rw [htarg]
  apply le_trans _ (le_max_left _ _)
  have hd : 0 < 1+J := by linarith
  have hdiv : 9/20 ≤ J/(1+J) := (le_div_iff₀ hd).mpr (by linarith)
  linarith

/-- The source's admitted responsive primitives have a native complete
reference with no finite limit of the complete state. -/
theorem no_settled_limit : ¬ ∃ s : MindState (Fin 1) 2 Unit Unit,
    Tendsto R.state atTop (𝓝 s) := by
  rintro ⟨s,hs⟩
  have hz := (limiting_zero s hs).1
  have hx := ((continuous_apply (.inr (.inl (0:Fin 1)))).tendsto s).comp hs
  change Tendsto (fun t ↦ mindActivity (R.state t) 0) atTop (𝓝 (mindActivity s 0)) at hx
  rw [hz] at hx
  have hsmall := (tendsto_order.mp hx).2 (1/10) (by norm_num)
  have htarget := positive_target_of_zero_limit s hs hz
  have hf : ∀ᶠ t in atTop, (3/10:ℝ) ≤ R.target 0 t-mindActivity (R.state t) 0 := by
    filter_upwards [hsmall,htarget] with t hx ht
    linarith
  apply ResponsivePerturbation.positive_windows_impossible
    (fun t ↦ mindActivity (R.state t) 0)
    (fun t ↦ R.target 0 t-mindActivity (R.state t) 0)
    (fun k : ℕ ↦ (k:ℝ)) 1 (3/10) 0 (by norm_num) (by norm_num) hx
    tendsto_natCast_atTop_atTop hf
  · intro k
    exact ((R.target_integrable 0 (show (0:ℝ) ≤ k+1 by positivity)).mono_set (by
      rw [uIcc_of_le (show (k:ℝ) ≤ k+1 by linarith),uIcc_of_le (by positivity)]
      exact Icc_subset_Icc (Nat.cast_nonneg _) le_rfl)).sub
        (((continuous_apply _).comp R.state.continuous).intervalIntegrable _ _)
  · intro k
    have hi := R.activity_increment 0 (Nat.cast_nonneg k) (show (k:ℝ) ≤ k+1 by linarith)
    have hmono : MonotoneOn (fun t ↦ R.realPush t 0) (Ici 0) :=
      (physicalGlobal_reflection_field R 0).2.2.1
    have hp := hmono (a := (k:ℝ)) (b := k+1)
      (by simpa only [mem_Ici] using (Nat.cast_nonneg k : (0:ℝ) ≤ k))
      (by simp only [mem_Ici]; positivity) (show (k:ℝ) ≤ k+1 by linarith)
    have hν : R.data.activity.ν = 1 := by
      norm_num [R,referenceData,mind,EquationInstance.drift,RationalMind.toInstance,data]
    have hdr (t : ℝ) : R.driver t.toNNReal (.inr (.inl 0)) = 0 := rfl
    simp only [hν,one_mul,hdr,sub_self,add_zero] at hi
    linarith

end
end MindFormal.ResponsiveSearch.Settling
