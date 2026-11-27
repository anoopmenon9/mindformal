import MindFormal.Example.Overlap.Parameters
import MindFormal.Example.Coholding.SourceMind
import MindFormal.Tools.Saturation
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! 05.10 §3: eighteen contents in one pool, exact source nonlinear drive.
The absolute-input extension agrees with the printed drive on its whole
physical input domain and supplies harmless global primitive regularity. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Sources := CoholdingExample.Sources 18
abbrev Coord := CoordinateIndex (Fin 18) 1 Unit Unit
abbrev State := MindState (Fin 18) 1 Unit Unit
abbrev Values := Fin 1 → Unit → ℝ

def drive (u q : ℝ) (v : Values) : ℝ :=
  u+a*q+a*Saturation.magnitude u*Saturation.magnitude (v 0 ())

theorem drive_eq {u : ℝ} (hu : 0 ≤ u) (q : ℝ) (v : Values) :
    drive u q v = u+a*q+a*(u/(1+u))*(|v 0 ()|/(1+|v 0 ()|)) := by
  simp [drive,Saturation.magnitude,Saturation.ratio,abs_of_nonneg hu]

/-- Uniform in every learned value and every permitted focus history. -/
theorem drive_bounds {u q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (v : Values) : u ≤ drive u q v ∧ drive u q v ≤ u+2*a := by
  have h1 := Saturation.ratio_bounds (abs_nonneg u)
  have h2 := Saturation.ratio_bounds (abs_nonneg (v 0 ()))
  change 0 ≤ Saturation.magnitude u ∧ Saturation.magnitude u < 1 at h1
  change 0 ≤ Saturation.magnitude (v 0 ()) ∧ Saturation.magnitude (v 0 ()) < 1 at h2
  have hm := mul_nonneg h1.1 h2.1
  have hh := mul_le_mul h1.2.le h2.2.le h2.1 (by norm_num : (0 : ℝ) ≤ 1)
  have ha := a_pos
  dsimp [drive]
  constructor <;> nlinarith [hq.1,hq.2]

theorem drive_local : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦
    drive z.1 z.2.1 z.2.2) := by
  have hu : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hq : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hv : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.2.2 0 ()) :=
    ((LipschitzWith.eval ()).comp ((LipschitzWith.eval 0).comp
      (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd))).locallyLipschitz
  exact (hu.add (localLipschitz_real_mul (LocallyLipschitz.const _) hq)).add
    (localLipschitz_real_mul
      (localLipschitz_real_mul (LocallyLipschitz.const _)
        (Saturation.magnitude_lipschitz.locallyLipschitz.comp hu))
      (Saturation.magnitude_lipschitz.locallyLipschitz.comp hv))

theorem drive_branch_local (q : ℝ) : LocallyLipschitz
    (fun z : ℝ × Values ↦ drive z.1 q z.2) :=
  drive_local.comp (LipschitzWith.prod_fst.locallyLipschitz.prodMk
    ((LocallyLipschitz.const q).prodMk LipschitzWith.prod_snd.locallyLipschitz))

theorem drive_input_mono (q : ℝ) (v : Values) :
    MonotoneOn (fun u ↦ drive u q v) (Ici 0) := by
  intro u hu w hw huw
  change drive u q v ≤ drive w q v
  have hr := Saturation.ratio_strictMono.monotoneOn hu hw huw
  simp only [Saturation.ratio] at hr
  rw [drive_eq hu,drive_eq hw]
  exact add_le_add (add_le_add huw le_rfl)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr a_pos.le)
      (div_nonneg (abs_nonneg _) (by positivity)))

theorem drive_value_mono (u q : ℝ) (v w : Values)
    (h : ∀ b t, |v b t| ≤ |w b t|) : drive u q v ≤ drive u q w := by
  have hr := Saturation.ratio_strictMono.monotoneOn (abs_nonneg (v 0 ()))
    (abs_nonneg (w 0 ())) (h 0 ())
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hr
    (mul_nonneg a_pos.le (Saturation.ratio_bounds (abs_nonneg u)).1))

/-- A rational skeleton for the unchanged primitive fields. Its placeholder
drive/residue/gain are replaced below by the exact real source constants. -/
def base : RationalMind 18 1 Unit Unit Sources :=
  { CoholdingExample.rationalData 18 ⟨1,1,1,by norm_num,by norm_num,by norm_num⟩ with
    σ := 1
    g := 3/100
    β := 1/2
    primary := {16}
    delivery := fun _ _ ↦ 1
    outputValue := fun _ _ ↦ 1
    awarenessBar := 9/100
    attentionBar := 1/5
    actionBar := 3/10 }

theorem base_admissible : base.Admissible := by
  have h := CoholdingExample.rationalData_admissible 18
    ⟨1,1,1,by norm_num,by norm_num,by norm_num⟩
  refine {h with
    σ_pos := by norm_num [base]
    g_pos := by norm_num [base]
    g_lt_one := by norm_num [base]
    β_pos := by norm_num [base]
    β_lt_one := by norm_num [base]
    primary_sensed := by simp [base,CoholdingExample.rationalData]
    delivery_nonneg := fun _ _ ↦ by norm_num [base]
    awareness_nonneg := by norm_num [base] }

def mind (e : ℝ) : EquationInstance 18 1 Unit Unit Sources :=
  {base.toInstance base_admissible e with
    drive := drive
    residue := fun r ↦ a*r ()
    gain := fun _ ↦ m}

theorem regular (e : ℝ) : PresenceIndependentRegularity (mind e).drift := by
  have h := base.regular base_admissible
  refine {h with
    drive := fun q _ ↦ lipschitzOnBalls_of_locallyLipschitz (drive_branch_local q) _
    residue := lipschitzOnBalls_of_locallyLipschitz
      (show ContDiff ℝ 1 (fun r : Unit → ℝ ↦ a*r ()) by fun_prop).locallyLipschitz _
    gain := lipschitzOnBalls_of_locallyLipschitz (LocallyLipschitz.const m) _
    drive_growth := ?_
    gain_bound := ?_ }
  · refine ⟨1+2*a,by have := a_pos; linarith,fun u hu q hq v ↦ ?_⟩
    have hq' : q ∈ Icc (0 : ℝ) 1 := by rcases hq with rfl | rfl <;> norm_num
    have hd := drive_bounds (u := u) hq' v
    change |drive u q v| ≤ _
    rw [abs_of_nonneg (hu.trans hd.1)]
    nlinarith [a_pos,norm_nonneg v]
  · exact ⟨m,m_pos.le,fun _ _ ↦ by change |m| ≤ m; rw [abs_of_pos m_pos]⟩

/-- C1--C3 for all 360 original nonzero sources and all native I--V fields. -/
theorem admission {e : ℝ} (he : 0 < e) : InstanceAdmission (mind e) := by
  have h := base.admission base_admissible he
  refine {h with
    regular := regular e
    drive_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz drive_local _
    residue_growth := primitiveGrowth_of_lipschitz
      (a • (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ)).lipschitzWith _
    drive_nonnegative := ?_
    drive_input_monotone := fun q _ v ↦ drive_input_mono q v
    drive_attended := ?_
    drive_magnitude_monotone := fun u _ q _ v w hvw ↦ drive_value_mono u q v w hvw
    drive_magnitude_bounded := ?_
    drive_zero := ?_
    gain_positive := fun _ _ ↦ m_pos
    gain_monotone := fun _ _ _ _ _ ↦ le_rfl }
  · intro u hu q hq v
    have hq' : q ∈ Icc (0 : ℝ) 1 := by rcases hq with rfl | rfl <;> norm_num
    exact hu.trans (drive_bounds hq' v).1
  · intro u _ v
    change drive u 0 v < drive u 1 v
    simp only [drive,mul_zero,add_zero,mul_one]
    linarith [a_pos]
  · intro u hu q hq v b t
    have hq' : q ∈ Icc (0 : ℝ) 1 := by rcases hq with rfl | rfl <;> norm_num
    have hall (w : Values) : |(mind e).drive u q w| ≤ u+2*a := by
      change |drive u q w| ≤ u+2*a
      have hd := drive_bounds (u := u) hq' w
      exact abs_le.mpr ⟨by have := a_pos; linarith [hd.1],hd.2⟩
    exact ⟨u+2*a,fun _ ↦ hall _⟩
  · intro v
    simp [mind,drive,Saturation.magnitude,Saturation.ratio]

def blank : PhysicalState 18 1 Unit Unit :=
  ⟨0,⟨fun _ ↦ le_rfl,fun _ _ ↦ le_rfl⟩⟩

theorem source_dimensions : Fintype.card Sources = 360 ∧ Fintype.card Coord = 378 := by
  decide +kernel

theorem reward (e : ℝ) (u : Fin 18 → ℝ) (b : Fin 1) :
    (mind e).drift.reward u b = u 16 := by
  change (∑ i : {i // i ∈ base.primary}, (base.delivery b i.val : ℝ)*u i.val) = _
  rw [Finset.sum_coe_sort base.primary (fun i ↦ (base.delivery b i : ℝ)*u i)]
  simp [base]

theorem native_reads (e : ℝ) (z : PhysicalState 18 1 Unit Unit) (i : Fin 18) :
    (mind e).reads.guards true z i = min (mindActivity z.val i-9/100)
      (mindActivity z.val i-1/5) ∧
    (mind e).reads.guards false z i = mindActivity z.val i+mindValue z.val i 0 ()-3/10 := by
  simp [mind,base,RationalMind.toInstance,CoholdingExample.rationalData,
    PhysicalNativeReads.guards,RationalMind.readMap,linearRead,physicalReadState]

end
end MindFormal.OverlapSource
