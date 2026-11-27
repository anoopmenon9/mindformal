import MindFormal.Run.A641Awareness.MeanRows
import MindFormal.Tools.A641Awareness.MeasurableTransport
import MindFormal.Tools.A641Awareness.MeasurableMatrixFamily

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory ReceiptTiming
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

namespace CompleteRowVariation

theorem full_row_system {I : Type*} [Fintype I] (M β e xi : ℝ)
    (C w x : I → ℝ) (j : I) :
    M*((1-β)*C j*(e-∑ k,w k*x k)+β*xi*(C j-w j)) =
      matrixApply (fun j k ↦ -M*((1-β)*C j*x k+β*xi*(if j=k then 1 else 0))) w j+
        M*C j*((1-β)*e+β*xi) := by
  have hs : (∑ k,-M*((1-β)*C j*x k+β*xi*(if j=k then 1 else 0))*w k) =
      (-M*(1-β)*C j)*(∑ k,w k*x k)+(-M*β*xi)*w j := by
    calc
      _ = ∑ k,((-M*(1-β)*C j)*(w k*x k)+if j=k then (-M*β*xi)*w k else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        split_ifs <;> ring
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum]
        simp
  change _ = (∑ k,-M*((1-β)*C j*x k+β*xi*(if j=k then 1 else 0))*w k)+_
  rw [hs]
  ring

def gain (a : A) (ω : Ω) (t : ℝ) : ℝ :=
  rowGain (extendMindData (E.observed.member a).drift)
    (E.observed.input t.toNNReal ω a) (state E.observed a ω t)

def core (a : A) (ω : Ω) (i : Fin (N a)) (t : ℝ) (j k : Fin (N a)) : ℝ :=
  let d := extendMindData (E.observed.member a).drift
  let s := state E.observed a ω t
  (-((1-d.β)*d.presence (mindTrace s j)*mindActivity s k+
    d.β*mindActivity s i*(if j=k then 1 else 0)))

def coefficient (a : A) (ω : Ω) (i : Fin (N a)) (t : ℝ) : Fin (N a) → Fin (N a) → ℝ :=
  gain E a ω t • core E a ω i t

def forcing (a : A) (ω : Ω) (i : Fin (N a)) (t : ℝ) (j : Fin (N a)) : ℝ :=
  let d := extendMindData (E.observed.member a).drift
  let s := state E.observed a ω t
  gain E a ω t*d.presence (mindTrace s j)*
    ((1-d.β)*d.drive (E.observed.input t.toNNReal ω a i)
      (E.observed.rawMode t.toNNReal ω a i) (mindValue s i)+d.β*mindActivity s i)

theorem coefficient_regular (a : A) (ω : Ω) (i : Fin (N a)) (H : ℝ≥0) :
    Measurable (coefficient E a ω i) ∧ ∃ bound : ℝ,0 ≤ bound ∧
      ∀ t ∈ Icc (0 : ℝ) H,‖coefficient E a ω i t‖ ≤ bound := by
  let d := (E.observed.member a).drift
  have hr := extendMindData_regular d (E.admitted a).physical_regular
  have hx (j : Fin (N a)) : Continuous (fun t ↦ mindActivity (state E.observed a ω t) j) :=
    (continuous_apply _).comp (state_continuous E a ω)
  have hc (j : Fin (N a)) : Continuous (fun t ↦
      (extendMindData d).presence (mindTrace (state E.observed a ω t) j)) := by
    apply hr.presence.continuous.comp
    exact continuous_pi fun l ↦ (continuous_apply _).comp (state_continuous E a ω)
  have hcore : Continuous (core E a ω i) := by
    apply continuous_pi
    intro j
    apply continuous_pi
    intro k
    exact (((continuous_const.mul (hc j)).mul (hx k)).add
      ((continuous_const.mul (hx i)).mul continuous_const)).neg
  have hu : Measurable (fun t : ℝ ↦ E.observed.input t.toNNReal ω a) :=
    (measurable_pi_apply a).comp ((measurable_progressive_joint
      E.observed.input_progressive).comp (measurable_id.real_toNNReal.prodMk measurable_const))
  have hg : Measurable (gain E a ω) :=
    (extended_gain_continuous d (E.admitted a).physical_regular).measurable.comp
      (hu.prodMk (state_continuous E a ω).measurable)
  obtain ⟨M,hM,hMb⟩ := hr.gain_bound
  let C : C(HorizonTime (H : ℝ),Fin (N a) → Fin (N a) → ℝ) :=
    ⟨fun t ↦ core E a ω i t,hcore.comp continuous_subtype_val⟩
  refine ⟨hg.smul hcore.measurable,M*‖C‖,mul_nonneg hM (norm_nonneg _),?_⟩
  intro t ht
  rw [coefficient,norm_smul]
  apply mul_le_mul _ (C.norm_coe_le_norm ⟨t,ht⟩) (norm_nonneg _) hM
  exact hMb _

theorem coefficient_prefix (a : A) (i : Fin (N a)) (T : ℝ) (_hT : 0 ≤ T) :
    @Measurable (Ω × HorizonTime T) (Fin (N a) → Fin (N a) → ℝ)
      ((ℱ T.toNNReal).prod inferInstance) inferInstance
      (fun p ↦ coefficient E a p.1 i p.2) := by
  let u := E.observed.input
  let st := fun ω t ↦ state E.observed a ω t
  let d := (E.observed.member a).drift
  have hu0 := (E.observed.input_progressive T.toNNReal).measurable
  have hp := (E.observed.adapted a).isStronglyProgressive_of_continuous
    (E.observed.continuous a)
  have hs0 := hp.isProgressive T.toNNReal
  have hgain := (extended_gain_continuous d (E.admitted a).physical_regular).measurable
  have hpr := (extendMindData_regular d
    (E.admitted a).physical_regular).presence.continuous.measurable
  let : MeasurableSpace Ω := ℱ T.toNNReal
  let embed : HorizonTime T → Iic T.toNNReal :=
    fun t ↦ ⟨t.val.toNNReal,Real.toNNReal_le_toNNReal t.property.2⟩
  have he : Measurable embed :=
    (measurable_subtype_coe.real_toNNReal).subtype_mk
  have hu : Measurable (fun p : Ω × HorizonTime T ↦
      u p.2.val.toNNReal p.1 a) :=
    (measurable_pi_apply a).comp (hu0.comp
      ((he.comp measurable_snd).prodMk measurable_fst))
  have hs : Measurable (fun p : Ω × HorizonTime T ↦ st p.1 p.2) :=
    hs0.comp
      ((he.comp measurable_snd).prodMk measurable_fst)
  have hg := hgain.comp (hu.prodMk hs)
  have hc (j : Fin (N a)) : Measurable (fun p : Ω × HorizonTime T ↦
      (extendMindData d).presence (mindTrace (st p.1 p.2) j)) := by
    apply hpr.comp
    unfold mindTrace
    exact measurable_pi_iff.mpr fun l ↦ (measurable_pi_apply _).comp hs
  have hx (j : Fin (N a)) : Measurable (fun p : Ω × HorizonTime T ↦
      mindActivity (st p.1 p.2) j) :=
    (measurable_pi_apply _).comp hs
  apply measurable_pi_iff.mpr
  intro j
  apply measurable_pi_iff.mpr
  intro k
  exact hg.mul (((measurable_const.mul (hc j)).mul (hx k)).add
    ((measurable_const.mul (hx i)).mul measurable_const)).neg

def fundamental (a : A) (i : Fin (N a)) (H : ℝ≥0) (ω : Ω) :
    MeasurableFundamental (H : ℝ) (coefficient E a ω i) :=
  Classical.choice (measurable_fundamental_exists H.coe_nonneg
    (coefficient E a ω i) (coefficient_regular E a ω i H).1
    (coefficient_regular E a ω i H).2.choose_spec.1
    (coefficient_regular E a ω i H).2.choose_spec.2)

theorem fundamental_adapted (a : A) (i : Fin (N a)) (H : ℝ≥0) :
    ∀ t ∈ Icc (0:ℝ) H,
      Measurable[ℱ t.toNNReal] (fun ω ↦ (fundamental E a i H ω).U t) ∧
      Measurable[ℱ t.toNNReal] (fun ω ↦ (fundamental E a i H ω).V t) := by
  exact measurable_fundamental_adapted (fun t : ℝ ↦ ℱ t.toNNReal)
    (fun ω ↦ coefficient E a ω i) (coefficient_prefix E a i)
    (fun ω ↦ (coefficient_regular E a ω i H).2) (fundamental E a i H)

theorem writer_decomposition (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ)
    (hp : PhysicalMindState (state E.observed a ω t)) :
    writer E a ω t.toNNReal (.inl (i,j)) =
      matrixApply (coefficient E a ω i t) (fun k ↦ meanWeight E a ω i k t) j+
        forcing E a ω i t j := by
  have he := extendMindData_drift_eq (E.observed.member a).drift
    (E.observed.input t.toNNReal ω a) (E.observed.rawMode t.toNNReal ω a)
    (state E.observed a ω t) (E.observed.input_nonnegative t.toNNReal ω a)
    (E.observed.rawMode_binary t.toNNReal ω a) hp.2
  change assembledDrift (E.observed.member a).drift
    (E.observed.input t.toNNReal ω a) (E.observed.rawMode t.toNNReal ω a)
    (state E.observed a ω t) (.inl (i,j)) = _
  rw [← he]
  unfold coefficient core meanWeight
  have h := full_row_system (gain E a ω t)
    (extendMindData (E.observed.member a).drift).β
    ((extendMindData (E.observed.member a).drift).drive (E.observed.input t.toNNReal ω a i)
      (E.observed.rawMode t.toNNReal ω a i) (mindValue (state E.observed a ω t) i))
    (mindActivity (state E.observed a ω t) i)
    (fun j ↦ (extendMindData (E.observed.member a).drift).presence (mindTrace (state E.observed a ω t) j))
    (fun k ↦ mindRelation (state E.observed a ω t) i k)
    (fun k ↦ mindActivity (state E.observed a ω t) k) j
  convert h using 1
  · dsimp only [assembledDrift,Sum.elim_inl,gain,rowGain]
    ring
  · unfold matrixApply forcing
    simp only [Pi.smul_apply,smul_eq_mul,mul_neg,neg_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    by_cases hj : j=l <;> simp [hj]


/-- Bounded measurable coefficient entries are integrable on every finite
native horizon, including input and mode discontinuities. -/
theorem coefficient_integrable (a : A) (ω : Ω) (i : Fin (N a)) (H : ℝ≥0)
    (j k : Fin (N a)) :
    IntervalIntegrable (fun t ↦ coefficient E a ω i t j k) volume 0 H := by
  obtain ⟨hm,M,hM,hb⟩ := coefficient_regular E a ω i H
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le H.coe_nonneg).mpr
  apply Integrable.of_bound (by fun_prop) M
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact ((norm_le_pi_norm (coefficient E a ω i t j) k).trans
    (norm_le_pi_norm (coefficient E a ω i t) j)).trans (hb t ht)

/-- The complete native row is transported by its internally constructed
fundamental matrix. All original relation innovations stay on one covering
window; no relation regulator or held input is introduced. -/
theorem full_row
    (lower : ∀ a i j,(E.normal.range a).lower (.inl (i,j))=none)
    (upper : ∀ a i j,(E.normal.range a).upper (.inl (i,j))=none) :
    ∀ᵐ ω ∂μ,∀ H : ℝ≥0,∃ k : ℕ,H ≤ (E.equations.window k).time ω ∧
      ∀ a (i : Fin (N a)),let F := fundamental E a i H ω
        (fun j ↦ meanWeight E a ω i j H)=matrixApply (F.U H)
          ((fun j ↦ meanWeight E a ω i j 0)+
            (fun j ↦ ∫ t in (0:ℝ)..(H:ℝ),matrixApply (F.V t) (forcing E a ω i t) j)+
            (fun j ↦ ∑ l,transportedInnovation (fun t ↦ F.V t j l)
              (innovation E k a (.inl (i,l)) ω) H)) := by
  filter_upwards [coordinate_dynamics E,innovation_continuous E,E.observed.physical,
    E.equations.coverage,E.normal.net,E.normal.lower_absent,E.normal.upper_absent]
    with ω he hn hp hc hnet hl hu H
  obtain ⟨k,hk⟩ := hc H
  refine ⟨k,hk,?_⟩
  intro a i
  let F := fundamental E a i H ω
  let v := fun t j ↦ meanWeight E a ω i j t
  let m := fun t j ↦ innovation E k a (.inl (i,j)) ω t
  have hv : Continuous v := by
    unfold v meanWeight mindRelation
    apply continuous_pi
    intro j
    simpa only [Function.comp_def] using
      (continuous_apply (.inl (i,j))).comp (state_continuous E a ω)
  have hm' : Continuous m := continuous_pi fun j ↦ hn k a (.inl (i,j))
  have hd (t : ℝ) (j : Fin (N a)) :=
    writer_decomposition E a ω i j t (hp a t.toNNReal)
  have hprod (j : Fin (N a)) : IntervalIntegrable
      (fun t ↦ matrixApply (coefficient E a ω i t) (v t) j) volume 0 H := by
    apply (IntervalIntegrable.sum Finset.univ
      (fun l _ ↦ (coefficient_integrable E a ω i H j l).mul_continuousOn
        ((continuous_apply l).comp hv).continuousOn)).congr
    intro t _
    simp only [Finset.sum_apply,matrixApply]
    rfl
  have hf (j : Fin (N a)) : IntervalIntegrable (fun t ↦ forcing E a ω i t j) volume 0 H := by
    apply ((he k a H hk (.inl (i,j))).1.sub (hprod j)).congr
    intro t _
    dsimp only [Pi.sub_apply]
    linarith only [hd t j]
  apply F.transport H.coe_nonneg (coefficient_integrable E a ω i H)
    v (forcing E a ω i) m hv hm' hf
  intro t ht j
  have htH : t.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr ht.2
  have hh := (he k a H hk (.inl (i,j))).2 t.toNNReal htH
  have hz : E.observed.push a t.toNNReal ω (.inl (i,j))=0 := by
    rw [hnet a t.toNNReal,Pi.sub_apply,hl a _ (lower a i j),hu a _ (upper a i j),sub_self]
  rw [hz,add_zero,Real.coe_toNNReal _ ht.1] at hh
  have hN0 : m 0 j=0 := by simp [m,innovation,GroupsWorld.rowCont_zero]
  rw [hN0,sub_zero]
  have heq : (∫ s in (0:ℝ)..t,matrixApply (coefficient E a ω i s) (v s) j+
      forcing E a ω i s j)=(∫ s in (0:ℝ)..t,writer E a ω s.toNNReal (.inl (i,j))) := by
    apply intervalIntegral.integral_congr
    intro s _
    exact (hd s j).symm
  rw [heq]
  simp only [v,meanWeight,state,mindRelation,Real.toNNReal_zero]
  change E.observed.path a t.toNNReal ω (.inl (i,j))-
    E.observed.path a 0 ω (.inl (i,j))=_
  change E.observed.path a t.toNNReal ω (.inl (i,j))=_ at hh
  dsimp only [m]
  linarith only [hh]

end CompleteRowVariation
end
end MindFormal.A641Awareness
