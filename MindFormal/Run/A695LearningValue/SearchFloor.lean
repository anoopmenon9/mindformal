import MindFormal.Run.A641Awareness.ReflectionAllowance
import MindFormal.Tools.A695LearningValue.StartOULaw
import MindFormal.Tools.A695LearningValue.Rise
import MindFormal.Tools.A641Awareness.LinearTrials
import MindFormal.Tools.A641Awareness.RepeatedTrials

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory A641Awareness
open scoped NNReal BigOperators
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

/-- SW12 pathwise order on the complete learning run, using its actual
constant original row and the same initial activity. -/
theorem native_search_floor_order (a : A) (H : ℝ≥0) (i : Fin (N a))
    (floor : (E.normal.range a).lower (.inr (.inl i))=some 0)
    (uncapped : (E.normal.range a).upper (.inr (.inl i))=none)
    (L : J → ℝ) (hL : 0 < loadNormSq L)
    (hloading : ∀ t ω j,(E.observed.member a).amplitude
      (E.observed.path a t ω,E.observed.input t ω a,E.observed.rawMode t ω a)
        (.inr (.inl i)) j=L j) :
    ∀ᵐ ω ∂μ,∀ t : HorizonTime (H:ℝ),
      scalarOU H.coe_nonneg
        ⟨(E.observed.member a).activity.ν,(E.observed.member a).activity.ν_pos.le⟩ 0
        (mindActivity (E.observed.path a 0 ω) i)
        (ReflectedOU.loadedPath (Real.sqrt (loadNormSq L))
          (ConstantOU.continuous_version hB L hL) H ω) t ≤
      mindActivity (E.observed.path a ⟨t,t.property.1⟩ ω) i := by
  have hn := native_activity E a H i floor uncapped
  have hc := activity_constant_innovation E a H i (fun _ ↦ L) hloading
  have hb := ConstantOU.driver_original hB L hL H
  filter_upwards [hn,hc,hb] with ω hn hc hb t
  obtain ⟨x,w,f,hx,hw,hf,hd,_⟩ := hn
  have hw' : w=ReflectedOU.loadedPath (Real.sqrt (loadNormSq L))
      (ConstantOU.continuous_version hB L hL) H ω := by
    ext s
    exact (hw s).trans ((hc ⟨s,s.property.1⟩ s.property.2).trans (hb s).symm)
  let ν : ℝ≥0 := ⟨(E.observed.member a).activity.ν,(E.observed.member a).activity.ν_pos.le⟩
  let z := scalarOU H.coe_nonneg ν 0 (x ⟨0,le_rfl,H.coe_nonneg⟩) w
  have hz := scalarOU_dynamics H.coe_nonneg ν 0 (hd.nonnegative ⟨0,le_rfl,H.coe_nonneg⟩) w
  have hh := scalar_same_innovation_order H.coe_nonneg z x w _ f hz hd t
    (by rw [scalarOU_initial H.coe_nonneg ν 0 (hd.nonnegative ⟨0,le_rfl,H.coe_nonneg⟩) w]) (by
      intro s _ hsz
      rw [hf]
      rw [show z.IccExtend H.coe_nonneg s=z s from Set.IccExtend_val _ z s]
      have hT : 0 ≤ target E.observed a ⟨s,s.property.1⟩ ω i := le_max_right _ _
      apply mul_le_mul_of_nonneg_left _ (E.observed.member a).activity.ν_pos.le
      linarith)
  dsimp only [z,ν] at hh
  rw [hw',hx,hx] at hh
  exact hh

/-- The two Gaussian tails bound a hit by H via the actual endpoint event.
The supplied native experiment may retain arbitrary other writers and events. -/
theorem native_sw12 (a : A) (H : ℝ≥0) (hH : 0 < H) (i : Fin (N a))
    (floor : (E.normal.range a).lower (.inr (.inl i))=some 0)
    (uncapped : (E.normal.range a).upper (.inr (.inl i))=none)
    (L : J → ℝ) (hL : 0 < loadNormSq L)
    (hloading : ∀ t ω j,(E.observed.member a).amplitude
      (E.observed.path a t ω,E.observed.input t ω a,E.observed.rawMode t ω a)
        (.inr (.inl i)) j=L j)
    (x₀ b : ℝ) (hx₀ : 0 ≤ x₀) (hb : 0 < b)
    (hstart : ∀ᵐ ω ∂μ,mindActivity (E.observed.path a 0 ω) i=x₀) :
    let ν := (E.observed.member a).activity.ν
    let G := Real.sqrt (loadNormSq L)
    0 < sw12Floor ν G H 0 b ∧
    sw12Floor ν G H 0 b ≤ sw12Floor ν G H x₀ b ∧
    sw12Floor ν G H x₀ b ≤ μ.real {ω | ∃ t : ℝ≥0,t ≤ H ∧
      b ≤ mindActivity (E.observed.path a t ω) i} := by
  let ν : ℝ≥0 := ⟨(E.observed.member a).activity.ν,(E.observed.member a).activity.ν_pos.le⟩
  have hν : 0 < ν := (E.observed.member a).activity.ν_pos
  have hV := (ConstantOU.normalized_brownian hB L hL).toIsPreBrownianReal.isBrownianReal_mk
  have hBV := BrownianFiltration.singleton_natural hV (ConstantOU.measurable_version hB L hL)
  have he : ∀ᵐ ω ∂μ,∀ t,ConstantOU.version hB L hL t ω=
      ConstantOU.version hB L hL t ω := Filter.Eventually.of_forall (fun _ _ ↦ rfl)
  have hf := sw12Floor_minimum hBV hν (Real.sqrt_pos.mpr hL)
    (ConstantOU.continuous_version hB L hL) (ConstantOU.measurable_version hB L hL)
    he hH hx₀ hb
  refine ⟨hf.1,hf.2,?_⟩
  change sw12Floor (ν : ℝ) (Real.sqrt (loadNormSq L)) H x₀ b ≤ _
  rw [← startEndpoint_sw12 hBV hν (Real.sqrt_pos.mpr hL)
    (ConstantOU.continuous_version hB L hL) (ConstantOU.measurable_version hB L hL)
    he hH hx₀ hb.le]
  apply ENNReal.toReal_mono (measure_ne_top μ _)
  apply measure_mono_ae
  filter_upwards [native_search_floor_order E a H i floor uncapped L hL hloading,hstart]
    with ω ho hs hm
  refine ⟨H,le_rfl,hm.trans ?_⟩
  have hh := ho ⟨H,H.coe_nonneg,le_rfl⟩
  rw [hs] at hh
  exact hh

theorem native_rise_block (a : A) (i : Fin (N a))
    (floor : (E.normal.range a).lower (.inr (.inl i))=some 0)
    (uncapped : (E.normal.range a).upper (.inr (.inl i))=none)
    (L : J → ℝ)
    (hloading : ∀ t ω j,(E.observed.member a).amplitude
      (E.observed.path a t ω,E.observed.input t ω a,E.observed.rawMode t ω a)
        (.inr (.inl i)) j=L j)
    (s : ℝ≥0) (K e δ : ℝ) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (c : J → ℝ)
    (control : ∀ (f : J → ℝ) (t : ℝ),(∀ j,|f j-c j*t| ≤ e) →
      |(∑ j,L j*f j)-K*((E.observed.member a).activity.ν+1)*t| ≤ δ) :
    ∀ᵐ ω ∂μ,BrownianFiltration.future B s ω ∈ linearGrid 1 c e →
      K-2*δ ≤ mindActivity (E.observed.path a (s+1) ω) i := by
  let H := s+1
  have hn := native_activity E a H i floor uncapped
  have hc := activity_constant_innovation E a H i (fun _ ↦ L) hloading
  filter_upwards [hn,hc,linearGrid_future_allTime hB 1 s c e] with ω hn hc ht hgrid
  obtain ⟨x,w,f,hx,hw,hf,hd,_⟩ := hn
  let cut : HorizonTime (H:ℝ) := ⟨s,s.coe_nonneg,by simp [H]⟩
  have hunit : (H:ℝ)-cut=1 := by dsimp [H,cut];ring
  have hw' (t : HorizonTime (H:ℝ)) :
      w t=∑ j,L j*(B j ⟨t,t.property.1⟩ ω-B j 0 ω) :=
    (hw t).trans (hc ⟨t,t.property.1⟩ t.property.2)
  have hdriver (t : HorizonTime ((H:ℝ)-cut)) :
      shiftPath cut w t-shiftPath cut w ⟨0,le_rfl,sub_nonneg.mpr cut.property.2⟩=
        ∑ j,L j*(B j (s+⟨t,t.property.1⟩) ω-B j s ω) := by
    change w (shiftTime cut t)-w (shiftTime cut
      ⟨0,le_rfl,sub_nonneg.mpr cut.property.2⟩)=_
    have hz : shiftTime cut ⟨0,le_rfl,sub_nonneg.mpr cut.property.2⟩=cut := by
      apply Subtype.ext
      exact add_zero _
    rw [hz,hw',hw',← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change L j*(B j (s+⟨t,t.property.1⟩) ω-B j 0 ω)-
      L j*(B j s ω-B j 0 ω)=_
    ring
  have hh := scalar_rise (sub_nonneg.mpr cut.property.2) hunit
    (E.observed.member a).activity.ν_pos.le hK hδ (shiftPath cut x) (shiftPath cut w)
    (fun t ↦ f ((cut:ℝ)+t))
    (fun t ↦ target E.observed a (((cut:ℝ)+t).toNNReal) ω i) (hd.shift cut)
    (by
      intro t
      have heNN : (((cut:ℝ)+(t:ℝ)).toNNReal : ℝ≥0)=
          ⟨shiftTime cut t,(shiftTime cut t).property.1⟩ := by
        apply Subtype.ext
        exact Real.coe_toNNReal _ (add_nonneg cut.property.1 t.property.1)
      rw [heNN]
      exact hf (shiftTime cut t))
    (fun _ ↦ le_max_right _ _) (by
      intro t
      rw [hdriver]
      apply control _ _
      intro j
      exact ht hgrid j ⟨t,t.property.1⟩ (by
        change (t:ℝ) ≤ 1
        simpa only [hunit] using t.property.2))
  change K-2*δ ≤ x (shiftTime cut ⟨(H:ℝ)-cut,sub_nonneg.mpr cut.property.2,le_rfl⟩) at hh
  rw [hx] at hh
  convert hh using 1
  congr 3
  apply Subtype.ext
  change (H:ℝ)=(cut:ℝ)+((H:ℝ)-cut)
  ring

/-- Positive-loading native learning runs reach the raw awareness level
arbitrarily late. The conditional trials are original-source future increments;
no continuation, successful event, fairness or restart is supplied. -/
theorem native_awareness_recurrent (a : A) (i : Fin (N a))
    (floor : (E.normal.range a).lower (.inr (.inl i))=some 0)
    (uncapped : (E.normal.range a).upper (.inr (.inl i))=none)
    (L : J → ℝ) (hL : 0 < loadNormSq L)
    (hloading : ∀ t ω j,(E.observed.member a).amplitude
      (E.observed.path a t ω,E.observed.input t ω a,E.observed.rawMode t ω a)
        (.inr (.inl i)) j=L j)
    (b : ℝ) (hb : 0 < b) :
    ∀ᵐ ω ∂μ,∀ M : ℕ,∃ k,M ≤ k ∧ b ≤ mindActivity (E.observed.path a k ω) i := by
  let F : Filtration ℕ mΩ := ⟨fun k ↦ ℱ k,
    fun _ _ h ↦ ℱ.mono (Nat.cast_le.mpr h),fun k ↦ ℱ.le k⟩
  let V (k : ℕ) : Set Ω := {ω | b ≤ mindActivity (E.observed.path a k ω) i}
  have hVm (k : ℕ) : MeasurableSet[F k] (V k) :=
    measurableSet_le measurable_const (activity_adapted E.observed a i k).measurable
  apply recurrent_trials μ F V hVm
  intro ε hε
  obtain ⟨c,e,he,hcontrol⟩ := row_linear_control L hL
    ((b+1)*((E.observed.member a).activity.ν+1)) (b:=1/4) (by norm_num)
  let T (k : ℕ) : Set Ω := (BrownianFiltration.future B k) ⁻¹' linearGrid 1 c e
  let p := μ.real ((fun ω j t ↦ B j t ω) ⁻¹' linearGrid 1 c e)
  refine ⟨fun _ ↦ univ,T,p,linearGrid_pos hB 1 c he (by norm_num),
    fun _ ↦ MeasurableSet.univ,?_,?_,?_,?_,?_⟩
  · intro k
    exact (measurableSet_linearGrid 1 c e).preimage (hB.measurable_future k)
  · intro k
    exact linearGrid_future_mass hB 1 k c e
  · intro k
    simpa only [compl_univ,measureReal_empty] using hε.le
  · intro k D hD
    rw [show μ.real (D ∩ T k)=μ.real D*μ.real (T k) from
      linearGrid_future_inter hB 1 k c e hD,linearGrid_future_mass hB 1 k c e]
  · intro k
    have hr := native_rise_block E a i floor uncapped L hloading k (b+1) e (1/4)
      (by linarith) (by norm_num) c hcontrol
    filter_upwards [hr] with ω hr hm
    have hh := hr hm.2
    change b ≤ mindActivity (E.observed.path a (k+1:ℕ) ω) i
    push_cast
    linarith

end
end MindFormal.A695LearningValue
