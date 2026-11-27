import MindFormal.Tools.A641Practice.TeachingError
import MindFormal.Run.A595Carried.Trace

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {N n K : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def cueLinks (G : PhysicalGlobalData N n T Λ) (i : Fin N) (cue : Fin K → Fin N)
    (t : ℝ) (j : Fin K) : ℝ := G.W t i (cue j)
def cueInnovation (G : PhysicalGlobalData N n T Λ) (i : Fin N) (cue : Fin K → Fin N)
    (t : ℝ) (j : Fin K) : ℝ := G.driver t.toNNReal (.inl (i,cue j))

/-- Subtracting the averaged comparison from the actual complete II
coordinate defines the residual. No predictor, value, gain, focus, trace,
episode order or action return is removed from the actual drift. -/
def teachingResidual (G : PhysicalGlobalData N n T Λ) (i : Fin N) (cue : Fin K → Fin N)
    (d binding m₁ m₂ mcap forcing : ℝ) (t : ℝ) (j : Fin K) : ℝ :=
  assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,cue j))-
    (forcing-teachingMatrix d binding m₁ m₂ mcap (cueLinks G i cue t) j)

theorem cueMean_integral (f : ℝ → Fin K → ℝ) {a b : ℝ}
    (hf : ∀ j,IntervalIntegrable (fun s ↦ f s j) volume a b) :
    (∫ s in a..b,cueMean (f s))=cueMean (fun j ↦ ∫ s in a..b,f s j) := by
  simp only [cueMean,intervalIntegral.integral_div]
  rw [intervalIntegral.integral_finsetSum (fun j _ ↦ hf j)]

theorem teaching_mean_drift (hK : 0<K) (d binding m₁ m₂ mcap forcing : ℝ)
    (v R : Fin K → ℝ) :
    cueMean (fun j ↦ forcing-teachingMatrix d binding m₁ m₂ mcap v j+R j)=
      forcing-teachingAverage K d binding m₁ m₂ mcap*cueMean v+cueMean R := by
  change cueMean (((fun _ : Fin K ↦ forcing)-teachingMatrix d binding m₁ m₂ mcap v)+R)=_
  rw [cueMean_add,cueMean_sub,cueMean_const hK,cueMean_matrix hK]

theorem teaching_projection_equations (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    (cue : Fin K → Fin N) (hK : 0<K) (d binding m₁ m₂ mcap forcing : ℝ)
    {H : ℝ} (hH : 0≤H) :
    let W := cueLinks G i cue
    let ξ := cueInnovation G i cue
    let R := teachingResidual G i cue d binding m₁ m₂ mcap forcing
    (∀ j,IntervalIntegrable (fun s ↦ R s j) volume 0 H) ∧
    (∀ t∈Icc 0 H,cueMean (W t)=cueMean (W 0)+
      (∫ s in (0:ℝ)..t,forcing-teachingAverage K d binding m₁ m₂ mcap*cueMean (W s)+cueMean (R s))+
        cueMean (ξ t)) ∧
    ∀ j t,t∈Icc 0 H → W t j-cueMean (W t)=W 0 j-cueMean (W 0)+
      (∫ s in (0:ℝ)..t,-teachingPerp d binding m₁ m₂ mcap*(W s j-cueMean (W s))+
        (R s j-cueMean (R s)))+(ξ t j-cueMean (ξ t)) := by
  dsimp only
  let W := cueLinks G i cue
  let ξ := cueInnovation G i cue
  let R := teachingResidual G i cue d binding m₁ m₂ mcap forcing
  let F := fun s j ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i,cue j))
  have hW : Continuous W := by unfold W cueLinks PhysicalGlobalData.W mindRelation;fun_prop
  have hQ : Continuous (fun s ↦ teachingMatrix d binding m₁ m₂ mcap (W s)) := by
    unfold teachingMatrix
    fun_prop
  have hF j {t : ℝ} (ht : 0≤t) : IntervalIntegrable (fun s ↦ F s j) volume 0 t :=
    physicalGlobal_drift_coordinate_integrable G (.inl (i,cue j)) le_rfl ht
  have hR j : IntervalIntegrable (fun s ↦ R s j) volume 0 H := by
    exact (hF j hH).sub ((intervalIntegrable_const (c:=forcing)).sub
      (((continuous_apply j).comp hQ).intervalIntegrable _ _))
  have hfull s j : F s j=forcing-teachingMatrix d binding m₁ m₂ mcap (W s) j+R s j := by
    dsimp only [F,R,teachingResidual,W]
    ring
  have hmean s : cueMean (F s)=forcing-teachingAverage K d binding m₁ m₂ mcap*cueMean (W s)+cueMean (R s) := by
    rw [show F s=(fun j ↦ forcing-teachingMatrix d binding m₁ m₂ mcap (W s) j+R s j)
      by funext j;exact hfull s j]
    exact teaching_mean_drift hK _ _ _ _ _ _ _ _
  have hinc j {t : ℝ} (ht : 0≤t) : W t j=W 0 j+(∫ s in (0:ℝ)..t,F s j)+ξ t j := by
    have hh := physicalGlobal_increment G (.inl (i,cue j)) rfl le_rfl ht
    change W t j-W 0 j=(∫ s in (0:ℝ)..t,F s j)+
      (ξ t j-G.driver (0:ℝ).toNNReal (.inl (i,cue j))) at hh
    rw [Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,sub_zero] at hh
    linarith only [hh]
  have hm {t : ℝ} (ht : 0≤t) : cueMean (W t)=cueMean (W 0)+
      (∫ s in (0:ℝ)..t,cueMean (F s))+cueMean (ξ t) := by
    have hh := congrArg cueMean (funext (fun j ↦ hinc j ht))
    change cueMean (W t)=cueMean (W 0+(fun j ↦ ∫ s in (0:ℝ)..t,F s j)+ξ t) at hh
    rwa [cueMean_add,cueMean_add,← cueMean_integral F (fun j ↦ hF j ht)] at hh
  refine ⟨hR,fun t ht ↦ ?_,fun j t ht ↦ ?_⟩
  · simpa only [hmean] using hm ht.1
  · have hi := intervalIntegral.integral_sub (f:=fun s ↦ F s j) (g:=fun s ↦ cueMean (F s))
      (hF j ht.1)
      (by
        simpa only [cueMean,Finset.sum_apply] using
          (IntervalIntegrable.sum Finset.univ (fun k _ ↦ hF k ht.1)).div_const (K:ℝ))
    have hd s : F s j-cueMean (F s)=
        -teachingPerp d binding m₁ m₂ mcap*(W s j-cueMean (W s))+(R s j-cueMean (R s)) := by
      rw [hfull s j,hmean]
      have hmat := cueMatrix_deviation hK d binding m₁ m₂ mcap (W s) j
      rw [cueMean_matrix hK] at hmat
      linarith only [hmat]
    simp_rw [hd] at hi
    linarith only [hinc j ht.1,hm ht.1,hi]

/-- AS6.4, with the exact signed projected residual integrals retained.
The displayed primitive allowances are on the actual original cumulative
innovations. Unequal entering links remain in two explicit decaying modes. -/
theorem native_teaching_error (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    (cue : Fin K → Fin N) (hK : 0<K) (d binding m₁ m₂ mcap forcing start : ℝ)
    (hr : 0<teachingPerp d binding m₁ m₂ mcap)
    (ha : 0<teachingAverage K d binding m₁ m₂ mcap)
    {H ε b : ℝ} (hH : 0≤H)
    (hres : ∀ t∈Icc 0 H,∀ j,|teachingResidual G i cue d binding m₁ m₂ mcap forcing t j|≤ε)
    (hnoise : ∀ t∈Icc 0 H,∀ j,|cueInnovation G i cue t j|≤b) :
    let W := cueLinks G i cue
    let R := teachingResidual G i cue d binding m₁ m₂ mcap forcing
    let ξ := cueInnovation G i cue
    let a := teachingAverage K d binding m₁ m₂ mcap
    let r := teachingPerp d binding m₁ m₂ mcap
    ∀ j,
      W H j-teachingCurve a forcing start H=
        Real.exp (-a*H)*(cueMean (W 0)-start)+Real.exp (-r*H)*(W 0 j-cueMean (W 0))+
        residualIntegral a (fun s ↦ cueMean (R s)) H+
        residualIntegral r (fun s ↦ R s j-cueMean (R s)) H+
        innovationIntegral a (fun s ↦ cueMean (ξ s)) H+
        innovationIntegral r (fun s ↦ ξ s j-cueMean (ξ s)) H ∧
      |W H j-teachingCurve a forcing start H|≤
        Real.exp (-a*H)*|cueMean (W 0)-start|+Real.exp (-r*H)*|W 0 j-cueMean (W 0)|+
        ε/a*(1-Real.exp (-a*H))+2*ε/r*(1-Real.exp (-r*H))+6*b := by
  dsimp only
  let W := cueLinks G i cue
  let R := teachingResidual G i cue d binding m₁ m₂ mcap forcing
  let ξ := cueInnovation G i cue
  let a := teachingAverage K d binding m₁ m₂ mcap
  let r := teachingPerp d binding m₁ m₂ mcap
  obtain ⟨hR,hm,hd⟩ := teaching_projection_equations G i cue hK d binding m₁ m₂ mcap forcing hH
  have hmc : Continuous (fun s ↦ cueMean (W s)) := by
    unfold W cueLinks cueMean PhysicalGlobalData.W mindRelation
    fun_prop
  have hnc : Continuous (fun s ↦ cueMean (ξ s)) := by
    unfold ξ cueInnovation cueMean
    fun_prop
  have hRmi : IntervalIntegrable (fun s ↦ cueMean (R s)) volume 0 H := by
    simpa only [cueMean,Finset.sum_apply] using
      (IntervalIntegrable.sum Finset.univ (fun j _ ↦ hR j)).div_const (K:ℝ)
  have hn₀ : ∀ j,ξ 0 j=0 := by intro j; dsimp only [ξ,cueInnovation];rw [Real.toNNReal_zero,G.driver_zero];rfl
  have hmn₀ : cueMean (ξ 0)=0 := by simp only [cueMean,hn₀,Finset.sum_const_zero,zero_div]
  have hM := teaching_scalar_variation ha hH (fun s ↦ cueMean (W s)) (fun s ↦ cueMean (ξ s))
    (fun s ↦ cueMean (R s)) hmc.continuousOn hnc.continuousOn hmn₀ hRmi hm
  intro j
  have hwc : Continuous (fun s ↦ W s j) := by unfold W cueLinks PhysicalGlobalData.W mindRelation;fun_prop
  have hjnc : Continuous (fun s ↦ ξ s j) := by unfold ξ cueInnovation;fun_prop
  have hD := teaching_scalar_variation (forcing:=0) hr hH (fun s ↦ W s j-cueMean (W s))
    (fun s ↦ ξ s j-cueMean (ξ s)) (fun s ↦ R s j-cueMean (R s))
    (hwc.sub hmc).continuousOn (hjnc.sub hnc).continuousOn (by rw [hn₀,hmn₀,sub_self])
    ((hR j).sub hRmi) (by simpa only [zero_sub,neg_mul] using hd j)
  have he : W H j-teachingCurve a forcing start H=
      Real.exp (-a*H)*(cueMean (W 0)-start)+Real.exp (-r*H)*(W 0 j-cueMean (W 0))+
      residualIntegral a (fun s ↦ cueMean (R s)) H+
      residualIntegral r (fun s ↦ R s j-cueMean (R s)) H+
      innovationIntegral a (fun s ↦ cueMean (ξ s)) H+
      innovationIntegral r (fun s ↦ ξ s j-cueMean (ξ s)) H := by
    dsimp only [teachingCurve] at hM hD ⊢
    simp only [zero_div,sub_zero] at hD
    linear_combination hM+hD
  refine ⟨he,?_⟩
  have hRm s hs : |cueMean (R s)|≤ε := cueMean_bound hK _ (hres s hs)
  have hRd s hs : |R s j-cueMean (R s)|≤2*ε :=
    (abs_sub _ _).trans (by linarith only [hres s hs j,hRm s hs])
  have hNm s hs : |cueMean (ξ s)|≤b := cueMean_bound hK _ (hnoise s hs)
  have hNd s hs : |ξ s j-cueMean (ξ s)|≤2*b :=
    (abs_sub _ _).trans (by linarith only [hnoise s hs j,hNm s hs])
  have hbM := residualIntegral_bound ha hH _ hRmi hRm
  have hbD := residualIntegral_bound hr hH _ ((hR j).sub hRmi) hRd
  have hnM := innovationIntegral_bound ha hH _ hnc hNm
  have hnD := innovationIntegral_bound hr hH _ (hjnc.sub hnc) hNd
  rw [he]
  calc
    _ ≤ |Real.exp (-a*H)*(cueMean (W 0)-start)|+
        |Real.exp (-r*H)*(W 0 j-cueMean (W 0))|+
        |residualIntegral a (fun s ↦ cueMean (R s)) H|+
        |residualIntegral r (fun s ↦ R s j-cueMean (R s)) H|+
        |innovationIntegral a (fun s ↦ cueMean (ξ s)) H|+
        |innovationIntegral r (fun s ↦ ξ s j-cueMean (ξ s)) H| := by
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)
    _ ≤ _ := by
      rw [abs_mul,abs_of_pos (Real.exp_pos _),abs_mul,abs_of_pos (Real.exp_pos _)]
      change _ ≤ Real.exp (-a*H)*|cueMean (W 0)-start|+
        Real.exp (-r*H)*|W 0 j-cueMean (W 0)|+
        ε/a*(1-Real.exp (-a*H))+2*ε/r*(1-Real.exp (-r*H))+6*b
      change |innovationIntegral r (fun s ↦ ξ s j-cueMean (ξ s)) H|≤2*(2*b) at hnD
      change |residualIntegral r (fun s ↦ R s j-cueMean (R s)) H|≤
        2*ε/r*(1-Real.exp (-r*H)) at hbD
      linarith only [hbM,hbD,hnM,hnD]

end
end MindFormal.A641Practice
