import MindFormal.Example.A695LearningValue.MeanEnvelope
import MindFormal.Tools.A695LearningValue.QuadraticIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.NativeMean
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

def contrast (G : PhysicalGlobalData 4 2 Unit Unit) (b : Fin 2) (t : ℝ) : ℝ :=
  valueDrift G 0 b t-valueDrift G 1 b t

theorem contrast_continuous (G : PhysicalGlobalData 4 2 Unit Unit) (b : Fin 2) :
    Continuous (contrast G b) :=
  (valueDrift_continuous G 0 b).sub (valueDrift_continuous G 1 b)

theorem trace_derivative (G : PhysicalGlobalData 4 2 Unit Unit) (hd : G.data = drift)
    (i : Fin 4) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (r G i) (x G i t-r G i t) (Ici 0) t := by
  change HasDerivWithinAt (fun s ↦ mindTrace (G.state s) i ())
    (mindActivity (G.state t) i-mindTrace (G.state t) i ()) (Ici 0) t
  simpa only [hd,drift_rate,one_mul] using
    physicalGlobal_trace_derivative G t ht i ()

variable {Ω : Type*} [MeasurableSpace Ω]

theorem contrast_limit {noise : ℝ} (hn : 0 < noise)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B)
    (ω : Ω) (b : Fin 2) :
    Tendsto (fun t ↦ (∫ s in (0:ℝ)..t,contrast (native hn B hB false ω) b s)/t^2)
      (𝓝[>] (0:ℝ)) (𝓝 (drift.η b/160)) := by
  let G := native hn B hB false ω
  have hz : r G 0 0-r G 1 0=0 := by
    dsimp only [r,G]
    rw [native_zero]
    norm_num [start,mindTrace]
  have hd := (trace_derivative G (native_drift hn B hB false ω) 0 0 le_rfl).sub
    (trace_derivative G (native_drift hn B hB false ω) 1 0 le_rfl)
  have hrate : (x G 0 0-r G 0 0)-(x G 1 0-r G 1 0)=1/8 := by
    dsimp only [x,r,G]
    rw [native_zero]
    norm_num [start,mindActivity,mindTrace]
  rw [hrate] at hd
  have hl := hasDerivWithinAt_iff_tendsto_slope.mp hd
  have hs : Ici (0:ℝ) \ {0}=Ioi 0 := by
    ext t
    simp only [Set.mem_sdiff,mem_Ici,mem_singleton_iff,mem_Ioi]
    constructor
    · rintro ⟨ht,hn⟩;exact lt_of_le_of_ne ht (Ne.symm hn)
    · intro ht;exact ⟨ht.le,ht.ne'⟩
  rw [hs] at hl
  have hlr : Tendsto (fun t ↦ (r G 0 t-r G 1 t)/t)
      (𝓝[>] (0:ℝ)) (𝓝 (1/8:ℝ)) := by
    change Tendsto (fun t ↦ slope (r G 0-r G 1) 0 t) _ _ at hl
    simpa only [slope_def_field,Pi.sub_apply,hz,sub_zero] using hl
  have hdelta : delta G b 0=1/10 := by
    dsimp only [delta,v,G]
    rw [native_zero]
    norm_num [start,mindValue]
  have hld : Tendsto (delta G b) (𝓝[>] (0:ℝ)) (𝓝 (delta G b 0)) :=
    (delta_continuous G b).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [hdelta] at hld
  have hprod : Tendsto (fun t ↦ (drift.η b*((r G 0 t-r G 1 t)/t))*delta G b t)
      (𝓝[>] (0:ℝ)) (𝓝 (drift.η b*(1/8)*(1/10))) :=
    (tendsto_const_nhds.mul hlr).mul hld
  have he (t : ℝ) : contrast G b t/t=
      (drift.η b*((r G 0 t-r G 1 t)/t))*delta G b t := by
    unfold contrast valueDrift
    ring
  have hf0 : contrast G b 0=0 := by
    unfold contrast valueDrift
    have hh : r G 0 0=r G 1 0 := sub_eq_zero.mp hz
    rw [hh];ring
  have hlf : Tendsto (fun t ↦ contrast G b t/t) (𝓝[>] (0:ℝ))
      (𝓝 (drift.η b/80)) := by
    simp_rw [he]
    convert hprod using 1;congr 1;ring
  convert quadratic_integral_tendsto (contrast G b) (contrast_continuous G b) hf0 hlf
    using 1;congr 1;ring

theorem trace_contrast_bound (G : PhysicalGlobalData 4 2 Unit Unit) (hd : G.data = drift)
    {t A : ℝ} (ht : 0 ≤ t) (hz : r G 0 0 = r G 1 0)
    (hx : ∀ s ∈ Icc 0 t, ∀ i, |x G i s| ≤ A)
    (hr : ∀ s ∈ Icc 0 t, ∀ i, |r G i s| ≤ A) :
    |r G 0 t-r G 1 t| ≤ 4*A*t := by
  have hh (s : ℝ) (hs : s ∈ Icc 0 t) :
      |(x G 0 s-r G 0 s)-(x G 1 s-r G 1 s)| ≤ 4*A := by
    have h0 := abs_sub (x G 0 s) (r G 0 s)
    have h1 := abs_sub (x G 1 s) (r G 1 s)
    have h2 := abs_sub (x G 0 s-r G 0 s) (x G 1 s-r G 1 s)
    linarith [hx s hs 0,hx s hs 1,hr s hs 0,hr s hs 1]
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s (hs : s ∈ Icc 0 t) ↦
      ((trace_derivative G hd 0 s hs.1).sub (trace_derivative G hd 1 s hs.1)).mono
        (fun _ hu ↦ hu.1))
    (fun s hs ↦ by rw [Real.norm_eq_abs];exact hh s hs)
    (convex_Icc (0:ℝ) t) (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl,ht⟩)
    (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)
  simpa only [Pi.sub_apply,hz,sub_self,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht,mul_assoc]
    using he

theorem contrast_bound {noise : ℝ} (hn : 0 < noise) (hn1 : noise ≤ 1)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B) (b : Fin 2) :
    ∀ᵐ ω ∂B.μ, ∀ t ∈ Icc 0 (horizon : ℝ),
      |contrast (native hn B hB false ω) b t| ≤
        (20000*Real.exp (1+4*(maximum B ω)^2))*t := by
  filter_upwards [native_envelope hn hn1 B hB false] with ω he t ht
  let G := native hn B hB false ω
  let M := maximum B ω
  have hz : r G 0 0=r G 1 0 := by
    dsimp only [r,G]
    rw [native_zero]
    norm_num [start,mindTrace]
  have ht0 := ht.1
  have hr := trace_contrast_bound G (native_drift hn B hB false ω)
    (A:=8*Real.exp (M^2)) ht.1 hz
    (fun s hs i ↦ (he s ⟨hs.1,hs.2.trans ht.2⟩).1 i)
    (fun s hs i ↦ (he s ⟨hs.1,hs.2.trans ht.2⟩).2.1 i)
  have heta : |drift.η b| ≤ 2 := by rw [drift_eta];split_ifs <;> norm_num
  have hid : contrast G b t=drift.η b*(r G 0 t-r G 1 t)*delta G b t := by
    unfold contrast valueDrift;ring
  rw [hid,abs_mul,abs_mul]
  have hh := mul_le_mul (mul_le_mul heta hr (abs_nonneg _) (by norm_num))
    ((he t ht).2.2.2 b) (abs_nonneg _) (by positivity)
  apply hh.trans
  have heq : Real.exp (M^2)*Real.exp (1+3*M^2)=Real.exp (1+4*M^2) := by
    rw [← Real.exp_add];congr 1;ring
  calc
    _ = 12352*(Real.exp (M^2)*Real.exp (1+3*M^2))*t := by ring
    _ = 12352*Real.exp (1+4*M^2)*t := by rw [heq]
    _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ ht.1;nlinarith [Real.exp_pos (1+4*M^2)]

end
end MindFormal.A695LearningValue.NativeMean
