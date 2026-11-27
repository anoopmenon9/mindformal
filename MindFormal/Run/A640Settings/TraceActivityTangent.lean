import MindFormal.Run.A640Settings.TraceTangent
import MindFormal.Tools.A640Settings.TraceTangent

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Settings
noncomputable section
open Set Filter
open scoped BigOperators Topology
variable {C T : Type*} {n : ℕ} [Fintype C] [Finite T]
attribute [local instance] Classical.decEq Classical.propDecidable

/-- MS6.2: differentiation of the full activity drift. Every pool
summand is retained. The first velocities of W, x and the value-dependent
drive are derived from the two full ODEs, leaving only the changed D4
velocity. Strict entering branch margins imply local branch agreement. -/
theorem trace_activity_drift_tangent (d : MindDriftData C n T Unit) (rate ζ : ℝ)
    (u q : ℝ → C → ℝ) (u' q' : C → ℝ) (hi lo : ℝ → MindState C n T Unit)
    (h0 : hi 0=lo 0) (hv : ∀ j b a,mindValue (lo 0) j b a=0)
    (hhi : HasDerivAt hi (assembledDrift {d with rate:=fun _ ↦ rate} (u 0) (q 0) (hi 0)) 0)
    (hlo : HasDerivAt lo (assembledDrift d (u 0) (q 0) (lo 0)) 0)
    (hu : HasDerivAt u u' 0) (hq : HasDerivAt q q' 0)
    (hR : d.residue=fun r ↦ ζ*r ())
    (L : C → (ℝ×ℝ) →L[ℝ] ℝ)
    (hD : ∀ i,HasFDerivAt (fun z : (ℝ×ℝ)×(Fin n → T → ℝ) ↦ d.drive z.1.1 z.1.2 z.2)
      ((L i).comp (ContinuousLinearMap.fst ℝ (ℝ×ℝ) (Fin n → T → ℝ))) ((u 0 i,q 0 i),0))
    (hψ : ∀ z,d.transform.ψ z=max z 0)
    (hraw : ∀ j,0<rawStateInput d (u 0) (q 0) (lo 0) j)
    (i : C) (hother : ∀ j,j≠i → mindActivity (lo 0) j=mindTrace (lo 0) j ())
    (j : C) (hbranch : 0<assembledInputs d (u 0) (q 0) (lo 0) j /
      pool d.activity.σ (assembledInputs d (u 0) (q 0) (lo 0))-d.activity.g) :
    let Z := assembledInputs d (u 0) (q 0) (lo 0)
    let P := pool d.activity.σ Z
    HasDerivAt (fun t ↦
      assembledDrift {d with rate:=fun _ ↦ rate} (u t) (q t) (hi t) (.inr (.inl j))-
      assembledDrift d (u t) (q t) (lo t) (.inr (.inl j)))
      (d.activity.ν*ζ*((if j=i then P else 0)-Z j)/P^2*
        (rate-d.rate ())*(mindActivity (lo 0) i-mindTrace (lo 0) i ())) 0 := by
  dsimp only
  let f := fun t ↦ assembledInputs d (u t) (q t) (hi t)
  let g := fun t ↦ assembledInputs d (u t) (q t) (lo t)
  let D := ζ*(rate-d.rate ())*(mindActivity (lo 0) i-mindTrace (lo 0) i ())
  obtain ⟨A,B,hA,hB,hAB⟩ := trace_raw_tangents d rate ζ u q u' q' hi lo
    h0 hv hhi hlo hu hq hR L hD
  have hf k : HasDerivAt (fun t ↦ f t k) (A k) 0 := by
    simpa only [f,assembledInputs,rawInput,rawStateInput,hψ] using
      positive_clip_derivative (hA k) (by simpa only [h0] using hraw k)
  have hg k : HasDerivAt (fun t ↦ g t k) (B k) 0 := by
    simpa only [g,assembledInputs,rawInput,rawStateInput,hψ] using
      positive_clip_derivative (hB k) (hraw k)
  have hfg : f 0=g 0 := by dsimp only [f,g];rw [h0]
  have hp : 0<d.activity.σ+∑ k,g 0 k :=
    add_pos_of_pos_of_nonneg d.activity.σ_pos
      (Finset.sum_nonneg fun k _ ↦ d.transform.nonneg _)
  have hdelta k : A k-B k=if k=i then D else 0 := by
    rw [hAB]
    split_ifs with hk
    · subst k; rfl
    · rw [hother k hk,sub_self,mul_zero]
  have hsum : (∑ k,A k)-(∑ k,B k)=D := by
    rw [← Finset.sum_sub_distrib]
    simp only [hdelta,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hs := paired_share_tangent f g A B d.activity.σ D hfg hf hg hp.ne' hsum j
  have hpf := (HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ ↦ hf k)).const_add d.activity.σ
  have hpg := (HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ ↦ hg k)).const_add d.activity.σ
  have hposlo : 0<g 0 j/(d.activity.σ+∑ k,g 0 k)-d.activity.g := hbranch
  have hposhi : 0<f 0 j/(d.activity.σ+∑ k,f 0 k)-d.activity.g := by rw [hfg];exact hposlo
  have hcf := (((hf j).div hpf (by simpa only [hfg] using hp.ne')).sub_const d.activity.g).continuousAt
  have hcg := (((hg j).div hpg hp.ne').sub_const d.activity.g).continuousAt
  have he : (fun t ↦ normalizedTarget d.activity.σ d.activity.g (f t) j-
      normalizedTarget d.activity.σ d.activity.g (g t) j) =ᶠ[𝓝 0]
      (fun t ↦ f t j/(d.activity.σ+∑ k,f t k)-g t j/(d.activity.σ+∑ k,g t k)) := by
    filter_upwards [hcf.eventually (Ioi_mem_nhds hposhi),hcg.eventually (Ioi_mem_nhds hposlo)]
      with t ht ht'
    change 0<f t j/(d.activity.σ+∑ k,f t k)-d.activity.g at ht
    change 0<g t j/(d.activity.σ+∑ k,g t k)-d.activity.g at ht'
    dsimp only [normalizedTarget,pool]
    rw [max_eq_left ht.le,max_eq_left ht'.le]
    ring
  have ht := hs.congr_of_eventuallyEq he
  have hxhi := hasDerivAt_pi.mp hhi (.inr (.inl j))
  have hxlo := hasDerivAt_pi.mp hlo (.inr (.inl j))
  have hx : HasDerivAt (fun t ↦ mindActivity (hi t) j-mindActivity (lo t) j) 0 0 := by
    convert hxhi.sub hxlo using 1
    · rfl
    · rw [h0]
      change (0:ℝ)=assembledDrift d (u 0) (q 0) (lo 0) (.inr (.inl j))-
        assembledDrift d (u 0) (q 0) (lo 0) (.inr (.inl j))
      simp only [sub_self]
  have hh := (ht.sub hx).const_mul d.activity.ν
  convert hh using 1
  · funext t
    change d.activity.ν*(normalizedTarget d.activity.σ d.activity.g (f t) j-mindActivity (hi t) j)-
      d.activity.ν*(normalizedTarget d.activity.σ d.activity.g (g t) j-mindActivity (lo t) j)=
      d.activity.ν*((normalizedTarget d.activity.σ d.activity.g (f t) j-
        normalizedTarget d.activity.σ d.activity.g (g t) j)-(mindActivity (hi t) j-mindActivity (lo t) j))
    ring
  · rw [hdelta]
    dsimp only [D,g,pool]
    split_ifs <;> ring

end
end MindFormal.A640Settings
