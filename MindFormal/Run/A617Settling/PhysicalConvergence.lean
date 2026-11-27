import MindFormal.Run.A617Settling.PhysicalStability
import Mathlib.Analysis.Normed.Group.Bounded
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Uniform convergence of the original fixed-record physical responses
when bounded inputs and pulses converge in time integral. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory Filter Topology Metric Bornology

theorem physical_fixed_converge {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype T] [Fintype Λ]
    (d : MindDriftData C n T Λ) (hd : PhysicalCoefficientRegularity d)
    {H U : ℝ} (hH : 0 ≤ H) (hU : 0 ≤ U)
    (u q : ℕ → ℝ → C → ℝ) (v r : ℝ → C → ℝ)
    (s : ℕ → MindState C n T Λ) (z : MindState C n T Λ)
    (w : C(HorizonTime H, MindState C n T Λ))
    (x : ℕ → C(HorizonTime H, MindState C n T Λ))
    (y : C(HorizonTime H, MindState C n T Λ))
    (hx : ∀ i, PhysicalFixedSolution hH d (u i) (q i) (s i) w (x i))
    (hy : PhysicalFixedSolution hH d v r z w y)
    (hu : ∀ i (t : HorizonTime H), ‖u i t‖ ≤ U)
    (hv : ∀ t : HorizonTime H, ‖v t‖ ≤ U)
    (hun : ∀ i (t : HorizonTime H), 0 ≤ u i t)
    (hvn : ∀ t : HorizonTime H, 0 ≤ v t)
    (hq : ∀ i (t : HorizonTime H) j, q i t j ∈ ({0,1} : Set ℝ))
    (hr : ∀ (t : HorizonTime H) j, r t j ∈ ({0,1} : Set ℝ))
    (hs : Tendsto s atTop (𝓝 z))
    (hi : ∀ i, IntervalIntegrable (fun t ↦ ‖u i t-v t‖+‖q i t-r t‖) volume 0 H)
    (hlim : Tendsto (fun i ↦ ∫ t in (0 : ℝ)..H, (‖u i t-v t‖+‖q i t-r t‖))
      atTop (𝓝 0)) : Tendsto x atTop (𝓝 y) := by
  obtain ⟨S,hS,hSb⟩ := ((isBounded_range_of_tendsto s hs).union
    (isBounded_singleton (x := z))).exists_pos_norm_le
  let u' : Option ℕ → ℝ → C → ℝ := fun a ↦ a.elim v u
  let q' : Option ℕ → ℝ → C → ℝ := fun a ↦ a.elim r q
  let s' : Option ℕ → MindState C n T Λ := fun a ↦ a.elim z s
  let x' : Option ℕ → C(HorizonTime H, MindState C n T Λ) := fun a ↦ a.elim y x
  have hx' a : PhysicalFixedSolution hH d (u' a) (q' a) (s' a) w (x' a) := by
    cases a with
    | none => exact hy
    | some i => exact hx i
  have hu' a (t : HorizonTime H) : ‖u' a t‖ ≤ U := by
    cases a with
    | none => exact hv t
    | some i => exact hu i t
  have hun' a (t : HorizonTime H) : 0 ≤ u' a t := by
    cases a with
    | none => exact hvn t
    | some i => exact hun i t
  have hq' a (t : HorizonTime H) j : q' a t j ∈ ({0,1} : Set ℝ) := by
    cases a with
    | none => exact hr t j
    | some i => exact hq i t j
  have hs' a : ‖s' a‖ ≤ S := by
    apply hSb
    cases a with
    | none => exact Or.inr (mem_singleton z)
    | some i => exact Or.inl (mem_range_self i)
  obtain ⟨R,hR,hRb⟩ := physical_fixed_uniform_bound d hd hH hU hS.le (norm_nonneg w)
    u' q' s' (fun _ ↦ w) x' hx' hu' hun' hq' hs' (fun _ ↦ le_rfl)
  let K : ℝ := fullBoxLipschitz d hd U R
  have hK : 0 ≤ K := (fullBoxLipschitz d hd U R).coe_nonneg
  have hb i : ‖x i-y‖ ≤
      2*(‖s i-z‖+K*(∫ t in (0 : ℝ)..H, (‖u i t-v t‖+‖q i t-r t‖))) *
        Real.exp (2*K*H) := by
    have hI : 0 ≤ ∫ t in (0 : ℝ)..H, (‖u i t-v t‖+‖q i t-r t‖) :=
      intervalIntegral.integral_nonneg hH (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    have he := physical_fixed_stability d hd hH hU hR (u i) (q i) v r (s i) z w w (x i) y
      (hx i) hy (hu i) hv (hun i) hvn (hq i) hr
      (hRb (some i)) (hRb none) (hi i) t
    change ‖x i t-y t‖ ≤ _
    simpa only [sub_self,norm_zero,add_zero] using he
  have hh : Tendsto (fun i ↦
      2*(‖s i-z‖+K*(∫ t in (0 : ℝ)..H, (‖u i t-v t‖+‖q i t-r t‖))) *
        Real.exp (2*K*H)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero,zero_mul] using
      (((tendsto_iff_norm_sub_tendsto_zero.mp hs).add (hlim.const_mul K)).const_mul 2).mul_const
        (Real.exp (2*K*H))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun i ↦ norm_nonneg _) hb hh)

end
end MindFormal.A617Settling
