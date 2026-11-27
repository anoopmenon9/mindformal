import MindFormal.Run.A695LearningValue.ZeroReference
import MindFormal.Run.ActualWriting
import MindFormal.Tools.A695LearningValue.CommonLinearFlow

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- The original III equation with flat equal presences and zero primary
delivery produces a common value translation. All values keep moving;
there is no value reset or deleted contributor. -/
theorem flat_value_flow_prefix {N n : ℕ} [NeZero N]
    (G : PhysicalGlobalData N n Unit Unit) (hG : G.driver = 0)
    {P eta : ℝ} (heta : 0 ≤ eta)
    {t : ℝ} (ht : 0 ≤ t)
    (hpres : ∀ i z, z ∈ Icc 0 t → actualPresence G i z = P)
    (hrate : ∀ i z, z ∈ Icc 0 t → assembledPresenceRate G.data (G.state z) i = 0)
    (hrew : ∀ z, z ∈ Icc 0 t → ∀ b, G.data.reward (G.input z) b = 0)
    (htau : G.data.τ () = 1) (hEta : ∀ b, G.data.η b = eta)
    (hk : ∀ z b, G.data.response z b = z b)
    (b : Fin n) (i : Fin N) :
    mindValue (G.state t) i b () = mindValue (G.state 0) i b ()+
      ((∑ j,mindValue (G.state 0) j b ())/(N:ℝ))*
        (Real.exp (-((N:ℝ)*(P^2*eta))*t)-1) := by
  let f := fun i : Fin N ↦ fun z : ℝ ↦ mindValue (G.state z) i b ()
  have hc (j : Fin N) : Continuous (f j) := by
    exact (continuous_apply (.inr (.inr (.inl (j,b,()))))).comp G.state.continuous
  have hd (z : ℝ) (hz : z ∈ Icc 0 t) (j : Fin N) :
      assembledDrift G.data (G.input z) (G.pulse z) (G.state z)
        (.inr (.inr (.inl (j,b,())))) = -(P^2*eta)*∑ l,f l z := by
    have hp (l : Fin N) : G.data.presence (mindTrace (G.state z) l) = P := hpres l z hz
    have hq (l : Fin N) := hrate l z hz
    have hres : assembledResidual G.data (G.input z) (G.state z) () b =
        -P*∑ l,f l z := by
      simp only [assembledResidual,hrew z hz b,hq,hp,htau,div_one,zero_sub,zero_add,
        Finset.mul_sum,f]
    simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,hp,hEta,hk,hres]
    ring
  simpa only [Fintype.card_fin] using common_linear_flow f hc
    (a := P^2*eta) (mul_nonneg (sq_nonneg P) heta) ht (by
      intro j s hs
      have hh := zeroReference_increment G hG hs.1 hs.2 (.inr (.inr (.inl (j,b,()))))
      change f j t-f j s=_ at hh
      rw [hh]
      apply intervalIntegral.integral_congr_Ioo_of_le hs.2
      intro z hz
      exact hd z ⟨hs.1.trans hz.1.le,hz.2.le⟩ j) i


theorem flat_value_flow {N n : ℕ} [NeZero N]
    (G : PhysicalGlobalData N n Unit Unit) (hG : G.driver = 0)
    {P eta : ℝ} (heta : 0 ≤ eta)
    (hpres : ∀ i t, 0 ≤ t → actualPresence G i t = P)
    (hrate : ∀ i t, 0 ≤ t → assembledPresenceRate G.data (G.state t) i = 0)
    (hrew : ∀ t, 0 ≤ t → ∀ b, G.data.reward (G.input t) b = 0)
    (htau : G.data.τ () = 1) (hEta : ∀ b, G.data.η b = eta)
    (hk : ∀ z b, G.data.response z b = z b)
    (b : Fin n) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    mindValue (G.state t) i b () = mindValue (G.state 0) i b ()+
      ((∑ j,mindValue (G.state 0) j b ())/(N:ℝ))*
        (Real.exp (-((N:ℝ)*(P^2*eta))*t)-1) :=
  flat_value_flow_prefix G hG heta ht
    (fun j z hz ↦ hpres j z hz.1) (fun j z hz ↦ hrate j z hz.1)
    (fun z hz ↦ hrew z hz.1) htau hEta hk b i

end
end MindFormal.A695LearningValue
