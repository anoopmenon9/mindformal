import MindFormal.Run.RestartedActivity
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem native_read_activity (G : PhysicalGlobalData N n T Λ)
    {a h d0 e b : ℝ} (ha : 0 ≤ a) (_hh : 0 ≤ h) (hd0 : 0 ≤ d0) (he : 0 ≤ e) (hb : 0 ≤ b)
    (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hstart : ∀ i, mindActivity (G.state a) i ≤ d0)
    (hn : ∀ s ∈ Icc a (a + h), ∀ i,
      |G.driver s.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))| ≤ b)
    (hT : ∀ s ∈ Ioc a (a + h), ∀ i, |G.target i s - v i| ≤ e) :
    ∀ t ∈ Icc 0 h,∀ i,
      |mindActivity (G.state (a+t)) i-referenceActivity G.data.activity.ν (v i) 0 t| ≤ d0+e+2*b :=
          by
  intro t ht i
  let lo := max (v i-e) 0
  have hlo : 0 ≤ lo := le_max_right _ _
  have hhi : 0 ≤ v i+e := add_nonneg (hv i) he
  have hlh : lo ≤ v i+e := max_le (by linarith) hhi
  have hh' := G.activity_from_bounds i ha (le_add_of_nonneg_right ht.1) hlo hhi hlh hb
    (fun s hs ↦ by
      have hs' : s ∈ Ioc a (a+h) := ⟨hs.1,by linarith [hs.2,ht.2]⟩
      have hv' := abs_le.mp (hT s hs' i)
      exact ⟨max_le (by linarith) (G.target_bounds i s).1,by linarith⟩)
    (fun s hs ↦ hn s ⟨hs.1,by linarith [hs.2,ht.2]⟩ i)
  have ht0 : a+t-a=t := by ring
  rw [ht0] at hh'
  have hex0 := (Real.exp_pos (-G.data.activity.ν*t)).le
  have hex1 : Real.exp (-G.data.activity.ν*t) ≤ 1 := Real.exp_le_one_iff.mpr
    (by nlinarith [G.data.activity.ν_pos,ht.1])
  have hx0 : 0 ≤ mindActivity (G.state a) i := (G.realPath a).property.1 i
  have hxprod := mul_nonneg hx0 hex0
  have hxhi := mul_le_mul_of_nonneg_right (hstart i) hex0
  have hdprod := mul_nonneg hd0 (sub_nonneg.mpr hex1)
  have heprod := mul_nonneg he hex0
  have hlprod := mul_le_mul_of_nonneg_right (le_max_left (v i-e) 0)
    (sub_nonneg.mpr hex1)
  apply abs_le.mpr
  unfold referenceActivity at hh' ⊢
  constructor <;> nlinarith [hh'.1,hh'.2]

end
end MindFormal.A617Judgment
