import MindFormal.Example.A595Carried.OmissionReference
import MindFormal.Run.A595Carried.NeutralWriteBounds
import MindFormal.Run.OwnCorridor

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {N : ℕ} (P : Parameters) (D : Display N)

theorem reference_field_bound {t K : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hw : ∀ i j, |mindRelation ((reference P D).state t) i j| ≤ K)
    (i j : Fin N) :
    |assembledDrift (reference P D).data ((reference P D).input t)
      ((reference P D).pulse t) ((reference P D).state t) (.inl (i,j))| ≤
      P.m*(1+(N+1)*K) := by
  rw [reference_relation_field P D t ht]
  exact neutral_write_bound _ _ P.m_pos.le P.β_pos.le P.β_lt_one.le hK
    (D.bounds t)
    (fun l ↦ ⟨(reference_caps P D t ht).1 l |>.1,
      ((reference_caps P D t ht).1 l |>.2).trans (by nlinarith [sq_nonneg P.m])⟩)
    (reference_caps P D t ht).2 hw i j

/-- A finite-horizon bootstrap. The coefficient is proportional to the
gain, including the complete prediction loss and binding loss. No relation
cap is placed in the domain of the admitted mind. -/
theorem reference_relation_cap (H : ℝ≥0) (hH : 0 < H)
    (hsmall : (N + 1) * (4 * P.m * H) ≤ 1) :
    ∀ t ∈ Icc (0:ℝ) H, ∀ i j,
      |mindRelation ((reference P D).state t) i j| < 4*P.m*H := by
  let G := reference P D
  let K := 4*P.m*H
  have hHr : 0 < (H:ℝ) := hH
  have hK : 0 < K := by dsimp [K]; nlinarith [mul_pos P.m_pos hHr]
  let f : ℝ≥0 → Fin N × Fin N → ℝ :=
    fun t ij ↦ |mindRelation (G.state t) ij.1 ij.2|
  have hc : ∀ ij, Continuous fun t ↦ f t ij := by
    intro ij
    simpa only [f,mindRelation,Function.comp_def] using
      continuous_abs.comp (((continuous_apply (.inl (ij.1,ij.2))).comp
        G.state.continuous).comp NNReal.continuous_coe)
  have h0 : ∀ ij, f 0 ij ≤ K := by
    intro ij
    dsimp [f,G]
    rw [reference_initial]
    simpa only [mindRelation,Pi.zero_apply,abs_zero] using hK.le
  have hs : ∀ r ≤ H, (∀ s ≤ r, ∀ ij, f s ij ≤ K) →
      ∀ s ≤ r, ∀ ij, f s ij < K := by
    intro r hr hprefix s hs ij
    let F := fun u : ℝ ↦ assembledDrift G.data (G.input u) (G.pulse u)
      (G.state u) (.inl ij)
    have hi : IntervalIntegrable F volume 0 s :=
      physicalGlobal_drift_coordinate_integrable G (.inl ij) le_rfl s.coe_nonneg
    have he : mindRelation (G.state s) ij.1 ij.2=∫ u in (0:ℝ)..s,F u := by
      have hh := physicalGlobal_coordinate_equation G s s.coe_nonneg (.inl ij)
      rw [show G.state 0=0 from reference_initial P D] at hh
      change mindRelation (G.state s) ij.1 ij.2=0+(∫ u in (0:ℝ)..s,F u)+0+0 at hh
      simpa only [zero_add,add_zero] using hh
    have hb : ∀ u ∈ Icc (0:ℝ) s, |F u| ≤ P.m*(1+(N+1)*K) := by
      intro u hu
      exact reference_field_bound P D hu.1 hK.le (fun i j ↦
        hprefix ⟨u,hu.1⟩ (by change u ≤ r; exact hu.2.trans (by exact_mod_cast hs)) (i,j))
        ij.1 ij.2
    have hh := intervalIntegral.integral_mono_on s.coe_nonneg hi.abs
      (intervalIntegrable_const (c := P.m*(1+(N+1)*K))) hb
    rw [intervalIntegral.integral_const] at hh
    simp only [sub_zero,smul_eq_mul] at hh
    have ha := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := F) s.coe_nonneg
    have hsH : (s:ℝ) ≤ H := by exact_mod_cast hs.trans hr
    have h1 : P.m*(1+(N+1)*K) ≤ 2*P.m := by
      change (N+1)*K ≤ 1 at hsmall
      nlinarith [P.m_pos]
    change |mindRelation (G.state s) ij.1 ij.2| < K
    rw [he]
    have h2 := mul_le_mul_of_nonneg_left h1 s.coe_nonneg
    have h3 := mul_le_mul_of_nonneg_left hsH (by linarith [P.m_pos] : 0 ≤ 2*P.m)
    dsimp [K] at hK ⊢
    nlinarith
  have h := continuous_prefix_barrier f (fun _ ↦ K) hc h0 hs
  intro t ht i j
  exact h ⟨t,ht.1⟩ (by exact_mod_cast ht.2) (i,j)

end
end MindFormal.A595Carried.Omission
