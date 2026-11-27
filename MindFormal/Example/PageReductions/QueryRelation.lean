import MindFormal.Example.PageReductions.QueryCoefficient
import MindFormal.Example.PageReductions.QueryWindow
import MindFormal.Run.OwnCorridor
set_option linter.style.header false

/-! Continuing query writing closes its own cap, from the entering state. -/
namespace MindFormal.PageReductions.Query
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N : ℕ}

theorem force_nonneg (P : Flat.Parameters N) {U X K : ℝ}
    (hU : 0 ≤ U) (hX : 0 ≤ X) (hK : 0 ≤ K) : 0 ≤ force P U X K := by
  have hβ := P.β_pos.le
  have hε : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  unfold force loss
  positivity

/-- The complete original II bounds its increment; there is no reset at a. -/
theorem relation_move (P : Flat.Parameters N) (hsat : P.saturated = false)
    (R : PhysicalGlobalData N 1 Unit Unit)
    (hd : R.data = canonicalPresenceData (Flat.mind P).drift)
    {a t U X K b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hx : ∀ r ∈ Icc a t, ∀ i, mindActivity (R.state r) i ≤ X)
    (hr : ∀ r ∈ Icc a t, ∀ i, mindTrace (R.state r) i () ≤ X)
    (hW : ∀ r ∈ Icc a t, ∀ i j, |mindRelation (R.state r) i j| ≤ K)
    (hu : ∀ r ∈ Ioc a t, ∀ i, R.input r i ≤ U)
    (hq : ∀ r ∈ Ioc a t, R.pulse r = 0)
    (hw : ∀ i j, |R.driver t.toNNReal (.inl (i, j)) - R.driver a.toNNReal (.inl (i, j))| ≤ b) (i
      j : Fin N) :
    |mindRelation (R.state t) i j-mindRelation (R.state a) i j| ≤
      P.gain*(t-a)*force P U X K+b := by
  have hi : |∫ r in a..t, assembledDrift R.data (R.input r) (R.pulse r)
      (R.state r) (.inl (i,j))| ≤ P.gain*force P U X K*(t-a) := by
    have he := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := t) (C := P.gain*force P U X K)
      (f := fun r ↦ assembledDrift R.data (R.input r) (R.pulse r) (R.state r) (.inl (i,j)))
      (by
        intro r hrs
        rw [uIoc_of_le hat] at hrs
        rw [Real.norm_eq_abs, hd, hq r hrs]
        exact quiet_drift P hsat (R.state r) (R.input r) (R.realPath r).property
          (hx r ⟨hrs.1.le,hrs.2⟩) (hr r ⟨hrs.1.le,hrs.2⟩)
          (hW r ⟨hrs.1.le,hrs.2⟩) (fun k ↦ ⟨R.input_nonneg r k,hu r hrs k⟩) i j)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hat)] using he
  change |R.state t (.inl (i,j))-R.state a (.inl (i,j))| ≤ _
  rw [physicalGlobal_increment R (.inl (i,j)) rfl ha hat]
  exact (abs_add_le _ _).trans (by linarith [hw i j])

/-- Source K0+ell*h*F_Q+bw<K1 closes the entire continuing query cap. -/
theorem relation_closed (P : Flat.Parameters N) (hsat : P.saturated = false)
    (R : PhysicalGlobalData N 1 Unit Unit)
    (hd : R.data = canonicalPresenceData (Flat.mind P).drift)
    (a h : ℝ≥0) {U X K0 K1 b : ℝ}
    (hU : 0 ≤ U) (hX : 0 ≤ X) (hK1 : 0 ≤ K1) (hb : 0 ≤ b)
    (hstart : ∀ i j, |mindRelation (R.state a) i j| ≤ K0)
    (hx : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i, mindActivity (R.state r) i ≤ X)
    (hr : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i, mindTrace (R.state r) i () ≤ X)
    (hu : ∀ r ∈ Ioc (a : ℝ) (a + h), ∀ i, R.input r i ≤ U)
    (hq : ∀ r ∈ Ioc (a : ℝ) (a + h), R.pulse r = 0)
    (hw : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i j,
      |R.driver r.toNNReal (.inl (i, j)) - R.driver a (.inl (i, j))| ≤ b)
    (hclose : K0 + P.gain * h * force P U X K1 + b < K1) :
    ∀ r ∈ Icc (a:ℝ) (a+h), ∀ i j, |mindRelation (R.state r) i j| < K1 := by
  have hF := force_nonneg P hU hX hK1
  have hK : K0 < K1 := by
    have hp := mul_nonneg (mul_nonneg P.gain_pos.le h.coe_nonneg) hF
    linarith
  have hbarr := continuous_prefix_barrier (T := h)
    (fun s (ij : Fin N × Fin N) ↦ |mindRelation (R.state (a+s)) ij.1 ij.2|)
    (fun _ ↦ K1) (fun _ ↦ by unfold mindRelation; fun_prop)
    (fun ij ↦ by simpa using (hstart ij.1 ij.2).trans hK.le) (by
      intro t ht hcap s hs ij
      have hss : (s:ℝ) ≤ h := by exact_mod_cast hs.trans ht
      have hle : (a:ℝ) ≤ a+s := le_add_of_nonneg_right s.coe_nonneg
      have hsub {r : ℝ} (hr : r ∈ Icc (a:ℝ) (a+s)) : r ∈ Icc (a:ℝ) (a+h) :=
        ⟨hr.1,by linarith [hr.2]⟩
      have hc : ∀ r ∈ Icc (a:ℝ) (a+s), ∀ i j, |mindRelation (R.state r) i j| ≤ K1 := by
        intro r hrs i j
        have hdiff : 0 ≤ r-a := sub_nonneg.mpr hrs.1
        have hh := hcap (r-a).toNNReal
          (show (r-a).toNNReal ≤ t from Real.toNNReal_le_iff_le_coe.mpr (by
            have hst : (s:ℝ) ≤ t := by exact_mod_cast hs
            linarith [hrs.2])) (i,j)
        simpa only [Real.coe_toNNReal _ hdiff, add_sub_cancel] using hh
      have hm := relation_move P hsat R hd a.coe_nonneg hle
        (fun r hr ↦ hx r (hsub hr)) (fun r hrs ↦ hr r (hsub hrs)) hc
        (fun r hr ↦ hu r ⟨hr.1,(hsub ⟨hr.1.le,hr.2⟩).2⟩)
        (fun r hr ↦ hq r ⟨hr.1,(hsub ⟨hr.1.le,hr.2⟩).2⟩)
        (by simpa using hw (a+s) ⟨hle,by linarith⟩) ij.1 ij.2
      have hab := abs_sub_le (mindRelation (R.state (a+s)) ij.1 ij.2)
        (mindRelation (R.state a) ij.1 ij.2) 0
      simp only [sub_zero] at hab
      have hmono := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hss P.gain_pos.le) hF
      simp only [add_sub_cancel_left] at hm
      linarith [hstart ij.1 ij.2])
  intro r hr i j
  have hdiff : 0 ≤ r-a := sub_nonneg.mpr hr.1
  have hh := hbarr (r-a).toNNReal
    (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2])) (i,j)
  simpa only [Real.coe_toNNReal _ hdiff, add_sub_cancel] using hh

end
end MindFormal.PageReductions.Query
