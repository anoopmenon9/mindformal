import MindFormal.Chapters.Ch20.OmissionTests.L84.TailIntegrals

set_option linter.style.header false

/-! Integrated full-II bills for the particular omission construction.
Every prediction column and both writers contribute to the bill. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {C : Type*} [Fintype C]

/-- A complete prediction row is charged against total physical activity.
The weights may have either sign. -/
theorem prediction_abs_bill (W x : C → ℝ) {M S : ℝ}
    (hM : 0 ≤ M) (hW : ∀ j, |W j| ≤ M)
    (hx : ∀ j, 0 ≤ x j) (hS : ∑ j, x j ≤ S) :
    |∑ j, W j * x j| ≤ M*S := by
  calc
    _ ≤ ∑ j, |W j*x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, M*x j := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (hx j)]
      exact mul_le_mul_of_nonneg_right (hW j) (hx j)
    _ = M*(∑ j, x j) := (Finset.mul_sum _ _ _).symm
    _ ≤ M*S := mul_le_mul_of_nonneg_left hS hM

/-- No individual source or prediction term is suppressed in the bound. -/
theorem full_error_abs_bill (W x : C → ℝ) {M S E e : ℝ}
    (hM : 0 ≤ M) (hW : ∀ j, |W j| ≤ M)
    (hx : ∀ j, 0 ≤ x j) (hS : ∑ j, x j ≤ S) (he : |e| ≤ E) :
    |e-∑ j, W j*x j| ≤ E+M*S :=
  (abs_sub _ _).trans (add_le_add he (prediction_abs_bill W x hM hW hx hS))

/-- The source trace is retained as a time-dependent multiplier. Binding
is paid through the receiver's activity, including at a silent sender. -/
theorem writer_abs_bill {β m pr xi error w K P M : ℝ}
    (hβ : β ∈ Icc (0 : ℝ) 1) (hm : 0 ≤ m)
    (hpr : 0 ≤ pr) (hxi : 0 ≤ xi) (hP : pr ≤ P)
    (he : |error| ≤ K) (hw : |w| ≤ M) :
    |m*writerFactor β pr xi error w| ≤
      m*((1-β)*K*pr+β*(P+M)*xi) := by
  have hb : 0 ≤ 1-β := sub_nonneg.mpr hβ.2
  have hpred : |(1-β)*pr*error| ≤ (1-β)*pr*K := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hb hpr)]
    exact mul_le_mul_of_nonneg_left he (mul_nonneg hb hpr)
  have hdiff : |pr-w| ≤ P+M := by
    exact (abs_sub _ _).trans (add_le_add (by simpa [abs_of_nonneg hpr] using hP) hw)
  have hbind : |β*xi*(pr-w)| ≤ β*xi*(P+M) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hβ.1 hxi)]
    exact mul_le_mul_of_nonneg_left hdiff (mul_nonneg hβ.1 hxi)
  rw [abs_mul, abs_of_nonneg hm]
  apply mul_le_mul_of_nonneg_left _ hm
  unfold writerFactor
  calc
    _ ≤ |(1-β)*pr*error|+|β*xi*(pr-w)| := abs_add_le _ _
    _ ≤ (1-β)*pr*K+β*xi*(P+M) := add_le_add hpred hbind
    _ = _ := by ring

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The actual own-noise row has the displayed bill when the source's
linear presence and constant gain have been instantiated. -/
theorem actual_writer_abs_bill (G : PhysicalGlobalData N n T Λ)
    (i j : Fin N) (l : Λ) {t m M S E P : ℝ}
    (hβ : G.data.β ∈ Icc (0 : ℝ) 1) (hm : 0 ≤ m)
    (hgain : actualGain G t = m)
    (hpresence : actualPresence G j t = mindTrace (G.state t) j l)
    (hM : 0 ≤ M) (hW : ∀ k, |mindRelation (G.state t) i k| ≤ M)
    (hS : ∑ k, G.x t k ≤ S)
    (he : |G.data.drive (G.input t i) (G.pulse t i)
      (mindValue (G.state t) i)| ≤ E)
    (hP : mindTrace (G.state t) j l ≤ P) :
    |assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,j))| ≤
      m*((1-G.data.β)*(E+M*S)*mindTrace (G.state t) j l+
        G.data.β*(P+M)*G.x t i) := by
  have hx : ∀ k, 0 ≤ G.x t k := (G.realPath t).property.1
  have hr : 0 ≤ mindTrace (G.state t) j l := (G.realPath t).property.2 j l
  rw [actual_writer_drift, hgain, hpresence]
  apply writer_abs_bill hβ hm hr (hx i) hP _ (hW j)
  exact full_error_abs_bill _ _ hM hW hx hS he

/-- Carried movement for any physical run follows from its actual
increment equation, without a frozen-coordinate assumption. -/
theorem actual_relation_integral_bill (G : PhysicalGlobalData N n T Λ)
    (i j : Fin N) {s t b : ℝ} (B : ℝ → ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) (hB : IntervalIntegrable B volume s t)
    (hbound : ∀ u ∈ Icc s t,
      |assembledDrift G.data (G.input u) (G.pulse u) (G.state u) (.inl (i, j))| ≤ B u)
    (hnoise : |G.driver t.toNNReal (.inl (i, j)) -
      G.driver s.toNNReal (.inl (i, j))| ≤ b) :
    |mindRelation (G.state t) i j-mindRelation (G.state s) i j| ≤
      (∫ u in s..t, B u)+b := by
  have he := physicalGlobal_increment G (.inl (i,j)) rfl hs hst
  change |G.state t (.inl (i,j))-G.state s (.inl (i,j))| ≤ _
  rw [he]
  have hD := physicalGlobal_drift_coordinate_integrable G (.inl (i,j)) hs hst
  have hI : |∫ u in s..t,
      assembledDrift G.data (G.input u) (G.pulse u) (G.state u) (.inl (i,j))| ≤
      ∫ u in s..t, B u := by
    calc
      _ ≤ ∫ u in s..t,
          |assembledDrift G.data (G.input u) (G.pulse u) (G.state u) (.inl (i,j))| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm
            (f := fun u ↦ assembledDrift G.data (G.input u) (G.pulse u)
              (G.state u) (.inl (i,j))) hst
      _ ≤ _ := intervalIntegral.integral_mono_on hst hD.abs hB hbound
  exact (abs_add_le _ _).trans (add_le_add hI hnoise)

/-- The integrated bill separates total source presence from total
receiver activity. This keeps both writers and the whole prediction row. -/
theorem integrated_writer_bill (G : PhysicalGlobalData N n T Λ)
    (i j : Fin N) (l : Λ) {s t m K P M R A : ℝ}
    (hβ : G.data.β ∈ Icc (0 : ℝ) 1) (hm : 0 ≤ m)
    (hK : 0 ≤ K) (hPM : 0 ≤ P + M)
    (hR : (∫ u in s..t, mindTrace (G.state u) j l) ≤ R)
    (hA : (∫ u in s..t, G.x u i) ≤ A) :
    (∫ u in s..t,
      m*((1-G.data.β)*K*mindTrace (G.state u) j l+G.data.β*(P+M)*G.x u i)) ≤
        m*((1-G.data.β)*K*R+G.data.β*(P+M)*A) := by
  have htr := trace_interval_integrable G j l s t
  have hac := activity_interval_integrable G i s t
  have hb := sub_nonneg.mpr hβ.2
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (htr.const_mul _) (hac.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add
      (mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ (1-G.data.β)*K))
      (mul_le_mul_of_nonneg_left hA (mul_nonneg hβ.1 hPM))) hm

end
end MindFormal.OmissionTests.L84
