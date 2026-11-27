import MindFormal.Run.A695LogicPaper.TC7QuietRetention

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- A complete original column movement is paid by source presence and
receiver activity occupation, charging the entering coefficient itself
in the loss term. A large instruction-row envelope is not paid twice. -/
theorem native_column_carried_occupation_bill (G : PhysicalGlobalData 6 n T Λ)
    (i j : Fin 6) (l : Λ) {a t m M E b : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hβ : G.data.β=(1/2 : ℝ)) (hgain : ∀ s,G.gain s=m)
    (hpresence : ∀ s,G.p s j=mindTrace (G.state s) j l)
    (hx : ∀ s∈Icc a (a+t),∀ k,G.x s k ≤ 2)
    (hW : ∀ s∈Icc a (a+t),∀ k,|G.W s i k| ≤ M)
    (he : ∀ s∈Icc a (a+t),
      |G.data.drive (G.input s i) (G.pulse s i) (mindValue (G.state s) i)| ≤ E)
    (hnoise : ∀ s∈Icc (0 : ℝ) (a+t),|G.driver s.toNNReal (.inl (i,j))| ≤ b) :
    |G.W (a+t) i j-G.W a i j| ≤
      m*(E+12*M+2)*(∫ s in a..(a+t),mindTrace (G.state s) j l)+
        (m*|G.W a i j|/2)*(∫ s in a..(a+t),G.x s i)+4*b := by
  have hwindow : uIcc a (a+t)⊆uIcc (0 : ℝ) (a+t) := by
    rw [uIcc_of_le (le_add_of_nonneg_right ht),uIcc_of_le (add_nonneg ha ht)]
    exact Icc_subset_Icc ha le_rfl
  have hF : IntervalIntegrable (columnForcing G i j) volume a (a+t) :=
    (ProjectedHistory.forcing_integrable G i (columnWeight j) (add_nonneg ha ht)).mono_set
      hwindow
  have hμ : IntervalIntegrable (ProjectedHistory.loss G i) volume a (a+t) :=
    (ProjectedHistory.loss_integrable G i (add_nonneg ha ht)).mono_set hwindow
  have hI := (hF.sub (hμ.mul_const (G.W a i j))).abs
  have hR : IntervalIntegrable (fun s ↦ m*(E+12*M+2)*mindTrace (G.state s) j l)
      volume a (a+t) :=
    (by unfold mindTrace; fun_prop : Continuous
      (fun s ↦ m*(E+12*M+2)*mindTrace (G.state s) j l)).intervalIntegrable _ _
  have hX : IntervalIntegrable (fun s ↦ (m*|G.W a i j|/2)*G.x s i) volume a (a+t) :=
    (by unfold PhysicalGlobalData.x mindActivity; fun_prop : Continuous
      (fun s ↦ (m*|G.W a i j|/2)*G.x s i)).intervalIntegrable _ _
  have hbound :
      (∫ s in a..(a+t),|columnForcing G i j s-ProjectedHistory.loss G i s*G.W a i j|) ≤
        ∫ s in a..(a+t),(m*(E+12*M+2)*mindTrace (G.state s) j l+(m*|G.W a i j|/2)*G.x s i) := by
    apply intervalIntegral.integral_mono_on (le_add_of_nonneg_right ht) hI (hR.add hX)
    intro s hs
    have hf := native_column_forcing_bound G i j l hm hM hβ (hgain s)
      (hpresence s) (hx s hs) (hW s hs) (he s hs)
    have hx0 : 0 ≤ G.x s i := (G.realPath s).property.1 i
    have hl : |ProjectedHistory.loss G i s*G.W a i j| ≤ (m*|G.W a i j|/2)*G.x s i := by
      rw [ProjectedHistory.loss,hgain,hβ,abs_mul,
        abs_of_nonneg (mul_nonneg hm (mul_nonneg (by norm_num) hx0))]
      exact le_of_eq (by ring)
    exact (abs_sub _ _).trans (add_le_add hf hl)
  rw [intervalIntegral.integral_add hR hX,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hbound
  have h := native_column_movement_bill G i j ha ht hm (by rw [hβ]; norm_num) hgain hnoise
  linarith

end
end MindFormal.A695LogicPaper.TC7
