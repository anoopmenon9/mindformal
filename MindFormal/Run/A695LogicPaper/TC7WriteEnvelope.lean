import MindFormal.Run.A695LogicPaper.TC7RowEnvelope

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

/-- Every signed prediction coefficient contributes to the physical bill. -/
theorem row_prediction_bound {C : Type*} [Fintype C] (W x : C → ℝ) {M S : ℝ}
    (hM : 0≤M) (hW : ∀ j,|W j|≤M) (hx : ∀ j,0≤x j) (hS : ∑ j,x j≤S) :
    |∑ j,W j*x j|≤M*S := by
  calc
    _ ≤ ∑ j,|W j*x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j,M*x j := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul,abs_of_nonneg (hx j)]
      exact mul_le_mul_of_nonneg_right (hW j) (hx j)
    _ = M*(∑ j,x j) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hS hM

/-- Both halves of II are charged. A small positive gain scales their
magnitude together and deletes neither writer. -/
theorem half_writer_bound {m pr xi error w K M : ℝ}
    (hm : 0≤ m) (hpr : pr∈Icc (0 : ℝ) 2) (hxi : xi∈Icc (0 : ℝ) 2)
    (he : |error|≤K) (hw : |w|≤M) :
    |m*writerFactor (1/2) pr xi error w|≤ m*(K+2+M) := by
  have hK : 0≤K := (abs_nonneg _).trans he
  have hM : 0≤M := (abs_nonneg _).trans hw
  have hp : |(1-(1/2:ℝ))*pr*error|≤K := by
    rw [abs_mul,abs_of_nonneg (by nlinarith [hpr.1] : 0≤(1-(1/2:ℝ))*pr)]
    apply (mul_le_mul_of_nonneg_left he (by nlinarith [hpr.1])).trans
    nlinarith [mul_nonneg hK (sub_nonneg.mpr hpr.2)]
  have hd : |pr-w|≤2+M :=
    (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg hpr.1]; exact hpr.2) hw)
  have hb : |(1/2:ℝ)*xi*(pr-w)|≤2+M := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) hxi.1)]
    apply (mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num) hxi.1)).trans
    nlinarith [mul_nonneg (by positivity : 0≤2+M) (sub_nonneg.mpr hxi.2)]
  rw [abs_mul,abs_of_nonneg hm]
  apply mul_le_mul_of_nonneg_left _ hm
  unfold writerFactor
  exact (abs_add_le _ _).trans (by linarith)

variable {n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The six-content full coefficient estimate is uniform in both relaxation
rates and charges the receiver's own drive and its entire incoming row. -/
theorem native_half_writer_bound (G : PhysicalGlobalData 6 n T Λ)
    (i j : Fin 6) (l : Λ) {t m E : ℝ} (hm : 0≤ m)
    (hβ : G.data.β=(1/2:ℝ)) (hgain : actualGain G t=m)
    (hpresence : actualPresence G j t=mindTrace (G.state t) j l)
    (hx : ∀ k,G.x t k≤2) (hr : mindTrace (G.state t) j l≤2)
    (he : |G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i)|≤E) :
    |assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,j))|≤
      m*(E+2+13*‖relationRow G i t‖) := by
  let D := ‖relationRow G i t‖
  have hD : 0≤D := norm_nonneg _
  have hW (k : Fin 6) : |mindRelation (G.state t) i k|≤D := by
    exact norm_le_pi_norm (relationRow G i t) k
  have hsum : ∑ k,G.x t k≤(12:ℝ) := calc
    _ ≤ ∑ _ : Fin 6,(2:ℝ) := Finset.sum_le_sum fun k _ ↦ hx k
    _ = _ := by norm_num
  have hp := row_prediction_bound (mindRelation (G.state t) i) (G.x t)
    hD hW (G.realPath t).property.1 hsum
  have hd : |G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i)-
      ∑ k,mindRelation (G.state t) i k*G.x t k|≤E+D*12 :=
    (abs_sub _ _).trans (add_le_add he hp)
  rw [actual_writer_drift,hgain,hpresence,hβ]
  apply (half_writer_bound hm ⟨(G.realPath t).property.2 j l,hr⟩
    ⟨(G.realPath t).property.1 i,hx i⟩ hd (hW j)).trans
  dsimp only [D]
  nlinarith

/-- Original-row growth on the finite box. The coefficient 13m remains
small when the positive write gain is chosen small, even for fast I and D4. -/
theorem native_half_row_envelope (G : PhysicalGlobalData 6 n T Λ)
    (i : Fin 6) (l : Λ) {H M m E b : ℝ}
    (hH : 0≤H) (hM : 0≤M) (hm : 0≤ m) (hE : 0≤E) (hb : 0≤b)
    (hstart : ∀ j,|mindRelation (G.state 0) i j|≤M)
    (hnoise : ∀ t∈Icc (0 : ℝ) H,∀ j,|G.driver t.toNNReal (.inl (i,j))|≤b)
    (hβ : G.data.β=(1/2:ℝ)) (hgain : ∀ t,actualGain G t=m)
    (hpresence : ∀ j t,actualPresence G j t=mindTrace (G.state t) j l)
    (hx : ∀ t∈Icc (0 : ℝ) H,∀ k,G.x t k≤2)
    (hr : ∀ t∈Icc (0 : ℝ) H,∀ j,mindTrace (G.state t) j l≤2)
    (he : ∀ t∈Icc (0 : ℝ) H,
      |G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i)|≤E) :
    ∀ t∈Icc (0 : ℝ) H,∀ j,|mindRelation (G.state t) i j|≤
      (M+b+m*(E+2)*H)*Real.exp (13*m*t) := by
  apply native_row_envelope G i hH hM (by positivity : 0≤ m*(E+2))
    (by positivity : 0≤13*m) hb hstart hnoise
  intro t ht j
  apply (native_half_writer_bound G i j l hm hβ (hgain t) (hpresence j t)
    (hx t ht) (hr t ht j) (he t ht)).trans
  nlinarith

end
end MindFormal.A695LogicPaper.TC7
