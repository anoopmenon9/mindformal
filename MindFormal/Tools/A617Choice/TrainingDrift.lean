import MindFormal.Tools.A617Judgment.SupportSlowBounds

set_option linter.style.header false

namespace MindFormal.A617Choice.Training
noncomputable section
open Set A617Judgment.SupportLearning
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem relation_writer_bound {β m X K E : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hm : 0 ≤ m) (hX : 0 ≤ X) (hK : 0 ≤ K)
    (u x r : I → ℝ) (w : I → I → ℝ)
    (hu : ∀ i, |u i| ≤ E) (hx : ∀ i, |x i| ≤ X) (hr : ∀ i, |r i| ≤ X)
    (hw : ∀ i j, |w i j| ≤ K) (i j : I) :
    |relationWriter β m u x r w i j| ≤
      m * (X * ((1 - β) * E + β * X) + ((Fintype.card I) * (1 - β) * X ^ 2 + β * X) * K) := by
  have hβ' : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have hf : |A617Judgment.Episodes.instantForce β u x r i j| ≤ X * ((1 - β) * E + β * X) := by
    unfold A617Judgment.Episodes.instantForce
    rw [abs_mul]
    apply mul_le_mul (hr j) _ (abs_nonneg _) hX
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hβ', abs_of_nonneg hβ]
    exact add_le_add (mul_le_mul_of_nonneg_left (hu i) hβ')
      (mul_le_mul_of_nonneg_left (hx i) hβ)
  have hc := (sum_mul_abs_bound _ _ (hw i)).trans
    (mul_le_mul_of_nonneg_right
      (A617Judgment.Episodes.instantMatrix_row_bound hβ hβ1 hX x r hx hr i j) hK)
  unfold relationWriter
  rw [abs_mul, abs_of_nonneg hm]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hf hc)) hm

/-- The complete II comparison behind RT1.12. Gain is retained on the
actual writer and its entire signed forcing/loss is bounded separately. -/
theorem relation_training_distance {β m X A δ e U ε L K extra εM FW a : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hm : 0 ≤ m) (hX : 0 ≤ X)
    (hδ : 0 ≤ δ) (he : 0 ≤ e) (hU : 0 ≤ U) (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hK : 0 ≤ K) (hextra : 0 ≤ extra) (hεM : 0 ≤ εM)
    (ha : 1 ≤ a ∧ a ≤ 1 + εM)
    (u ub x r xb rb : I → ℝ) (w v : I → I → ℝ)
    (hx : ∀ i, |x i| ≤ X) (hr : ∀ i, |r i| ≤ X)
    (hxb : ∀ i, |xb i| ≤ A)
    (hxd : ∀ i, |x i - xb i| ≤ δ) (hrd : ∀ i, |r i - rb i| ≤ δ)
    (hwd : ∀ i j, |w i j - v i j| ≤ e) (hv : ∀ i j, |v i j| ≤ K)
    (hud : ∀ i, |u i - ub i| ≤ U * e + extra)
    (hub : ∀ i, |ub i| ≤ U * (ε + L))
    (hactual : ∀ i j, |relationWriter β m u x r w i j| ≤ m * FW)
    (i j : I) :
    |a * relationWriter β m u x r w i j - relationWriter β m ub xb rb v i j| ≤
      m * ((Fintype.card I) * (1 - β) * X ^ 2 + β * X + (1 - β) * X * U) * e +
      m * (((1 - β) * U * (ε + L) + β * (X + A) +
        ((Fintype.card I) * (1 - β) * (X + A) + β) * K) * δ +
        (1 - β) * X * extra + εM * FW) := by
  have hb := relationWriter_distance hβ hβ1 hm hX hδ he
    (by positivity : 0 ≤ U * e + extra) (by positivity : 0 ≤ U * (ε + L)) hK
    u ub x r xb rb w v hx hr hxb hxd hrd hwd hv hud hub i j
  have hag : |a - 1| ≤ εM := by rw [abs_of_nonneg (by linarith : 0 ≤ a - 1)]; linarith
  have hg : |(a - 1) * relationWriter β m u x r w i j| ≤ εM * (m * FW) := by
    rw [abs_mul]
    exact mul_le_mul hag (hactual i j) (abs_nonneg _) hεM
  have hid : a * relationWriter β m u x r w i j - relationWriter β m ub xb rb v i j =
      (relationWriter β m u x r w i j - relationWriter β m ub xb rb v i j) +
        (a - 1) * relationWriter β m u x r w i j := by ring
  rw [hid]
  apply ((abs_add_le _ _).trans (add_le_add hb hg)).trans
  ring_nf
  exact le_rfl

omit [DecidableEq I] in
/-- Each III row retains its own positive rate, the full TD matrix,
and the primary delivery error. No equality of kind rates is used. -/
theorem value_training_distance {η rate τ X A δ e V D εκ : ℝ}
    (hη : 0 ≤ η) (hrate : 0 ≤ rate) (hτ : 0 < τ) (hX : 0 ≤ X)
    (hδ : 0 ≤ δ) (he : 0 ≤ e) (hV : 0 ≤ V) (hD : 0 ≤ D)
    (reward base : Fin 2 → ℝ) (hbase : ∀ b, |base b| ≤ D)
    (hrew : ∀ b, |reward b - base b| ≤ εκ)
    (x r xb rb : I → ℝ) (v vb : I → Fin 2 → ℝ)
    (hx : ∀ i, |x i| ≤ X) (hr : ∀ i, |r i| ≤ X)
    (hxb : ∀ i, |xb i| ≤ A) (hrb : ∀ i, |rb i| ≤ A)
    (hxd : ∀ i, |x i - xb i| ≤ δ) (hrd : ∀ i, |r i - rb i| ≤ δ)
    (hvd : ∀ i b, |v i b - vb i b| ≤ e) (hvb : ∀ i b, |vb i b| ≤ V)
    (i : I) (b : Fin 2) :
    |valueWriter η rate τ reward x r v i b - valueWriter η rate τ base xb rb vb i b| ≤
      η * (Fintype.card I) * (2 * rate + 1 / τ) * X ^ 2 * e +
        η * ((D + (Fintype.card I) * (2 * rate + 1 / τ) * (X + A) * V) * δ + X * εκ) := by
  have hb := valueWriter_distance hη hrate hτ hX hδ he hV hD base hbase
    x r xb rb v vb hx hr hxb hrb hxd hrd hvd hvb i b
  have hid : valueWriter η rate τ reward x r v i b -
      valueWriter η rate τ base x r v i b = η * r i * (reward b - base b) := by
    unfold valueWriter
    ring
  have hew : |valueWriter η rate τ reward x r v i b -
      valueWriter η rate τ base x r v i b| ≤ η * X * εκ := by
    rw [hid, abs_mul, abs_mul, abs_of_nonneg hη]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hr i) hη) (hrew b)
      (abs_nonneg _) (mul_nonneg hη hX)
  have ht := (abs_sub_le (valueWriter η rate τ reward x r v i b)
    (valueWriter η rate τ base x r v i b)
    (valueWriter η rate τ base xb rb vb i b)).trans (add_le_add hew hb)
  apply ht.trans
  ring_nf
  exact le_rfl

end
end MindFormal.A617Choice.Training
