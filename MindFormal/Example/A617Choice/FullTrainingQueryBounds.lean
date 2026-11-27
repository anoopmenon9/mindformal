import MindFormal.Example.A617Choice.FullTrainingReadBounds

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.FullTraining.Parameters
noncomputable section
open TrainingFamily
open Set MeasureTheory A617Judgment.SupportLearning
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} (P : Parameters d)

/-- Full-pool RT1.15 target error, including the two primary ports and
background. The reference input coefficient multiplies the bank error;
actual extra input and focus are paid separately. -/
theorem query_target_error (z : State d) (hz : PhysicalMindState z)
    (u ub q vref : Fin (d + 3) → ℝ) {Uq extra Δ K X : ℝ}
    (hK : 0 ≤ K) (hX : 0 ≤ X) (hΔ : 0 ≤ Δ) (hextra : 0 ≤ extra)
    (hub : ∀ i, 0 ≤ ub i ∧ ub i ≤ Uq)
    (hinc : ∀ i, 0 ≤ u i - ub i ∧ u i - ub i ≤ extra)
    (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ))
    (href : ∀ i, 0 ≤ vref i ∧ vref i ≤ P.L)
    (hv : ∀ i, |mindValue z i 0 () - vref i| ≤ Δ)
    (hx : ∀ i, mindActivity z i ≤ X)
    (hW : ∀ i j, |mindRelation z i j| ≤ K) (i : Fin (d + 3)) :
    |normalizedTarget P.base.activity.σ P.base.activity.g
      (assembledInputs P.data u q z) i -
      normalizedTarget P.base.activity.σ P.base.activity.g
        (fun j ↦ ub j * (P.ε₀ + vref j)) i| ≤
      (d + 3 + 1 : ℝ) / P.base.activity.σ *
        (Uq * Δ + extra * (P.ε₀ + P.L) + P.εF + (d + 3 : ℝ) * K * X) := by
  let J := assembledInputs P.data u q z
  let Jb := fun j ↦ ub j * (P.ε₀ + vref j)
  let err := Uq * Δ + extra * (P.ε₀ + P.L) + P.εF + (d + 3 : ℝ) * K * X
  have hUq : 0 ≤ Uq := (hub 0).1.trans (hub 0).2
  have herr : 0 ≤ err := by
    dsimp [err]
    have he := P.ε₀_pos
    have hl := P.L_pos
    have hf := P.εF_pos
    positivity
  have hJb (j) : 0 ≤ Jb j := mul_nonneg (hub j).1 (by have he := P.ε₀_pos; linarith [(href j).1])
  have hraw (j : Fin (d + 3)) : |J j - Jb j| ≤ err := by
    have hd := query_drive_error P (hub j).1 (hub j).2 (hinc j) (href j)
      (mindValue z j) (hv j) (hq j)
    have hp := prediction_bound z (fun k ↦ by rw [abs_of_nonneg (hz.1 k)]; exact hx k) hW j
    have he := abs_max_sub_max_le_abs
      (drive P.ε₀ P.L P.εF (u j) (q j) (mindValue z j) + ∑ k, mindRelation z j k * mindActivity z k)
      (Jb j) 0
    rw [max_eq_left (hJb j)] at he
    change |max (_ + 0 + _) 0 - Jb j| ≤ _
    rw [add_zero]
    apply he.trans
    have hid : drive P.ε₀ P.L P.εF (u j) (q j) (mindValue z j) +
        (∑ k, mindRelation z j k * mindActivity z k) - Jb j =
        (drive P.ε₀ P.L P.εF (u j) (q j) (mindValue z j) - Jb j) +
          ∑ k, mindRelation z j k * mindActivity z k := by ring
    rw [hid]
    exact (abs_add_le _ _).trans (add_le_add hd hp)
  have hn := normalizedTarget_lipschitz (g := P.base.activity.g) P.base.activity.σ_pos J Jb
    (fun _ ↦ le_max_right _ _) hJb i
  have hs : (∑ j, |J j - Jb j|) ≤ (d + 3 : ℝ) * err := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_ofNat] using Finset.sum_le_sum
        (fun j (_ : j ∈ Finset.univ) ↦ hraw j)
  apply hn.trans ((mul_le_mul_of_nonneg_left hs
    (by have hh := P.base.activity.σ_pos; positivity)).trans ?_)
  have he := mul_le_mul_of_nonneg_right (by linarith : (d + 3 : ℝ) ≤ d + 3 + 1) herr
  calc
    _ ≤ (1 / P.base.activity.σ) * ((d + 3 + 1 : ℝ) * err) :=
      mul_le_mul_of_nonneg_left he (by have hh := P.base.activity.σ_pos; positivity)
    _ = _ := by dsimp [err]; ring

/-- Deterministic held-query comparison on the carried physical path.
The 2b activity excursion is explicit. No activity reset occurs at a. -/
theorem deterministic_query_enclosure (G : PhysicalGlobalData (d + 3) 2 Unit Unit)
    {a h d0 e b : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d0) (he : 0 ≤ e) (hb : 0 ≤ b)
    (target : Fin (d + 3) → ℝ) (hT : ∀ i, 0 ≤ target i)
    (hstart : ∀ i, mindActivity (G.state a) i ≤ d0)
    (htarget : ∀ s ∈ Ioc a (a + h), ∀ i, |G.target i s - target i| ≤ e)
    (hnoise : ∀ s ∈ Icc a (a + h), ∀ i,
      |G.driver s.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ t ∈ Icc 0 h, ∀ i,
      |mindActivity (G.state (a + t)) i -
        (1 - Real.exp (-G.data.activity.ν * t)) * target i| ≤ d0 + e + 2 * b := by
  intro t ht i
  let lo := max 0 (target i - e)
  have hlo : 0 ≤ lo := le_max_left _ _
  have hlot : lo ≤ target i := max_le (hT i) (by linarith)
  have hlod : target i - lo ≤ e := by
    have hh := le_max_right (0 : ℝ) (target i - e)
    dsimp [lo]
    linarith
  have hc := G.activity_from_bounds i (t := a + t) (lo := lo) (hi := target i + e)
    ha (by linarith [ht.1]) hlo
    (add_nonneg (hT i) he) (by linarith) hb
    (by
      intro s hs
      have hh := abs_le.mp (htarget s ⟨hs.1, hs.2.trans (by linarith [ht.2])⟩ i)
      exact ⟨max_le (G.target_bounds i s).1 (by linarith), by linarith⟩)
    (fun s hs ↦ hnoise s ⟨hs.1, hs.2.trans (by linarith [ht.2])⟩ i)
  simp only [add_sub_cancel_left] at hc
  unfold referenceActivity at hc
  have hex0 := (Real.exp_pos (-G.data.activity.ν * t)).le
  have hex1 : Real.exp (-G.data.activity.ν * t) ≤ 1 := Real.exp_le_one_iff.mpr
    (by nlinarith [G.data.activity.ν_pos, ht.1])
  have hx0 : 0 ≤ mindActivity (G.state a) i := (G.realPath a).property.1 i
  have hxup := mul_le_mul_of_nonneg_right (hstart i) hex0
  have hxlo := mul_nonneg hx0 hex0
  have hdup := mul_le_mul_of_nonneg_left hex1 hd
  have helow := mul_le_mul_of_nonneg_right hlod (sub_nonneg.mpr hex1)
  have heup := mul_le_mul_of_nonneg_left (show 1 - Real.exp (-G.data.activity.ν * t) ≤ 1 by
    linarith) he
  apply abs_le.mpr
  constructor <;> nlinarith

end
end MindFormal.A617Choice.FullTraining.Parameters
