import MindFormal.Example.A617Choice.FullTrainingContinuation
import MindFormal.Tools.A617Judgment.SupportDriveDistance
import MindFormal.Equations.TargetLipschitz

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.FullTraining.Parameters
noncomputable section
open TrainingFamily
open Set MeasureTheory A617Judgment.SupportLearning
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} (P : Parameters d)

/-- The exact RT1.15 decomposition uses the reference input in the
value error. Positive primary deliveries, returns and focus pay the
separate extra-drive bill. -/
theorem query_drive_error {u ub Uq extra vref Δ q : ℝ}
    (hub : 0 ≤ ub) (hUq : ub ≤ Uq)
    (hinc : 0 ≤ u - ub ∧ u - ub ≤ extra)
    (href : 0 ≤ vref ∧ vref ≤ P.L)
    (v : TrainingFamily.Values) (hv : |v 0 () - vref| ≤ Δ) (hq : q ∈ ({0, 1} : Set ℝ)) :
    |drive P.ε₀ P.L P.εF u q v - ub * (P.ε₀ + vref)| ≤
      Uq * Δ + extra * (P.ε₀ + P.L) + P.εF := by
  have he := P.ε₀_pos.le
  have hL := P.L_pos.le
  have hF := P.εF_pos.le
  have hc : |min |v 0 ()| P.L - vref| ≤ Δ :=
    (clip_distance_to_affine href.1 href.2).trans hv
  have hclip : 0 ≤ min |v 0 ()| P.L := le_min (abs_nonneg _) hL
  have hq' : |q| ≤ 1 := by rcases hq with rfl|h <;> simp_all
  have hid : drive P.ε₀ P.L P.εF u q v - ub * (P.ε₀ + vref) =
      ub * (min |v 0 ()| P.L - vref) + (u - ub) * (P.ε₀ + min |v 0 ()| P.L) + P.εF * q := by
    unfold TrainingFamily.drive
    ring
  rw [hid]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  simp only [abs_mul, abs_of_nonneg hub, abs_of_nonneg hinc.1,
    abs_of_nonneg (add_nonneg he hclip), abs_of_nonneg hF]
  exact add_le_add
    (add_le_add (mul_le_mul hUq hc (abs_nonneg _) (hub.trans hUq))
      (mul_le_mul hinc.2 (add_le_add le_rfl (min_le_right _ _)) (by positivity)
        ((by linarith [hinc.2] : 0 ≤ extra))))
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hq' hF)

def blankRate (K : ℝ) : ℝ := (d + 3 : ℝ) * K / P.base.activity.σ
def blankError (X K E b t : ℝ) : ℝ :=
  X * Real.exp (-P.base.activity.ν * (1 - blankRate P K) * t) +
    (E / P.base.activity.σ + 4 * b) / (1 - blankRate P K)

theorem blank_target (z : State d) {K E : ℝ} (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hW : ∀ i j, |mindRelation z i j| ≤ K) (u q : Fin (d + 3) → ℝ)
    (he : ∀ i, |drive P.ε₀ P.L P.εF (u i) (q i) (mindValue z i)| ≤ E)
    (i : Fin (d + 3)) :
    normalizedTarget P.base.activity.σ P.base.activity.g
      (assembledInputs P.data u q z) i ≤
        E / P.base.activity.σ + blankRate P K * ‖mindActivity z‖ := by
  have hσ := P.base.activity.σ_pos
  let J := assembledInputs P.data u q z
  have hJ (j) : 0 ≤ J j := le_max_right _ _
  have hn (j : Fin (d + 3)) : J j ≤ E + (d + 3 : ℝ) * K * ‖mindActivity z‖ := by
    have hp := prediction_bound z (fun k ↦ by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (mindActivity z) k) hW j
    change max (drive P.ε₀ P.L P.εF (u j) (q j) (mindValue z j) + 0 +
      ∑ k, mindRelation z j k * mindActivity z k) 0 ≤ _
    apply max_le _ (by positivity)
    linarith [le_abs_self (∑ k, mindRelation z j k * mindActivity z k),
      le_abs_self (drive P.ε₀ P.L P.εF (u j) (q j) (mindValue z j)), he j]
  have hp : P.base.activity.σ ≤ pool P.base.activity.σ J :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hJ j)
  have hd := div_le_div₀ (by positivity : 0 ≤ E + (d + 3 : ℝ) * K * ‖mindActivity z‖)
    (hn i) P.base.activity.σ_pos hp
  have ht : normalizedTarget P.base.activity.σ P.base.activity.g J i ≤
      (E + (d + 3 : ℝ) * K * ‖mindActivity z‖) / P.base.activity.σ :=
    max_le (by
      change J i / pool P.base.activity.σ J - P.base.activity.g ≤ _
      linarith [P.base.activity.g_pos])
      (by positivity)
  exact ht.trans_eq (by unfold blankRate; ring)

theorem phase_activity_cap (G : PhysicalGlobalData (d + 3) 2 Unit Unit)
    (hdata : G.data = P.data) {a h C b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hstart : ∀ i, mindActivity (G.state a) i ≤ C)
    (hn : ∀ s ∈ Icc a (a + h), ∀ i,
      |G.driver s.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ t ∈ Icc 0 h, ∀ i,
      mindActivity (G.state (a + t)) i ≤ max C (1 - P.base.activity.g) + 2 * b := by
  have hA : 0 ≤ 1 - G.data.activity.g := by
    rw [hdata]
    exact sub_nonneg.mpr P.base.activity.g_lt_one.le
  intro t ht i
  have he := (G.activity_from_bounds i ha (le_add_of_nonneg_right ht.1)
    (le_rfl : (0 : ℝ) ≤ 0) hA hA hb
    (fun s _ ↦ ⟨(G.target_bounds i s).1, (G.target_bounds i s).2.le⟩)
    (fun s hs ↦ hn s ⟨hs.1, hs.2.trans (by linarith [ht.2])⟩ i)).2
  rw [hdata] at he
  change mindActivity (G.state (a + t)) i ≤ referenceActivity P.base.activity.ν
    (1 - P.base.activity.g) (mindActivity (G.state a) i) (a + t - a) + 2 * b at he
  have he0 := (Real.exp_pos (-P.base.activity.ν * (a + t - a))).le
  have he1 : Real.exp (-P.base.activity.ν * (a + t - a)) ≤ 1 := Real.exp_le_one_iff.mpr
    (by have hv := P.base.activity.ν_pos; nlinarith [ht.1])
  have h1 := le_max_left C (1 - P.base.activity.g)
  have h2 := le_max_right C (1 - P.base.activity.g)
  have hs := mul_le_mul_of_nonneg_right ((hstart i).trans h1) he0
  have hc := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr he1)
  unfold referenceActivity at he
  nlinarith

theorem blank_enclosure (G : PhysicalGlobalData (d + 3) 2 Unit Unit)
    (hdata : G.data = P.data) {a h X K E b : ℝ}
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hX : 0 ≤ X) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hb : 0 ≤ b) (hL : blankRate P K < 1)
    (hstart : ∀ i, mindActivity (G.state a) i ≤ X)
    (hW : ∀ t ∈ Ioc a (a + h), ∀ i j, |mindRelation (G.state t) i j| ≤ K)
    (he : ∀ t ∈ Ioc a (a + h), ∀ i,
      |drive P.ε₀ P.L P.εF (G.input t i) (G.pulse t i) (mindValue (G.state t) i)| ≤ E)
    (hnoise : ∀ t ∈ Icc a (a + h), ∀ i,
      |G.driver t.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ t ∈ Icc 0 h, ∀ i, mindActivity (G.state (a + t)) i ≤ blankError P X K E b t := by
  have hσ := P.base.activity.σ_pos
  have hL0 : 0 ≤ blankRate P K := by unfold blankRate; positivity
  have hEn : 0 ≤ E / P.base.activity.σ := by positivity
  have ht := PageReductions.Query.query_enclosure G ha hh hEn hL0 hL hb hX 0
    (by
      intro i
      have hphys : PhysicalMindState (G.state a) := (G.realPath a).property
      rw [Pi.zero_apply, sub_zero, abs_of_nonneg (hphys.1 i)]
      exact hstart i) hnoise (by
        intro s hs i
        simp only [Pi.zero_apply, sub_zero,
          abs_of_nonneg (G.target_bounds i s).1]
        change normalizedTarget G.data.activity.σ G.data.activity.g
          (assembledInputs G.data (G.input s) (G.pulse s) (G.state s)) i ≤ _
        rw [hdata]
        exact blank_target P (G.state s) hK hE (hW s hs) (G.input s) (G.pulse s) (he s hs) i)
  intro t ht' i
  have he' := ht t ht' i
  rw [hdata] at he'
  simp only [Pi.zero_apply, sub_zero] at he'
  change |mindActivity (G.state (a + t)) i| ≤ blankError P X K E b t at he'
  exact (le_abs_self _).trans he'

end
end MindFormal.A617Choice.FullTraining.Parameters
