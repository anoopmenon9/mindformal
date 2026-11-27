import MindFormal.Example.A617Choice.FullTrainingReadEvent
import MindFormal.Run.A617Choice.NativeHeld

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.FullTraining.Parameters
noncomputable section
open RetainedClock
open Set TrainingFamily A617Judgment.Episodes A617Judgment.SupportLearning
open scoped NNReal
variable {d k : ℕ} {P : Parameters d} {cue : Fin k → Fin d}
  {reward : Fin 2 → Fin k → ℝ} {Q : Generator (Fin k)} {π : Fin k → ℝ} {T : ℝ}
  {C : TrainingCertificate P cue reward Q π T}

def score (G : PhysicalGlobalData (d + 3) 2 Unit Unit) (t : ℝ) (i : Fin (d + 3)) : ℝ :=
  mindActivity (G.state t) i + P.γ * mindValue (G.state t) i 0 () -
    P.γminus * mindValue (G.state t) i 1 () - P.base.action

theorem ReadData.cleared_antitone (R : ReadData C) (hpool : blankRate P C.K < 1) :
    Antitone R.cleared := by
  intro a b hab
  dsimp [ReadData.cleared, blankError]
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ C.X_nonneg
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left hab
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.base.activity.ν_pos.le)
      (sub_nonneg.mpr hpool.le))

/-- Off-menu alternatives pay their own raw innovation excursion. The
possibly non-small offered innovation does not enter this bound. -/
theorem offmenu_score (S : ReadCertificate C)
    (G : PhysicalGlobalData (d + 3) 2 Unit Unit) (hdata : G.data = P.data)
    (hT : 0 ≤ T) (hp : Continued C S.data G)
    (ub : Fin (d + 3) → ℝ) (hub : ∀ i, 0 ≤ ub i ∧ ub i ≤ S.data.Uq)
    (hin : ∀ t ∈ Ioc (T + S.data.blank) (T + S.data.blank + S.data.query), ∀ i,
      0 ≤ G.input t i - ub i ∧ G.input t i - ub i ≤ S.data.extra)
    {boff : ℝ} (hb : 0 ≤ boff) (i : Fin (d + 3)) (hui : ub i = 0)
    (hn : ∀ t ∈ Icc (T + S.data.blank) (T + S.data.blank + S.data.query),
      |G.driver t.toNNReal (.inr (.inl i)) -
        G.driver (T + S.data.blank).toNNReal (.inr (.inl i))| ≤ boff) :
    ∀ t ∈ Icc (0 : ℝ) S.data.query,
      score (P := P) G (T + S.data.blank + t) i ≤ S.data.scoreError + 2 * boff - C.need i := by
  intro t ht
  let R := S.data
  let a := T + R.blank
  have ha : 0 ≤ a := add_nonneg hT R.blank.coe_nonneg
  have htarget := continued_target S G hdata hT hp ub hub hin
  have hzero : C.target ub i = 0 := by
    simp only [TrainingCertificate.target, normalizedTarget, hui, zero_mul, zero_div, zero_sub]
    exact max_eq_right (neg_nonpos.mpr P.base.activity.g_pos.le)
  have he : 0 ≤ R.targetError := (abs_nonneg _).trans
    (htarget (a + R.query) ⟨lt_add_of_pos_right a R.query_pos, le_rfl⟩ i)
  have hd : 0 ≤ R.cleared R.blank :=
    ((G.realPath a).property.1 i).trans (hp.cleared R.blank ⟨R.blank.coe_nonneg, le_rfl⟩ i)
  have hx := (G.activity_from_bounds i ha (le_add_of_nonneg_right ht.1)
    (le_rfl : (0 : ℝ) ≤ 0) he he hb
    (by
      intro s hs
      have hh := htarget s ⟨hs.1, hs.2.trans (by dsimp [a]; linarith [ht.2])⟩ i
      rw [hzero, sub_zero] at hh
      exact ⟨(G.target_bounds i s).1, (le_abs_self _).trans hh⟩)
    (fun s hs ↦ hn s ⟨hs.1, hs.2.trans (by dsimp [a]; linarith [ht.2])⟩)).2
  have hex0 : 0 ≤ Real.exp (-G.data.activity.ν * (a + t - a)) := (Real.exp_pos _).le
  have hex1 : Real.exp (-G.data.activity.ν * (a + t - a)) ≤ 1 := Real.exp_le_one_iff.mpr
    (by nlinarith [G.data.activity.ν_pos, ht.1])
  have hxe := mul_le_mul_of_nonneg_right
    (hp.cleared R.blank ⟨R.blank.coe_nonneg, le_rfl⟩ i) hex0
  have hd0 := mul_le_mul_of_nonneg_left hex1 hd
  have he0 := mul_nonneg he hex0
  have hact : mindActivity (G.state (a + t)) i ≤ R.cleared R.blank + R.targetError + 2 * boff := by
    unfold referenceActivity at hx
    linarith
  have hv0 := (abs_le.mp (hp.query_banks t ht (.inr (i, 0)))).2
  have hv1 := (abs_le.mp (hp.query_banks t ht (.inr (i, 1)))).1
  change mindValue (G.state (a + t)) i 0 () - C.terminal (.inr (i, 0)) ≤ R.Δv at hv0
  change - R.Δv ≤ mindValue (G.state (a + t)) i 1 () - C.terminal (.inr (i, 1)) at hv1
  have h0 := mul_le_mul_of_nonneg_left hv0 P.γ_pos.le
  have h1 := mul_le_mul_of_nonneg_left hv1 P.γminus_pos.le
  dsimp [score, TrainingCertificate.need, ReadData.scoreError]
  linarith

/-- The final quiet blank interval gives the original IV release. This
uses both carried value banks, the native pause and every output guard. -/
theorem eligible (S : ReadCertificate C)
    (G : PhysicalGlobalData (d + 3) 2 Unit Unit) (hT : 0 ≤ T)
    (hp : Continued C S.data G) (θ : ℝ) (hθ : G.pause false = θ)
    (hblank : θ ≤ (S.data.blank : ℝ))
    (hguard : ∀ t i, G.reads.guards false (G.realPath t) i =
      if i.val < d then score (P := P) G t i else -1)
    (hmargin : ∀ i : Fin (d + 3), i.val < d →
      S.data.cleared ((S.data.blank : ℝ) - θ) + (P.γ + P.γminus) * S.data.Δv < C.need i) :
    let a := T + S.data.blank
    let H := a + S.data.query
    let N := G.native H false
    max (N.release (nextIndex (nativeActionHistory (N.closedPrefix a
      (le_add_of_nonneg_right S.data.query.coe_nonneg))))) a - a = 0 := by
  intro a H N
  apply quiet_cut_release N (add_nonneg hT S.data.blank.coe_nonneg)
    (le_add_of_nonneg_right S.data.query.coe_nonneg)
  intro t ht i
  rw [hguard]
  split_ifs with hi
  · have htt : t - T ∈ Icc (0 : ℝ) S.data.blank := by
      rw [hθ] at ht
      constructor <;> linarith [ht.1, ht.2]
    have hb := continued_blank_score S G hp (t - T) htt i
    simp only [add_sub_cancel] at hb
    have hm := S.data.cleared_antitone S.pool
      (show (S.data.blank : ℝ) - θ ≤ t - T by
        rw [hθ] at ht; linarith [ht.1])
    change score (P := P) G t i < 0
    dsimp [score]
    linarith [hmargin i hi]
  · norm_num

end
end MindFormal.A617Choice.FullTraining.Parameters
