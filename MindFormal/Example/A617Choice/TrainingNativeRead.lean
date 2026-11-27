import MindFormal.Example.A617Choice.TrainingReadEvent
import MindFormal.Example.A617Choice.TrainingDeterministicScore
import MindFormal.Run.A617Choice.NativeHeld

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily
noncomputable section
open Set RetainedClock A617Judgment.Episodes
open scoped NNReal
variable {d : ℕ} {P : Parameters d} {reward : Fin 2 → Fin d → ℝ}
  {Q : Generator (Fin d)} {π : Fin d → ℝ} {T : ℝ}
  {C : TrainingCertificate P reward Q π T}

theorem native_guard (G : PhysicalGlobalData (d + 3) 2 Unit Unit)
    (hr : G.reads = (mind P).reads) (t : ℝ) (i : Fin (d + 3)) :
    G.reads.guards false (G.realPath t) i =
      if i.val < d then mindActivity (G.state t) i + P.γ * mindValue (G.state t) i 0 () -
        P.γ * mindValue (G.state t) i 1 () - P.base.action else - 1 := by
  rw [hr]
  change (if decide (i.val < d) then
    ContractPresentation.read P.γ (physicalReadState i (G.realPath t)) -
      P.base.action else - 1) = _
  simp only [decide_eq_true_eq]
  split_ifs
  · rw [ContractPresentation.read_eq]
    change mindActivity (G.state t) i + P.γ *
      (mindValue (G.state t) i 0 () - mindValue (G.state t) i 1 ()) - P.base.action = _
    ring
  · rfl

theorem ReadData.cleared_antitone {C : TrainingCertificate P reward Q π T}
    (R : ReadData C) (hpool : blankRate P C.K < 1) : Antitone R.cleared := by
  intro a b hab
  dsimp [ReadData.cleared, blankError]
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ C.X_nonneg
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left hab
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.base.activity.ν_pos.le)
      (sub_nonneg.mpr hpool.le))

/-- The complete deterministic finite certificate yields the actual next
native action. The query's release is derived from its final quiet blank
interval, and the first future slot is an original schedule slot. -/
theorem continued_native_inner (S : ReadCertificate C)
    (G : PhysicalGlobalData (d + 3) 2 Unit Unit) (hdata : G.data = driftData P)
    (hreads : G.reads = (mind P).reads) (hpause : G.pause false = 1)
    (hT : 0 ≤ T) (hp : Continued C S.data G)
    (hblank : 1 ≤ (S.data.blank : ℝ))
    (heligible : ∀ i : Fin (d + 3), i.val < d →
      S.data.cleared ((S.data.blank : ℝ) - 1) + 2 * P.γ * S.data.Δv < C.need i)
    (ub : Fin (d + 3) → ℝ) (hub : ∀ i, 0 ≤ ub i ∧ ub i ≤ S.data.Uq)
    (hin : ∀ t ∈ Ioc (T + S.data.blank) (T + S.data.blank + S.data.query), ∀ i,
      0 ≤ G.input t i - ub i ∧ G.input t i - ub i ≤ S.data.extra)
    (hn : ∀ t ∈ Icc (T + S.data.blank) (T + S.data.blank + S.data.query), ∀ i,
      |G.driver t.toNNReal (.inr (.inl i)) -
        G.driver (T + S.data.blank).toNNReal (.inr (.inl i))| ≤ S.data.bxQ)
    (hneed : ∀ i : Fin (d + 3), i.val < d → S.data.deterministicError < C.need i)
    (w : Fin (d + 3)) (hw : w.val < d)
    (hdeadline : C.need w + S.data.deterministicError <
      held P.base.activity.ν (C.target ub w) S.data.query)
    (hpair : ∀ j : Fin (d + 3), j ≠ w → j.val < d → 0 < C.target ub j →
      (C.need w + S.data.deterministicError) * C.target ub j <
        (C.need j - S.data.deterministicError) * C.target ub w) :
    let H := T + S.data.blank + S.data.query
    let a := T + S.data.blank
    let N := G.native H false
    ∃ t ∈ Ioc a H,
      (N.search (nextIndex (nativeActionHistory (N.closedPrefix a
        (le_add_of_nonneg_right S.data.query.coe_nonneg))))).event = some (t, w) := by
  intro H a N
  have ha : 0 ≤ a := add_nonneg hT S.data.blank.coe_nonneg
  have haH : a ≤ H := le_add_of_nonneg_right S.data.query.coe_nonneg
  have hquiet : ∀ t ∈ Icc (a - G.pause false) a, ∀ i,
      G.reads.guards false (G.realPath t) i < 0 := by
    intro t ht i
    rw [native_guard G hreads]
    split_ifs with hi
    · have htt : t - T ∈ Icc (0 : ℝ) S.data.blank := by
        rw [hpause] at ht
        constructor <;> dsimp [a] at * <;> linarith [ht.1, ht.2]
      have hh := continued_blank_score S G hp (t - T) htt i
      rw [add_sub_cancel] at hh
      have hm := S.data.cleared_antitone S.pool
        (show (S.data.blank : ℝ) - 1 ≤ t - T by
          rw [hpause] at ht; dsimp [a] at ht; linarith [ht.1])
      linarith [heligible i hi]
    · norm_num
  have hrel := quiet_cut_release N ha haH hquiet
  let F := (firstFuture N a haH).reindex rfl rfl hrel
  have herr := continued_deterministic_score S G hdata hT hp ub hub hin hn
  have hE : 0 ≤ S.data.deterministicError :=
    (abs_nonneg _).trans (herr 0 ⟨le_rfl, S.data.query.coe_nonneg⟩ w)
  obtain ⟨t, ht, he⟩ := native_held_inner F (fun i : Fin (d + 3) ↦ i.val < d)
    (C.target ub) C.need P.base.activity.ν_pos hE
    (fun _ ↦ le_max_right _ _) hneed
    (by
      intro t ht i hi
      have htt : t ∈ Icc (0 : ℝ) S.data.query := by
        constructor
        · exact ht.1
        · dsimp [H, a] at ht; linarith [ht.2]
      simpa only [native_guard G hreads, ite_eq_left hi] using herr t htt i)
    (by
      intro t ht i hi
      rw [native_guard G hreads, ite_eq_right hi]
      norm_num) w hw
    (by simpa only [H, a, add_sub_cancel_left] using hdeadline)
    hpair
  have htQ : t ≤ S.data.query := by dsimp [H, a] at ht; linarith [ht.2]
  refine ⟨a + t, ⟨by linarith [ht.1], by dsimp [H, a]; linarith⟩, ?_⟩
  apply (firstFuture_event N a haH (a + t) w).mp
  simpa only [F, NativeSearch.reindex_event, add_sub_cancel_left] using he

end
end MindFormal.A617Choice.TrainingFamily
