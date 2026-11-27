import MindFormal.Example.A617Choice.FullTrainingReadBudget

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.FullTraining.Parameters
noncomputable section
open TrainingFamily
open Set A617Judgment A617Judgment.Episodes A617Judgment.SupportLearning
open scoped NNReal
variable {d k : ℕ} {P : Parameters d} {cue : Fin k → Fin d} {reward : Fin 2 → Fin k → ℝ}
  {Q : Generator (Fin k)} {π : Fin k → ℝ} {T : ℝ}

def TrainingCertificate.terminal (C : TrainingCertificate P cue reward Q π T) : Slow d → ℝ :=
  (P.model C.U cue reward).reference Q π P.base.activity.ν (1 - P.base.activity.g) T

/-- The native continuation properties derived from the numerical bill. -/
structure Continued (C : TrainingCertificate P cue reward Q π T) (R : ReadData C)
    (G : PhysicalGlobalData (d + 3) 2 Unit Unit) : Prop where
  blank_activity : ∀ t ∈ Icc (0 : ℝ) R.blank, ∀ i,
    |mindActivity (G.state (T + t)) i| ≤ C.X
  blank_trace : ∀ t ∈ Icc (0 : ℝ) R.blank, ∀ i,
    |mindTrace (G.state (T + t)) i ()| ≤ C.X
  blank_caps : ∀ t ∈ Icc (0 : ℝ) R.blank, ∀ c,
    |slowState (G.state (T + t)) c| < slowCeiling C.K C.V c
  blank_banks : ∀ t ∈ Icc (0 : ℝ) R.blank, ∀ c,
    |slowState (G.state (T + t)) c - C.terminal c| ≤ slowCeiling R.ΔWB R.ΔvB c
  cleared : ∀ t ∈ Icc (0 : ℝ) R.blank, ∀ i,
    mindActivity (G.state (T + t)) i ≤ R.cleared t
  query_activity : ∀ t ∈ Icc (0 : ℝ) R.query, ∀ i,
    |mindActivity (G.state (T + R.blank + t)) i| ≤ C.X
  query_trace : ∀ t ∈ Icc (0 : ℝ) R.query, ∀ i,
    |mindTrace (G.state (T + R.blank + t)) i ()| ≤ C.X
  query_caps : ∀ t ∈ Icc (0 : ℝ) R.query, ∀ c,
    |slowState (G.state (T + R.blank + t)) c| < slowCeiling C.K C.V c
  query_banks : ∀ t ∈ Icc (0 : ℝ) R.query, ∀ c,
    |slowState (G.state (T + R.blank + t)) c - C.terminal c| ≤ slowCeiling R.ΔW R.Δv c

set_option maxHeartbeats 800000 in
-- Elaborating the full finite native records requires this budget.
/-- RT1.14 and the blank part of RT1.15 on one carried physical run.
The training estimates are intermediate inputs to this pathwise lemma;
the public event theorem derives them from the primitive stream and noise.
Both phases keep deliveries, focus and all signed slow coordinates. -/
theorem continued_path (C : TrainingCertificate P cue reward Q π T)
    (S : ReadCertificate C) (G : PhysicalGlobalData (d + 3) 2 Unit Unit)
    (hdata : G.data = P.data) (hT : 0 ≤ T) (hzero : G.state 0 = 0)
    (htrainN : ∀ t ∈ Icc 0 T, ∀ i, |G.driver t.toNNReal (.inr (.inl i))| ≤ C.bx)
    (htrainW : ∀ i j, |mindRelation (G.state T) i j| < C.K)
    (htrainV : ∀ i b, |mindValue (G.state T) i b ()| < C.V)
    (htrain : ∀ c, |slowState (G.state T) c - C.terminal c| ≤ C.error)
    (heB : ∀ t ∈ Ioc T (T + S.data.blank), ∀ i,
      |drive P.ε₀ P.L P.εF (G.input t i) (G.pulse t i) (mindValue (G.state t) i)| ≤
        S.data.blankDrive)
    (heQ : ∀ t ∈ Ioc (T + S.data.blank) (T + S.data.blank + S.data.query), ∀ i,
      |drive P.ε₀ P.L P.εF (G.input t i) (G.pulse t i) (mindValue (G.state t) i)| ≤
        S.data.queryDrive)
    (hdB : ∀ t ∈ Ioc T (T + S.data.blank), ∀ b,
      |G.input t (primaryPort d b) / P.dp| ≤ S.data.delivered)
    (hdQ : ∀ t ∈ Ioc (T + S.data.blank) (T + S.data.blank + S.data.query), ∀ b,
      |G.input t (primaryPort d b) / P.dp| ≤ S.data.delivered)
    (hnB : ∀ t ∈ Icc T (T + S.data.blank), ∀ c,
      |G.driver t.toNNReal c - G.driver T.toNNReal c| ≤
        trainingAllowance S.data.bxB S.data.bwB S.data.bvB c)
    (hnQ : ∀ t ∈ Icc (T + S.data.blank) (T + S.data.blank + S.data.query), ∀ c,
      |G.driver t.toNNReal c - G.driver (T + S.data.blank).toNNReal c| ≤
        trainingAllowance S.data.bxQ S.data.bwQ S.data.bvQ c) :
    Continued C S.data G := by
  let R := S.data
  have hprim := R.primitive_nonnegative
  have hrateB := phase_rates_nonneg P C.X_nonneg C.K_pos.le C.V_pos.le
    hprim.2.1 hprim.2.2.2
  have hrateQ := phase_rates_nonneg P C.X_nonneg C.K_pos.le C.V_pos.le
    hprim.2.2.1 hprim.2.2.2
  have herr : 0 ≤ C.error := (abs_nonneg _).trans (htrain (.inl (0, 0)))
  have hΔWB : 0 ≤ R.ΔWB := by
    dsimp [ReadData.ΔWB]
    exact add_nonneg (add_nonneg herr (mul_nonneg R.blank.coe_nonneg hrateB.1)) R.bwB_pos.le
  have hΔvB : 0 ≤ R.ΔvB := by
    dsimp [ReadData.ΔvB]
    exact add_nonneg (add_nonneg herr (mul_nonneg R.blank.coe_nonneg hrateB.2)) R.bvB_pos.le
  have hΔWBW : R.ΔWB ≤ R.ΔW := by
    dsimp [ReadData.ΔW]
    linarith [mul_nonneg R.query.coe_nonneg hrateQ.1, R.bwQ_pos]
  have hΔvBv : R.ΔvB ≤ R.Δv := by
    dsimp [ReadData.Δv]
    linarith [mul_nonneg R.query.coe_nonneg hrateQ.2, R.bvQ_pos]
  have hbase := native_zero_activity_caps G hzero C.bx_pos.le
    (show 1 - G.data.activity.g + 2 * C.bx ≤ C.X by rw [hdata]; exact C.activity_cap) htrainN
  have hsharp := native_zero_activity_caps G hzero C.bx_pos.le le_rfl htrainN
  have hxB (t : ℝ) (ht : t ∈ Icc T (T + R.blank)) (i) :
      |mindActivity (G.state t) i| ≤ C.X := by
    have hh := phase_activity_cap P G hdata hT R.bxB_pos.le
      (fun j ↦ (hsharp T ⟨hT, le_rfl⟩ j).1.2)
      (fun s hs j ↦ hnB s hs (.inr (.inl j))) (t - T)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ i
    rw [hdata] at hh
    simp only [add_sub_cancel] at hh
    change mindActivity (G.state t) i ≤
      max (1 - P.base.activity.g + 2 * C.bx) (1 - P.base.activity.g) + 2 * R.bxB at hh
    rw [max_eq_left (by linarith [C.bx_pos] :
      1 - P.base.activity.g ≤ 1 - P.base.activity.g + 2 * C.bx)] at hh
    have hphys : PhysicalMindState (G.state t) := (G.realPath t).property
    rw [abs_of_nonneg (hphys.1 i)]
    exact hh.trans S.blank_activity
  have hrB (t : ℝ) (ht : t ∈ Icc T (T + R.blank)) (i) :
      |mindTrace (G.state t) i ()| ≤ C.X := by
    have hphys : PhysicalMindState (G.state t) := (G.realPath t).property
    rw [abs_of_nonneg (hphys.2 i ())]
    apply G.trace_le_from hT ht.1 le_rfl
      (fun j _ ↦ (hbase T ⟨hT, le_rfl⟩ j).2.2) ?_ i ()
    intro s hs j
    exact (le_abs_self _).trans (hxB s ⟨hs.1, hs.2.trans ht.2⟩ j)
  have href (c : Slow d) : |C.terminal c| ≤ slowCeiling C.Kbar C.Vbar c := by
    rcases c with ⟨i, j⟩|⟨i, b⟩
    · exact C.relation_reference T ⟨hT, le_rfl⟩ i j
    · exact C.value_reference T ⟨hT, le_rfl⟩ i b
  have hb := phase_path P G hdata hT R.blank.coe_nonneg C.X_nonneg C.K_pos C.V_pos
    hprim.2.1 hprim.2.2.2 C.terminal href
    (by
      intro c
      rcases c with ⟨i, j⟩|⟨i, b⟩
      · exact htrainW i j
      · exact htrainV i b)
    (by intro c; cases c <;> exact htrain _)
    hxB hrB heB hdB
    (fun t ht i j ↦ hnB t ht (.inl (i, j)))
    (fun t ht i b ↦ hnB t ht (.inr (.inr (.inl (i, b, ())))))
    (lt_of_le_of_lt (add_le_add le_rfl hΔWBW) S.relation_close)
    (lt_of_le_of_lt (add_le_add le_rfl hΔvBv) S.value_close)
  have hblank := blank_enclosure P G hdata hT R.blank.coe_nonneg C.X_nonneg C.K_pos.le
    hprim.2.1 R.bxB_pos.le S.pool (fun i ↦ (hbase T ⟨hT, le_rfl⟩ i).1.2)
    (by
      intro t ht i j
      have hh := hb.1 (t - T) ⟨by linarith [ht.1], by linarith [ht.2]⟩ (.inl (i, j))
      simpa only [add_sub_cancel, slowState, slowCeiling] using hh.le)
    heB (fun t ht i ↦ hnB t ht (.inr (.inl i)))
  have haQ : 0 ≤ T + R.blank := add_nonneg hT R.blank.coe_nonneg
  have hxQ (t : ℝ) (ht : t ∈ Icc (T + R.blank) (T + R.blank + R.query)) (i) :
      |mindActivity (G.state t) i| ≤ C.X := by
    have hh := phase_activity_cap P G hdata haQ R.bxQ_pos.le
      (fun j ↦ hblank R.blank ⟨R.blank.coe_nonneg, le_rfl⟩ j)
      (fun s hs j ↦ hnQ s hs (.inr (.inl j))) (t - (T + R.blank))
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ i
    simp only [add_sub_cancel] at hh
    have hphys : PhysicalMindState (G.state t) := (G.realPath t).property
    rw [abs_of_nonneg (hphys.1 i)]
    exact hh.trans S.query_activity
  have hrQ (t : ℝ) (ht : t ∈ Icc (T + R.blank) (T + R.blank + R.query)) (i) :
      |mindTrace (G.state t) i ()| ≤ C.X := by
    have hphys : PhysicalMindState (G.state t) := (G.realPath t).property
    rw [abs_of_nonneg (hphys.2 i ())]
    apply G.trace_le_from haQ ht.1 le_rfl
      (fun j _ ↦ (le_abs_self _).trans (hrB (T + R.blank)
        ⟨le_add_of_nonneg_right R.blank.coe_nonneg, le_rfl⟩ j)) ?_ i ()
    intro s hs j
    exact (le_abs_self _).trans (hxQ s ⟨hs.1, hs.2.trans ht.2⟩ j)
  have hq := phase_path P G hdata haQ R.query.coe_nonneg C.X_nonneg C.K_pos C.V_pos
    hprim.2.2.1 hprim.2.2.2 C.terminal href
    (hb.1 R.blank ⟨R.blank.coe_nonneg, le_rfl⟩)
    (hb.2 R.blank ⟨R.blank.coe_nonneg, le_rfl⟩)
    hxQ hrQ heQ hdQ
    (fun t ht i j ↦ hnQ t ht (.inl (i, j)))
    (fun t ht i b ↦ hnQ t ht (.inr (.inr (.inl (i, b, ())))))
    S.relation_close S.value_close
  refine ⟨?_, ?_, hb.1, hb.2, hblank, ?_, ?_, hq.1, hq.2⟩
  · intro t ht i
    exact hxB (T + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ i
  · intro t ht i
    exact hrB (T + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ i
  · intro t ht i
    exact hxQ (T + R.blank + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ i
  · intro t ht i
    exact hrQ (T + R.blank + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ i

end
end MindFormal.A617Choice.FullTraining.Parameters
