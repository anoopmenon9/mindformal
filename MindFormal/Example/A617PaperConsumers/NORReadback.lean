import MindFormal.Example.A617PaperConsumers.NORBlock
import MindFormal.Example.A617PaperConsumers.NORReadbackTargets
import MindFormal.Run.NativeWindow

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.NOR
noncomputable section
open Set
open scoped NNReal

variable {N : ℕ} (hN : 5 ≤ N) (s : ℝ)
  (G : PhysicalGlobalData N 2 (Fin 2) Unit)
  (hdata : G.data = canonicalPresenceData (mind hN s).drift)

variable {a R : ℝ} (ha : 0 ≤ a) (hR : 5 ≤ R) (accept : Bool)
  (hx : ∀ i, mindActivity (G.state a) i ≤ 91 / 100)
  (hr : ∀ i, mindTrace (G.state a) i () ≤ 1)
  (hW : ∀ i j, |mindRelation (G.state a) i j| ≤ R)
  (hu : ∀ r ∈ Ioc a (a + 1 / 5), ∀ i, G.input r i ≤ N ^ 2 * (1000 * (1 + R)))
  (hret : ∀ r ∈ Ioc a (a + 1 / 5), ∀ i,
    |G.input r i - readbackDisplay hN (100 * N ^ 2 * (1 + R)) accept i| ≤ 1)
  (hξx : ∀ r ∈ Icc a (a + 1 / 5), ∀ i,
    |G.driver r.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))| ≤ 1 / 1000)
  (hξW : ∀ r ∈ Icc a (a + 1 / 5), ∀ i j,
    |G.driver r.toNNReal (.inl (i, j)) - G.driver a.toNNReal (.inl (i, j))| ≤ 1 / 1000)

include ha hR hx hr hW hu hret hξx hξW hdata

theorem readback_targets : ∀ t ∈ Ioc a (a + 1 / 5),
    (∀ i, i ∈ readbackSet hN accept → (37 / 100 : ℝ) < G.target i t) ∧
    ∀ i, ¬i ∈ readbackSet hN accept → G.target i t = 0 := by
  intro t ht
  have hxx r (hrr : r ∈ Icc a t) i := hξx r ⟨hrr.1, hrr.2.trans ht.2⟩ i
  have hww r (hrr : r ∈ Icc a t) i j := hξW r ⟨hrr.1, hrr.2.trans ht.2⟩ i j
  have hxx' i : mindActivity (G.state t) i ≤ 1 :=
    (block_activity hN s G hdata ha ht.1.le hx hxx i).trans (by norm_num)
  have hww' i j : |mindRelation (G.state t) i j| ≤ (103 / 100) * R :=
    (block_relations hN s G hdata ha ht.1.le (by linarith [ht.2]) hR hx hr hW
      (fun r hrr ↦ hu r ⟨hrr.1, hrr.2.trans ht.2⟩) hxx hww i j).le
  let U : ℝ := 100 * N ^ 2 * (1 + R)
  have hU : 600 ≤ U := by
    have hn : (5 : ℝ) ≤ N := by exact_mod_cast hN
    have hn2 : (25 : ℝ) ≤ N ^ 2 := by nlinarith
    have hm := mul_le_mul hn2 (show (6 : ℝ) ≤ 1 + R by linarith) (by norm_num) (by norm_num)
    dsimp [U]; nlinarith
  let J := assembledInputs G.data (G.input t) (G.pulse t) (G.state t)
  have hJ : 0 ≤ J := fun i ↦ G.data.transform.nonneg _
  have hp i : |J i - readbackDisplay hN U accept i| ≤ ((12 / 1000) / N) * U := by
    have hb := input_perturbation hN s (G.state t) (G.input t) (readbackDisplay hN U accept)
      (G.pulse t) (G.realPath t).property hxx' hww' (G.input_nonneg t)
      (readback_nonnegative hN (by linarith) accept) (hret t ht) (G.pulse_mem t) i
    rw [ ← hdata] at hb
    exact hb.trans (raw_allowance hN hR).le
  have hσ : G.data.activity.σ = 1 := by
    rw [hdata]; norm_num [mind, base, RationalMind.toInstance, EquationInstance.drift,
        canonicalPresenceData]
  have hg : G.data.activity.g = (1 / 10 : ℝ) := by
    rw [hdata]; norm_num [mind, base, RationalMind.toInstance, EquationInstance.drift,
        canonicalPresenceData]
  change (∀ i, i ∈ readbackSet hN accept → 37 / 100 < normalizedTarget _ _ J i) ∧
    ∀ i, ¬i ∈ readbackSet hN accept → normalizedTarget _ _ J i = 0
  rw [hσ, hg]
  exact ⟨readback_target_correct hN hU accept J hJ hp,
    readback_target_hidden hN hU accept J hJ hp⟩

theorem readback_correct_lower {t : ℝ} (ht : t ∈ Icc a (a + 1 / 5))
    (i : Fin N) (hi : i ∈ readbackSet hN accept) :
    (37 / 100 : ℝ) * (1 - Real.exp (-100 * (t - a))) - 2 / 1000 ≤ mindActivity (G.state t) i := by
  have htarg := readback_targets hN s G hdata ha hR accept hx hr hW hu hret hξx hξW
  have hb := (G.activity_from_bounds i ha ht.1 (lo := 37 / 100) (hi := 9 / 10)
    (b := 1 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun r hrr ↦ ⟨((htarg r ⟨hrr.1, hrr.2.trans ht.2⟩).1 i hi).le,
      (target_bounds hN s G hdata i r).2.le⟩)
    (fun r hrr ↦ hξx r ⟨hrr.1, hrr.2.trans ht.2⟩ i)).1
  have hν : G.data.activity.ν = 100 := by rw [hdata]; rfl
  simp only [referenceActivity, hν] at hb
  have hn : 0 ≤ mindActivity (G.state a) i := (G.realPath a).property.1 i
  nlinarith [mul_nonneg hn (Real.exp_pos (-(100 : ℝ) * (t - a))).le]

theorem readback_scores (hreads : G.reads = (mind hN s).reads) :
    (∀ i, i ∈ readbackSet hN accept → (367899999 / 1000000000 : ℝ) <
      G.reads.output (physicalReadState i (G.realPath (a + 1 / 5)))) ∧
    ∀ i, ¬i ∈ readbackSet hN accept →
      G.reads.output (physicalReadState i (G.realPath (a + 1 / 5))) < 4100002 / 1000000000 := by
  constructor
  · intro i hi
    have hb := readback_correct_lower hN s G hdata ha hR accept hx hr hW hu hret hξx hξW
      ⟨by linarith, le_rfl⟩ i hi
    rw [show - (100 : ℝ) * (a + 1 / 5 - a) = -20 by ring] at hb
    have he := (abs_lt.mp (native_score_error hN s G hreads (a + 1 / 5) i).2).1
    linarith [terminal_activity_numbers.2.1]
  · intro i hi
    have htarg := readback_targets hN s G hdata ha hR accept hx hr hW hu hret hξx hξW
    have hb := (G.activity_from_bounds i ha (by linarith : a ≤ a + 1 / 5)
      (lo := 0) (hi := 0) (b := 1 / 1000)
      (by norm_num) (by norm_num) le_rfl (by norm_num)
      (fun r hrr ↦ by rw [(htarg r hrr).2 i hi]; exact ⟨le_rfl, le_rfl⟩)
      (fun r hrr ↦ hξx r hrr i)).2
    have hν : G.data.activity.ν = 100 := by rw [hdata]; rfl
    simp only [referenceActivity, hν, sub_zero, zero_add] at hb
    rw [show - (100 : ℝ) * (a + 1 / 5 - a) = -20 by ring] at hb
    have hm := mul_le_mul_of_nonneg_right (hx i) (Real.exp_pos (-20)).le
    have he := (abs_lt.mp (native_score_error hN s G hreads (a + 1 / 5) i).2).2
    linarith [terminal_activity_numbers.2.2]

theorem readback_awareness (hreads : G.reads = (mind hN s).reads) (i : Fin N) :
    ((1 / 5 : ℝ) ≤ mindActivity (G.state (a + 1 / 5)) i) ↔ i ∈ readbackSet hN accept := by
  have hs := readback_scores hN s G hdata ha hR accept hx hr hW hu hret hξx hξW hreads
  have he := abs_lt.mp (native_score_error hN s G hreads (a + 1 / 5) i).2
  constructor
  · intro hi
    by_contra hn
    linarith [hs.2 i hn]
  · intro hi
    linarith [hs.1 i hi]

theorem readback_native_focus (hreads : G.reads = (mind hN s).reads)
    (hpause : G.pause true = (1 / 10 : ℝ)) (B : ℝ≥0) (hB : a + 1 / 5 ≤ B) :
    ∃ k t i, t ∈ Icc (a + 1 / 10) (a + 1 / 5) ∧
      ((G.native B true).search k).event = some (t, i) := by
  obtain ⟨i, hi⟩ := (Finset.card_pos.mp (lt_of_lt_of_le (by norm_num : 0 < 1) (readback_card hN
      accept).1))
  apply native_event_in_window (G.native B true) (by linarith)
    (by rw [hpause]; linarith) hB i
  intro t ht
  have hb := readback_correct_lower hN s G hdata ha hR accept hx hr hW hu hret hξx hξW
    ⟨by linarith [ht.1], ht.2⟩ i hi
  have he : Real.exp (-(100 : ℝ) * (t - a)) ≤ Real.exp (-10) :=
    Real.exp_le_exp.mpr (by linarith [ht.1])
  have hy := (abs_lt.mp (native_score_error hN s G hreads t i).1).1
  have hb₁ : G.reads.awarenessBar = (1 / 5 : ℝ) := by
    rw [hreads]; norm_num [mind, base, RationalMind.toInstance]
  have hb₂ : G.reads.attentionBar = (1 / 4 : ℝ) := by
    rw [hreads]; norm_num [mind, base, RationalMind.toInstance]
  change 0 ≤ min (mindActivity (G.state t) i - G.reads.awarenessBar)
    (G.reads.attention (physicalReadState i (G.realPath t)) - G.reads.attentionBar)
  rw [hb₁, hb₂]
  exact le_min (by linarith [PageBank.exp_neg_ten_bound]) (by linarith [PageBank.exp_neg_ten_bound])

end
end MindFormal.A617PaperConsumers.Moving.NOR
