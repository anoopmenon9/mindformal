import MindFormal.Example.A617PaperConsumers.NORState
import MindFormal.Example.A617PaperConsumers.NORTargets
import MindFormal.Run.NativeWindow

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.NOR
noncomputable section
open Set
open scoped NNReal

variable {N : ℕ} (hN : 5 ≤ N) (s : ℝ)
  (G : PhysicalGlobalData N 2 (Fin 2) Unit)
  (hdata : G.data = canonicalPresenceData (mind hN s).drift)

variable {a R : ℝ} (ha : 0 ≤ a) (hR : 5 ≤ R) (b₁ b₂ : Bool)
  (hx : ∀ i, mindActivity (G.state a) i ≤ 91 / 100)
  (hr : ∀ i, mindTrace (G.state a) i () ≤ 1)
  (hW : ∀ i j, |mindRelation (G.state a) i j| ≤ R)
  (hu : ∀ r ∈ Ioc a (a + 1 / 5), ∀ i, G.input r i ≤ N ^ 2 * (1000 * (1 + R)))
  (hret : ∀ r ∈ Ioc a (a + 1 / 5), ∀ i,
    |G.input r i - display hN (100 * N ^ 2 * (1 + R)) b₁ b₂ i| ≤ 1)
  (hξx : ∀ r ∈ Icc a (a + 1 / 5), ∀ i,
    |G.driver r.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))| ≤ 1 / 1000)
  (hξW : ∀ r ∈ Icc a (a + 1 / 5), ∀ i j,
    |G.driver r.toNNReal (.inl (i, j)) - G.driver a.toNNReal (.inl (i, j))| ≤ 1 / 1000)

include ha hR hx hr hW hu hret hξx hξW hdata

theorem block_targets : ∀ t ∈ Ioc a (a + 1 / 5),
    (∀ i, correct hN b₁ b₂ i → (37 / 100 : ℝ) < G.target i t) ∧
    ∀ i, ¬correct hN b₁ b₂ i → G.target i t = 0 := by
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
  have hp i : |J i - display hN U b₁ b₂ i| ≤ ((12 / 1000) / N) * U := by
    have hb := input_perturbation hN s (G.state t) (G.input t) (display hN U b₁ b₂)
      (G.pulse t) (G.realPath t).property hxx' hww' (G.input_nonneg t)
      (display_nonneg hN (by linarith) b₁ b₂) (hret t ht) (G.pulse_mem t) i
    rw [ ← hdata] at hb
    exact hb.trans (raw_allowance hN hR).le
  have hσ : G.data.activity.σ = 1 := by
    rw [hdata]; norm_num [mind, base, RationalMind.toInstance, EquationInstance.drift,
        canonicalPresenceData]
  have hg : G.data.activity.g = (1 / 10 : ℝ) := by
    rw [hdata]; norm_num [mind, base, RationalMind.toInstance, EquationInstance.drift,
        canonicalPresenceData]
  change (∀ i, correct hN b₁ b₂ i → 37 / 100 < normalizedTarget _ _ J i) ∧
    ∀ i, ¬correct hN b₁ b₂ i → normalizedTarget _ _ J i = 0
  rw [hσ, hg]
  exact ⟨gate_target_correct hN hU b₁ b₂ J hJ hp,
    gate_target_wrong hN hU b₁ b₂ J hJ hp⟩

theorem block_correct_lower {t : ℝ} (ht : t ∈ Icc a (a + 1 / 5))
    (i : Fin N) (hi : correct hN b₁ b₂ i) :
    (37 / 100 : ℝ) * (1 - Real.exp (-100 * (t - a))) - 2 / 1000 ≤ mindActivity (G.state t) i := by
  have htarg := block_targets hN s G hdata ha hR b₁ b₂ hx hr hW hu hret hξx hξW
  have hb := (G.activity_from_bounds i ha ht.1 (lo := 37 / 100) (hi := 9 / 10)
    (b := 1 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun r hrr ↦ ⟨((htarg r ⟨hrr.1, hrr.2.trans ht.2⟩).1 i hi).le,
      (target_bounds hN s G hdata i r).2.le⟩)
    (fun r hrr ↦ hξx r ⟨hrr.1, hrr.2.trans ht.2⟩ i)).1
  have hν : G.data.activity.ν = 100 := by rw [hdata]; rfl
  simp only [referenceActivity, hν] at hb
  have hn : 0 ≤ mindActivity (G.state a) i := (G.realPath a).property.1 i
  nlinarith [mul_nonneg hn (Real.exp_pos (-(100 : ℝ) * (t - a))).le]

omit ha hR hx hr hW hu hret hξx hξW hdata in
theorem native_score_error (hreads : G.reads = (mind hN s).reads) (t : ℝ) (i : Fin N) :
    |G.reads.attention (physicalReadState i (G.realPath t)) -
      mindActivity (G.state t) i| < 1 / 10000 ∧
    |G.reads.output (physicalReadState i (G.realPath t)) -
      mindActivity (G.state t) i| < 1 / 10000 := by
  rw [hreads]
  have h := score_error (by norm_num : (0 : ℝ) < 1 / 10000)
    (mindActivity (G.state t) i, mindValue (G.state t) i)
  exact ⟨h, h⟩

theorem block_action_scores (hreads : G.reads = (mind hN s).reads) :
    (∀ i, correct hN b₁ b₂ i → (367899999 / 1000000000 : ℝ) <
      G.reads.output (physicalReadState i (G.realPath (a + 1 / 5)))) ∧
    ∀ i, ¬correct hN b₁ b₂ i →
      G.reads.output (physicalReadState i (G.realPath (a + 1 / 5))) < 4100002 / 1000000000 := by
  constructor
  · intro i hi
    have hb := block_correct_lower hN s G hdata ha hR b₁ b₂ hx hr hW hu hret hξx hξW
      ⟨by linarith, le_rfl⟩ i hi
    rw [show - (100 : ℝ) * (a + 1 / 5 - a) = -20 by ring] at hb
    have he := (abs_lt.mp (native_score_error hN s G hreads (a + 1 / 5) i).2).1
    linarith [terminal_activity_numbers.2.1]
  · intro i hi
    have htarg := block_targets hN s G hdata ha hR b₁ b₂ hx hr hW hu hret hξx hξW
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

omit ha hR hx hr hW hu hret hξx hξW hdata in
theorem action_guard (hreads : G.reads = (mind hN s).reads) (t : ℝ) (i : Fin N) :
    G.reads.guards false (G.realPath t) i =
      if i.val < 3 then G.reads.output (physicalReadState i (G.realPath t)) - (3 / 10 : ℝ) else -
          1 := by
  have hout : G.reads.outputs i = decide (i.val < 3) := by rw [hreads]; rfl
  have hbar : G.reads.actionBar = (3 / 10 : ℝ) := by
    rw [hreads]; norm_num [mind, base, RationalMind.toInstance]
  change (if G.reads.outputs i then _ else - 1) = _
  rw [hout, hbar]
  simp

theorem block_next_act (hreads : G.reads = (mind hN s).reads)
    (hpause : G.pause false = (1 / 5 : ℝ)) (B : ℝ≥0) {k : ℕ} {i₀ : Fin N}
    (he : ((G.native B false).search k).event = some (a, i₀)) (hB : a + 1 / 5 ≤ B) :
    ∃ i, correct hN b₁ b₂ i ∧
      ((G.native B false).search (k + 1)).event = some (a + 1 / 5, i) := by
  let S := G.native B false
  have hrel : S.release (k + 1) = a + 1 / 5 := by
    rw [S.next_release k a i₀ he]; exact congrArg (a + ·) hpause
  have hm := block_action_scores hN s G hdata ha hR b₁ b₂ hx hr hW hu hret hξx hξW hreads
  have hh := native_release_in_set (S.search (k + 1)) {i | correct hN b₁ b₂ i}
    (by rw [hrel]; exact hB) (by
      obtain ⟨i, hi⟩ := correct_exists hN b₁ b₂
      refine ⟨i, hi, ?_⟩
      rw [hrel, action_guard hN s G hreads]
      have hi3 : i.val < 3 := by obtain ⟨j, rfl, _⟩ := hi; exact j.isLt
      rw [ite_eq_left hi3]
      linarith [hm.1 i hi]) (by
      intro i hi
      rw [hrel, action_guard hN s G hreads]
      split_ifs <;> linarith [hm.2 i hi])
  simpa only [hrel, mem_ofPred_eq] using hh

theorem block_native_focus (hreads : G.reads = (mind hN s).reads)
    (hpause : G.pause true = (1 / 10 : ℝ)) (B : ℝ≥0) (hB : a + 1 / 5 ≤ B) :
    ∃ k t i, t ∈ Icc (a + 1 / 10) (a + 1 / 5) ∧
      ((G.native B true).search k).event = some (t, i) := by
  obtain ⟨i, hi⟩ := correct_exists hN b₁ b₂
  apply native_event_in_window (G.native B true) (by linarith)
    (by rw [hpause]; linarith) hB i
  intro t ht
  have hb := block_correct_lower hN s G hdata ha hR b₁ b₂ hx hr hW hu hret hξx hξW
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
