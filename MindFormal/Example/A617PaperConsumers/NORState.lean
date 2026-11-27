import MindFormal.Example.A617PaperConsumers.NORArithmetic

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.NOR
noncomputable section
open Set
open scoped NNReal

variable {N : ℕ} (hN : 5 ≤ N) (s : ℝ)
  (G : PhysicalGlobalData N 2 (Fin 2) Unit)
  (hdata : G.data = canonicalPresenceData (mind hN s).drift)

include hdata

theorem target_bounds (i : Fin N) (t : ℝ) :
    0 ≤ G.target i t ∧ G.target i t < 9 / 10 := by
  have hh := G.target_bounds i t
  have hg : G.data.activity.g = (1 / 10 : ℝ) := by
    rw [hdata]
    norm_num [mind, base, RationalMind.toInstance, EquationInstance.drift, canonicalPresenceData]
  rw [hg] at hh
  exact ⟨hh.1, by linarith [hh.2]⟩

theorem block_activity {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hx : ∀ i, mindActivity (G.state a) i ≤ 91 / 100)
    (hξ : ∀ r ∈ Icc a t, ∀ i,
      |G.driver r.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))| ≤ 1 / 1000)
    (i : Fin N) : mindActivity (G.state t) i ≤ 912 / 1000 := by
  have hb := (G.activity_from_bounds i ha hat (lo := 0) (hi := 9 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun r _ ↦ ⟨(target_bounds hN s G hdata i r).1,
      (target_bounds hN s G hdata i r).2.le⟩) (fun r hr ↦ hξ r hr i)).2
  have hν : G.data.activity.ν = 100 := by rw [hdata]; rfl
  simp only [referenceActivity, hν] at hb
  have he : Real.exp (-(100 : ℝ) * (t - a)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  nlinarith [hx i, mul_le_mul_of_nonneg_right (hx i) (Real.exp_pos (-(100 : ℝ) * (t - a))).le]

theorem block_activity_terminal {a : ℝ} (ha : 0 ≤ a)
    (hx : ∀ i, mindActivity (G.state a) i ≤ 91 / 100)
    (hξ : ∀ r ∈ Icc a (a + 1 / 5), ∀ i,
      |G.driver r.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))| ≤ 1 / 1000)
    (i : Fin N) : mindActivity (G.state (a + 1 / 5)) i < 91 / 100 := by
  have hb := (G.activity_from_bounds i ha (by linarith : a ≤ a + 1 / 5)
    (lo := 0) (hi := 9 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun r _ ↦ ⟨(target_bounds hN s G hdata i r).1,
      (target_bounds hN s G hdata i r).2.le⟩) (fun r hr ↦ hξ r hr i)).2
  have hν : G.data.activity.ν = 100 := by rw [hdata]; rfl
  simp only [referenceActivity, hν] at hb
  rw [show - (100 : ℝ) * (a + 1 / 5 - a) = -20 by ring] at hb
  have hm := mul_le_mul_of_nonneg_right (hx i) (Real.exp_pos (-20)).le
  have he := terminal_activity_numbers.1
  linarith [Real.exp_pos (-20)]

theorem block_trace {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hx : ∀ i, mindActivity (G.state a) i ≤ 91 / 100)
    (hr : ∀ i, mindTrace (G.state a) i () ≤ 1)
    (hξ : ∀ r ∈ Icc a t, ∀ i,
      |G.driver r.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))| ≤ 1 / 1000)
    (i : Fin N) : mindTrace (G.state t) i () ≤ 1 := by
  apply G.trace_le_from ha hat (X := 912 / 1000) (by norm_num) (fun j _ ↦ hr j)
  intro r hrr j
  exact block_activity hN s G hdata ha hrr.1 hx
    (fun u hu k ↦ hξ u ⟨hu.1, hu.2.trans hrr.2⟩ k) j

/-- The complete original relation vector stays below the induction cap,
without adding a stopped enclosure as an assumption. -/
theorem block_relations {a t R : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t - a ≤ 1 / 5) (hR : 5 ≤ R)
    (hx : ∀ i, mindActivity (G.state a) i ≤ 91 / 100)
    (hr : ∀ i, mindTrace (G.state a) i () ≤ 1)
    (hW : ∀ i j, |mindRelation (G.state a) i j| ≤ R)
    (hu : ∀ r ∈ Ioc a t, ∀ i, G.input r i ≤ N ^ 2 * (1000 * (1 + R)))
    (hξx : ∀ r ∈ Icc a t, ∀ i,
      |G.driver r.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))| ≤ 1 / 1000)
    (hξW : ∀ r ∈ Icc a t, ∀ i j,
      |G.driver r.toNNReal (.inl (i, j)) - G.driver a.toNNReal (.inl (i, j))| ≤ 1 / 1000)
    (i j : Fin N) : |mindRelation (G.state t) i j| < (103 / 100) * R := by
  let F : ℝ := (1 / 10) * (1 + R) + 4 / 10000
  have hh := G.nonfloor_linear_from (fun ij : Fin N × Fin N ↦ Sum.inl ij)
    (fun _ ↦ rfl) ha hat (W := R) (b := 1 / 1000) (F := F) (c := 1 / 1000)
    (by linarith) (by norm_num) (by dsimp [F]; linarith) (by norm_num)
    (fun ij ↦ hW ij.1 ij.2) (fun r hrr ij ↦ hξW r hrr ij.1 ij.2) (by
      intro r hrr ij
      let w : ℝ := ‖fun kl : Fin N × Fin N ↦ G.state r (.inl kl)‖
      have hw : 0 ≤ w := norm_nonneg _
      have hb := relation_drift_bound hN s (G.state r) (G.input r) (G.pulse r)
        (G.realPath r).property
        (fun k ↦ (block_activity hN s G hdata ha hrr.1.le hx
          (fun u huu l ↦ hξx u ⟨huu.1, huu.2.trans hrr.2⟩ l) k).trans (by norm_num))
        (block_trace hN s G hdata ha hrr.1.le hx hr
          (fun u huu l ↦ hξx u ⟨huu.1, huu.2.trans hrr.2⟩ l))
        (fun k l ↦ norm_le_pi_norm (fun kl : Fin N × Fin N ↦ G.state r (.inl kl)) (k, l))
        (fun k ↦ ⟨G.input_nonneg r k, hu r hrr k⟩) (G.pulse_mem r) ij.1 ij.2
      rw [hdata]
      exact hb.trans ((relation_linear_bound hN hw).trans_eq (by dsimp [F]; ring))) (i, j)
  exact hh.trans_lt (block_linear_envelope hR ht)

end
end MindFormal.A617PaperConsumers.Moving.NOR
