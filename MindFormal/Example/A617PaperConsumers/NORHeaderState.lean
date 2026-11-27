import MindFormal.Example.A617PaperConsumers.NORState
import MindFormal.Example.A617PaperConsumers.NORTargets

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.NOR
noncomputable section
open Set
open scoped NNReal

variable {N : ℕ} (hN : 5 ≤ N) (s : ℝ)
  (G : PhysicalGlobalData N 2 (Fin 2) Unit)
  (hdata : G.data = canonicalPresenceData (mind hN s).drift) (hstart : G.state 0 = 0)

include hdata hstart

theorem header_activity {t : ℝ} (ht : 0 ≤ t)
    (hξ : ∀ r ∈ Icc 0 t, ∀ i, |G.driver r.toNNReal (.inr (.inl i))| ≤ 1 / 1000)
    (i : Fin N) : mindActivity (G.state t) i < 902 / 1000 := by
  have hb := (G.activity_from_bounds i le_rfl ht (lo := 0) (hi := 9 / 10)
    (b := 1 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun r _ ↦ ⟨(target_bounds hN s G hdata i r).1, (target_bounds hN s G hdata i r).2.le⟩)
    (fun r hr ↦ by simpa [G.driver_zero] using hξ r hr i)).2
  have hν : G.data.activity.ν = 100 := by rw [hdata]; rfl
  rw [hstart] at hb
  simp only [referenceActivity, hν, mindActivity, Pi.zero_apply] at hb
  change G.state t (.inr (.inl i)) < 902 / 1000
  linarith [Real.exp_pos (-(100 : ℝ) * (t - 0))]

theorem header_trace {t : ℝ} (ht : 0 ≤ t)
    (hξ : ∀ r ∈ Icc 0 t, ∀ i, |G.driver r.toNNReal (.inr (.inl i))| ≤ 1 / 1000)
    (i : Fin N) : mindTrace (G.state t) i () < 1 := by
  have hh := G.trace_le_from le_rfl ht (X := 902 / 1000) (Xr := 902 / 1000) le_rfl
    (by intro j l; rw [hstart]; norm_num [mindTrace])
    (fun r hr j ↦ (header_activity hN s G hdata hstart hr.1
      (fun u hu k ↦ hξ u ⟨hu.1, hu.2.trans hr.2⟩ k) j).le) i ()
  linarith

theorem header_relations {t : ℝ} (ht : 0 ≤ t) (hth : t ≤ 1 / 100)
    (hu : ∀ r ∈ Ioc 0 t, ∀ i, G.input r i ≤ 600 * N ^ 2)
    (hξx : ∀ r ∈ Icc 0 t, ∀ i, |G.driver r.toNNReal (.inr (.inl i))| ≤ 1 / 1000)
    (hξW : ∀ r ∈ Icc 0 t, ∀ i j, |G.driver r.toNNReal (.inl (i, j))| ≤ 1 / 1000)
    (i j : Fin N) : |mindRelation (G.state t) i j| < 1 / 10 := by
  have hh := G.nonfloor_linear_from (fun ij : Fin N × Fin N ↦ Sum.inl ij)
    (fun _ ↦ rfl) le_rfl ht (W := 0) (b := 1 / 1000) (F := 6 + 4 / 10000) (c := 1 / 1000)
    le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by intro ij; rw [hstart]; simp)
    (fun r hr ij ↦ by simpa [G.driver_zero] using hξW r hr ij.1 ij.2) (by
      intro r hr ij
      let w : ℝ := ‖fun kl : Fin N × Fin N ↦ G.state r (.inl kl)‖
      have hw : 0 ≤ w := norm_nonneg _
      have hb := relation_drift_bound hN s (G.state r) (G.input r) (G.pulse r)
        (G.realPath r).property
        (fun k ↦ (header_activity hN s G hdata hstart hr.1.le
          (fun u huu l ↦ hξx u ⟨huu.1, huu.2.trans hr.2⟩ l) k).le.trans (by norm_num))
        (fun k ↦ (header_trace hN s G hdata hstart hr.1.le
          (fun u huu l ↦ hξx u ⟨huu.1, huu.2.trans hr.2⟩ l) k).le)
        (fun k l ↦ norm_le_pi_norm (fun kl : Fin N × Fin N ↦ G.state r (.inl kl)) (k, l))
        (fun k ↦ ⟨G.input_nonneg r k, hu r hr k⟩) (G.pulse_mem r) ij.1 ij.2
      rw [hdata]
      have hb' := hb.trans (by
        convert relation_linear_bound hN (B := 600) hw using 1
        ring)
      exact hb'.trans (show (1 / 10000 : ℝ) * 600 + 4 / 10000 + (1 / 1000) * w ≤
        6 + 4 / 10000 + (1 / 1000) * w by linarith)) (i, j)
  simp only [zero_add, sub_zero] at hh
  exact hh.trans_lt (header_linear_envelope hth)

theorem header_targets {T : ℝ} (hTH : T ≤ 1 / 100)
    (hu : ∀ r ∈ Ioc 0 T, ∀ i, G.input r i ≤ 600 * N ^ 2)
    (hret : ∀ r ∈ Ioc 0 T, ∀ i, |G.input r i - display hN (600 * N ^ 2) false false i| ≤ 1)
    (hξx : ∀ r ∈ Icc 0 T, ∀ i, |G.driver r.toNNReal (.inr (.inl i))| ≤ 1 / 1000)
    (hξW : ∀ r ∈ Icc 0 T, ∀ i j, |G.driver r.toNNReal (.inl (i, j))| ≤ 1 / 1000) :
    ∀ r ∈ Ioc 0 T, (88 / 100 : ℝ) < G.target (label hN 2) r ∧
      ∀ i, i ≠ label hN 2 → G.target i r = 0 := by
  intro r hr
  have hxx u (huu : u ∈ Icc 0 r) i := hξx u ⟨huu.1, huu.2.trans hr.2⟩ i
  have hww u (huu : u ∈ Icc 0 r) i j := hξW u ⟨huu.1, huu.2.trans hr.2⟩ i j
  have hx i : mindActivity (G.state r) i ≤ 1 :=
    (header_activity hN s G hdata hstart hr.1.le hxx i).le.trans (by norm_num)
  have hw i j : |mindRelation (G.state r) i j| ≤ 1 / 10 :=
    (header_relations hN s G hdata hstart hr.1.le (hr.2.trans hTH)
      (fun u huu ↦ hu u ⟨huu.1, huu.2.trans hr.2⟩) hxx hww i j).le
  let U : ℝ := 600 * N ^ 2
  have hn : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (N : ℝ) ≠ 0 := by linarith
  have hU : 600 ≤ U := by dsimp [U]; nlinarith [sq_nonneg ((N : ℝ) - 5)]
  have hal : N * (1 / 10 : ℝ) + 1 + 2 / 10000 < ((12 / 1000) / N) * U := by
    rw [show ((12 / 1000 : ℝ) / N) * U = (36 / 5 : ℝ) * N by dsimp [U]; field_simp [hn0]; ring]
    linarith
  let J := assembledInputs G.data (G.input r) (G.pulse r) (G.state r)
  have hJ : 0 ≤ J := fun i ↦ G.data.transform.nonneg _
  have hp i : |J i - display hN U false false i| ≤ ((12 / 1000) / N) * U := by
    have hb := input_perturbation hN s (G.state r) (G.input r) (display hN U false false)
      (G.pulse r) (G.realPath r).property hx hw (G.input_nonneg r)
      (display_nonneg hN (by linarith) false false) (hret r hr) (G.pulse_mem r) i
    rw [ ← hdata] at hb
    exact hb.trans hal.le
  have hσ : G.data.activity.σ = 1 := by
    rw [hdata]; norm_num [mind, base, RationalMind.toInstance, EquationInstance.drift,
        canonicalPresenceData]
  have hg : G.data.activity.g = (1 / 10 : ℝ) := by
    rw [hdata]; norm_num [mind, base, RationalMind.toInstance, EquationInstance.drift,
        canonicalPresenceData]
  change (88 / 100 : ℝ) < normalizedTarget _ _ J (label hN 2) ∧
    ∀ i, i ≠ label hN 2 → normalizedTarget _ _ J i = 0
  rw [hσ, hg]
  refine ⟨header_target hN hU J hJ hp, fun i hi ↦ ?_⟩
  apply gate_target_wrong hN hU false false J hJ hp i
  rintro ⟨j, rfl, hj⟩
  have hj2 : j = 2 := hj
  exact hi (congrArg (label hN) hj2)

end
end MindFormal.A617PaperConsumers.Moving.NOR
