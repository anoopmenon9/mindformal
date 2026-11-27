import MindFormal.Example.A617PaperConsumers.NORHeader

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.NOR
noncomputable section
open Set
open scoped NNReal

theorem header_strict {N : ℕ} (hN : 5 ≤ N) (s : ℝ)
    (G : PhysicalGlobalData N 2 (Fin 2) Unit)
    (hdata : G.data = canonicalPresenceData (mind hN s).drift)
    (hstart : G.state 0 = 0) (hreads : G.reads = (mind hN s).reads)
    (hu : ∀ r ∈ Ioc 0 (cappedFirstAct G : ℝ), ∀ i, G.input r i ≤ 600 * N ^ 2)
    (hret : ∀ r ∈ Ioc 0 (cappedFirstAct G : ℝ), ∀ i,
      |G.input r i - display hN (600 * N ^ 2) false false i| ≤ 1)
    (hξx : ∀ r ∈ Icc 0 (1 / 100 : ℝ), ∀ i, |G.driver r.toNNReal (.inr (.inl i))| ≤ 1 / 1000)
    (hξW : ∀ r ∈ Icc 0 (1 / 100 : ℝ), ∀ i j, |G.driver r.toNNReal (.inl (i, j))| ≤ 1 / 1000) :
    (cappedFirstAct G : ℝ) < 1 / 100 := by
  obtain ⟨t, ht, he, _⟩ := header_first hN s G hdata hstart hreads hu hret hξx hξW
  have hc := cappedFirstAct_hit G (1 / 100) he ht.2
  rw [hc, Real.coe_toNNReal _ ht.1]
  by_contra hn
  have hte : t = (1 / 100 : ℝ) := le_antisymm ht.2 (le_of_not_gt hn)
  subst t
  have hcap : cappedFirstAct G = 1 / 100 := by
    rw [hc]
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (by norm_num)]
    norm_num
  have hscore := header_correct_score hN s G hdata hstart hreads
    (fun r hr ↦ hu r (by simpa only [hcap, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
        hr))
    (fun r hr ↦ hret r (by simpa only [hcap, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
        using hr))
    hξx hξW
  have hneg i : G.reads.guards false (G.realPath 0) i < 0 := by
    rw [action_guard hN s G hreads]
    have hs := (abs_lt.mp (native_score_error hN s G hreads 0 i).2).2
    rw [hstart] at hs
    simp only [mindActivity, Pi.zero_apply, sub_zero] at hs
    split_ifs <;> linarith
  have hcontact := (native_guard_contact ((G.native (1 / 100) false).search 0)
    (label hN 2) he (by simpa only [(G.native (1 / 100) false).initial_release] using hneg)).1
  rw [action_guard hN s G hreads] at hcontact
  rw [ite_eq_left (show (label hN 2).val < 3 by norm_num [label])] at hcontact
  linarith

end
end MindFormal.A617PaperConsumers.Moving.NOR
