import MindFormal.Example.A617PaperConsumers.NORHeaderState
import MindFormal.Example.A617PaperConsumers.NORBlock
import MindFormal.Run.A617PaperConsumers.BoundedClocks
import MindFormal.Equations.NativeCompletion

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.NOR
noncomputable section
open Set
open scoped NNReal

variable {N : ℕ} (hN : 5 ≤ N) (s : ℝ)
  (G : PhysicalGlobalData N 2 (Fin 2) Unit)
  (hdata : G.data = canonicalPresenceData (mind hN s).drift) (hstart : G.state 0 = 0)
  (hreads : G.reads = (mind hN s).reads)

include hdata hstart hreads

theorem header_wrong_score {t : ℝ} (ht : 0 ≤ t) (htH : t ≤ 1 / 100)
    (hu : ∀ r ∈ Ioc 0 t, ∀ i, G.input r i ≤ 600 * N ^ 2)
    (hret : ∀ r ∈ Ioc 0 t, ∀ i, |G.input r i - display hN (600 * N ^ 2) false false i| ≤ 1)
    (hξx : ∀ r ∈ Icc 0 t, ∀ i, |G.driver r.toNNReal (.inr (.inl i))| ≤ 1 / 1000)
    (hξW : ∀ r ∈ Icc 0 t, ∀ i j, |G.driver r.toNNReal (.inl (i, j))| ≤ 1 / 1000)
    {i : Fin N} (hi : i ≠ label hN 2) :
    G.reads.output (physicalReadState i (G.realPath t)) < 21 / 10000 := by
  have htarg := header_targets hN s G hdata hstart htH hu hret hξx hξW
  have hb := (G.activity_from_bounds i le_rfl ht (lo := 0) (hi := 0)
    (b := 1 / 1000) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (fun r hr ↦ by rw [(htarg r hr).2 i hi]; exact ⟨le_rfl, le_rfl⟩)
    (fun r hr ↦ by simpa [G.driver_zero] using hξx r hr i)).2
  rw [hstart] at hb
  simp only [referenceActivity, mindActivity, Pi.zero_apply, sub_self, zero_mul, zero_add] at hb
  have he := (abs_lt.mp (native_score_error hN s G hreads t i).2).2
  change G.state t (.inr (.inl i)) ≤ 2 * (1 / 1000) at hb
  change _ - G.state t (.inr (.inl i)) < 1 / 10000 at he
  linarith

theorem header_correct_score
    (hu : ∀ r ∈ Ioc 0 (1 / 100 : ℝ), ∀ i, G.input r i ≤ 600 * N ^ 2)
    (hret : ∀ r ∈ Ioc 0 (1 / 100 : ℝ), ∀ i,
      |G.input r i - display hN (600 * N ^ 2) false false i| ≤ 1)
    (hξx : ∀ r ∈ Icc 0 (1 / 100 : ℝ), ∀ i, |G.driver r.toNNReal (.inr (.inl i))| ≤ 1 / 1000)
    (hξW : ∀ r ∈ Icc 0 (1 / 100 : ℝ), ∀ i j, |G.driver r.toNNReal (.inl (i, j))| ≤ 1 / 1000) :
    (55 / 100 : ℝ) < G.reads.output (physicalReadState (label hN 2) (G.realPath (1 / 100))) := by
  have htarg := header_targets hN s G hdata hstart le_rfl hu hret hξx hξW
  have hb := (G.activity_from_bounds (label hN 2) le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 100)
    (lo := 88 / 100) (hi := 9 / 10) (b := 1 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun r hr ↦ ⟨(htarg r hr).1.le, (target_bounds hN s G hdata (label hN 2) r).2.le⟩)
    (fun r hr ↦ by simpa [G.driver_zero] using hξx r hr (label hN 2))).1
  rw [hstart] at hb
  have hν : G.data.activity.ν = 100 := by rw [hdata]; rfl
  simp only [referenceActivity, hν, mindActivity, Pi.zero_apply] at hb
  norm_num at hb
  have he := (abs_lt.mp (native_score_error hN s G hreads (1 / 100) (label hN 2)).2).1
  change - (1 / 10000 : ℝ) < _ - G.state (1 / 100) (.inr (.inl (label hN 2))) at he
  linarith [PageBank.exp_neg_one_bound]

/-- The first native act and its complete entry enclosure are derived from
the received header until the capped hit, rather than assigned by a clock. -/
theorem header_first
    (hu : ∀ r ∈ Ioc 0 (cappedFirstAct G : ℝ), ∀ i, G.input r i ≤ 600 * N ^ 2)
    (hret : ∀ r ∈ Ioc 0 (cappedFirstAct G : ℝ), ∀ i,
      |G.input r i - display hN (600 * N ^ 2) false false i| ≤ 1)
    (hξx : ∀ r ∈ Icc 0 (1 / 100 : ℝ), ∀ i, |G.driver r.toNNReal (.inr (.inl i))| ≤ 1 / 1000)
    (hξW : ∀ r ∈ Icc 0 (1 / 100 : ℝ), ∀ i j, |G.driver r.toNNReal (.inl (i, j))| ≤ 1 / 1000) :
    ∃ τ ∈ Icc (0 : ℝ) (1 / 100),
      ((G.native (1 / 100) false).search 0).event = some (τ, label hN 2) ∧
      (∀ i, mindActivity (G.state τ) i < 902 / 1000) ∧
      (∀ i, mindTrace (G.state τ) i () < 1) ∧
      ∀ i j, |mindRelation (G.state τ) i j| < 1 / 10 := by
  let S := G.native (1 / 100) false
  cases he : (S.search 0).event with
  | none =>
    have hcap : cappedFirstAct G = 1 / 100 := by
      apply WithTop.coe_injective
      rw [coe_cappedFirstAct]
      apply min_eq_right
      apply le_of_not_ge
      intro hh
      have hn := (physicalGlobal_hitTime_le G (1 / 100) false 0).mp hh
      apply hn
      rwa [ ← physicalGlobal_native_event]
    have hu' r (hr : r ∈ Ioc (0 : ℝ) (1 / 100)) :=
      hu r (by simpa only [hcap, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hr)
    have hr' r (hr : r ∈ Ioc (0 : ℝ) (1 / 100)) :=
      hret r (by simpa only [hcap, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hr)
    have hc := header_correct_score hN s G hdata hstart hreads hu' hr' hξx hξW
    have hn := (S.search 0).deferred he (1 / 100)
      ⟨by rw [S.initial_release]; norm_num, le_rfl⟩ (label hN 2)
    rw [action_guard hN s G hreads] at hn
    rw [ite_eq_left (show (label hN 2).val < 3 by norm_num [label])] at hn
    linarith
  | some p =>
    rcases p with ⟨τ, i⟩
    have ha := (S.search 0).attained τ i he
    have ht : τ ∈ Icc (0 : ℝ) (1 / 100) :=
      ⟨by simpa [S.initial_release] using ha.1, ha.2.1⟩
    have hcap := cappedFirstAct_hit G (1 / 100) he ht.2
    have hu' r (hr : r ∈ Ioc (0 : ℝ) τ) :=
      hu r (by simpa only [hcap, Real.coe_toNNReal _ ht.1] using hr)
    have hr' r (hr : r ∈ Ioc (0 : ℝ) τ) :=
      hret r (by simpa only [hcap, Real.coe_toNNReal _ ht.1] using hr)
    have hxx r (hr : r ∈ Icc 0 τ) k := hξx r ⟨hr.1, hr.2.trans ht.2⟩ k
    have hww r (hr : r ∈ Icc 0 τ) k l := hξW r ⟨hr.1, hr.2.trans ht.2⟩ k l
    have hi : i = label hN 2 := by
      by_contra hn
      have hw := header_wrong_score hN s G hdata hstart hreads ht.1 ht.2 hu' hr' hxx hww hn
      have hq := ha.2.2
      rw [action_guard hN s G hreads] at hq
      split_ifs at hq <;> linarith
    subst i
    exact ⟨τ, ht, rfl, header_activity hN s G hdata hstart ht.1 hxx,
      header_trace hN s G hdata hstart ht.1 hxx,
      header_relations hN s G hdata hstart ht.1 ht.2 hu' hxx hww⟩

end
end MindFormal.A617PaperConsumers.Moving.NOR
