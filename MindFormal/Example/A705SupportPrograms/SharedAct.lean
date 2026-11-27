import MindFormal.Example.A705SupportPrograms.SharedGate
import MindFormal.Example.A705SupportPrograms.PageAct

set_option linter.style.header false
set_option linter.style.longLine false

/-! V's native acts in one certified gate: every act from age `.04` to the gate's end carries a
correct label, and one occurs by age `.24`, after any earlier act's full `.2` pause. The gate's
activity re-enters below `.91`. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable (G : PhysicalGlobalData 6 2 Unit Unit)
  (hdata : G.data = canonicalPresenceData (mind amplitude).drift)
  (hreads : G.reads = (mind amplitude).reads) (hpause : G.pause false = 1 / 5)

variable {a R : ℝ} (ha : 0 ≤ a) (hR : 5 ≤ R) (b₁ b₂ : Bool)
  (hx : ∀ i, G.x a i ≤ 91 / 100) (hr : ∀ i, G.r a i () ≤ 1) (hW : ∀ i j, |G.W a i j| ≤ R)
  (hv : ∀ t ∈ Icc a (a + 1 / 4), ∀ i b, |G.v t i b ()| ≤ 1 / 1000)
  (hu : ∀ t ∈ Ico a (a + 1 / 4), G.input t = gateInput6 (100 * (1 + R)) b₁ b₂)
  (hU : ∀ t ∈ Ioc a (a + 1 / 4), ∀ i, G.input t i ≤ 10 * (100 * (1 + (104 / 100) * R)))
  (hξx : ∀ t ∈ Icc a (a + 1 / 4), ∀ i,
    |G.driver t.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))| ≤ 1 / 1000)
  (hξW : ∀ t ∈ Icc a (a + 1 / 4), ∀ i j,
    |G.driver t.toNNReal (.inl (i, j)) - G.driver a.toNNReal (.inl (i, j))| ≤ 1 / 1000)

include hdata ha hx hξx in
/-- The gate's activity re-enters below `.91`. -/
theorem block_activity_terminal (i : Fin 6) : G.x (a + 1 / 4) i ≤ 91 / 100 := by
  have hb := (G.activity_from_bounds i ha (by linarith : a ≤ a + 1 / 4) (lo := 0) (hi := 9 / 10)
    (b := 1 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun r _ ↦ ⟨(target_cap G hdata i r).1, (target_cap G hdata i r).2.le⟩)
    (fun r hr' ↦ hξx r hr' i)).2
  have he : Real.exp (-G.data.activity.ν * (a + 1 / 4 - a)) ≤ 1833 / 100000 :=
    (Real.exp_le_exp.mpr (by rw [(physical_constants G hdata).1]; norm_num)).trans exp_neg_four.le
  have hp := Real.exp_pos (-G.data.activity.ν * (a + 1 / 4 - a))
  change _ ≤ (9 / 10 : ℝ) + (G.x a i - 9 / 10) * Real.exp (-G.data.activity.ν * (a + 1 / 4 - a)) +
    2 * (1 / 1000) at hb
  change mindActivity (G.state (a + 1 / 4)) i ≤ _
  have hxa := hx i
  have hn : 0 ≤ G.x a i := (G.realPath a).property.1 i
  by_cases hle : G.x a i ≤ 9 / 10
  · nlinarith [mul_nonneg (sub_nonneg.mpr hle) hp.le]
  · push Not at hle
    nlinarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hle.le)]

include hdata hreads ha hR hx hr hW hv hu hU hξx hξW in
/-- Every native act from age `.04` to the gate's end carries a correct label. -/
theorem block_acts_correct (B : ℝ) {m : ℕ} {τ : ℝ} {i : Fin 6}
    (he : ((G.native B false).search m).event = some (τ, i))
    (hτ : τ ∈ Ico (a + 1 / 25) (a + 1 / 4)) : correct6 b₁ b₂ i := by
  have hq := ((G.native B false).search m).attained τ i he
  by_contra hn
  have hg := (block_guards G hdata hreads ha hR b₁ b₂ hx hr hW hv hu hU hξx hξW hτ i).2 hn
  have : (0 : ℝ) ≤ G.reads.guards false (G.realPath τ) i := hq.2.2
  linarith

include hdata hreads hpause ha hR hx hr hW hv hu hU hξx hξW in
/-- Some native act lands in `[a + .04, a + .24]`. -/
theorem block_act_exists (B : ℝ) (hB : a + 1 / 4 ≤ B) :
    ∃ m τ i, ((G.native B false).search m).event = some (τ, i) ∧ τ ∈ Icc (a + 1 / 25) (a + 6 / 25) := by
  let S := G.native B false
  let P : ℕ → Prop := fun m ↦ (S.search m).event = none ∨
    ∃ τ i, (S.search m).event = some (τ, i) ∧ a + 1 / 25 ≤ τ
  have hex : ∃ m, P m := by
    obtain ⟨m, hm⟩ := A705SupportPrograms.Page.event_none_exists S
    exact ⟨m, Or.inl hm⟩
  let m₀ := Nat.find hex
  have hm₀ : P m₀ := Nat.find_spec hex
  have hbefore : ∀ m < m₀, ∃ τ i, (S.search m).event = some (τ, i) ∧ τ < a + 1 / 25 := by
    intro m hm
    have hn := Nat.find_min hex hm
    simp only [P, not_or, not_exists, not_and, not_le] at hn
    obtain ⟨hne, hlt⟩ := hn
    rcases hev : (S.search m).event with _ | ⟨τ, i⟩
    · exact absurd hev hne
    · exact ⟨τ, i, rfl, hlt τ i hev⟩
  -- the release of slot `m₀` is at most `a + .24`
  have hrel : S.release m₀ ≤ a + 6 / 25 := by
    rcases Nat.eq_zero_or_pos m₀ with h0 | hpos
    · rw [h0, S.initial_release]; linarith
    · obtain ⟨τ, i, hev, hlt⟩ := hbefore (m₀ - 1) (by omega)
      have := S.next_release (m₀ - 1) τ i hev
      rw [show m₀ - 1 + 1 = m₀ by omega] at this
      rw [this]
      change τ + G.pause false ≤ _
      rw [hpause]; linarith
  let t₀ := max (S.release m₀) (a + 1 / 25)
  have ht₀ : t₀ ∈ Icc (a + 1 / 25) (a + 6 / 25) := ⟨le_max_right _ _, max_le hrel (by linarith)⟩
  obtain ⟨i₀, hi₀⟩ := correct6_exists b₁ b₂
  have hg := (block_guards G hdata hreads ha hR b₁ b₂ hx hr hW hv hu hU hξx hξW
    ⟨ht₀.1, by linarith [ht₀.2]⟩ i₀).1 hi₀
  obtain ⟨s, j, hsj, hs⟩ := native_qualified_by (S.search m₀) ⟨le_max_left _ _, by linarith [ht₀.2]⟩
    i₀ (le_of_lt (by linarith))
  rcases hm₀ with hnone | ⟨τ, i, hev, hτ⟩
  · rw [hnone] at hsj; cases hsj
  · rw [hev] at hsj
    have hst : τ = s := (Prod.mk.inj (Option.some.inj hsj)).1
    exact ⟨m₀, τ, i, hev, hτ, hst ▸ hs |>.trans ht₀.2⟩

end
end MindFormal.A705SupportPrograms.Shared
