import MindFormal.Example.A705SupportPrograms.SharedFormNoise
import MindFormal.Example.A705SupportPrograms.SharedFormation
import MindFormal.Example.A705SupportPrograms.SharedCaps
import MindFormal.Example.A705SupportPrograms.SharedGate
import MindFormal.Run.A617PaperConsumers.FormationFocus

set_option linter.style.header false
set_option linter.style.longLine false

/-! 06.14's run on the event: every activity follows its target band within `z = 5.2·10⁻⁷` over
cell-aligned intervals, activities and traces stay below `.9 + z`, values stay within `2·10⁻⁴`, and
the received input is the preparation or the word interface. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

open A617PaperConsumers.Formation (valueRow ValueRows port Word preparation wordInput)

/-- The activity error of the cell certificate. -/
def zAct : ℝ := 52 / 10 ^ 8

theorem zAct_pos : 0 < zAct := by norm_num [zAct]

variable (G : PhysicalGlobalData 6 2 Unit Unit)
  (hdata : G.data = canonicalPresenceData (mind amplitude).drift)
  (hstart : G.state 0 = (A617PaperConsumers.Formation.start : PhysicalState 6 2 Unit Unit).val)
  (hcell : ∀ k < cellCount, ∀ r ∈ Icc ((k : ℝ) / 100) ((k + 1 : ℝ) / 100), ∀ i : Fin 6,
    |G.driver r.toNNReal (actRow i) - G.driver ((k : ℝ) / 100).toNNReal (actRow i)| ≤ 5 / 10 ^ 8)
  (htube : ∀ r ∈ Icc (0 : ℝ) (140183 / 10), ∀ d : RelVal, |G.driver r.toNNReal (relValRow d)| ≤ 1 / 20000)

include hdata hcell in
/-- The cell band with the certificate's error `z`. -/
theorem act_band {n₀ m : ℕ} (hnm : n₀ ≤ m) (hm : m ≤ cellCount) (i : Fin 6) {lo hi : ℝ}
    (hlo : 0 ≤ lo) (hlh : lo ≤ hi)
    (hT : ∀ r ∈ Ioc ((n₀ : ℝ) / 100) ((m : ℝ) / 100), lo ≤ G.target i r ∧ G.target i r ≤ hi)
    {t : ℝ} (ht : t ∈ Icc ((n₀ : ℝ) / 100) ((m : ℝ) / 100)) :
    G.x t i ≤ hi + max (G.x ((n₀ : ℝ) / 100) i - hi) 0 * Real.exp (-100 * (t - (n₀ : ℝ) / 100)) + zAct ∧
    lo - max (lo - G.x ((n₀ : ℝ) / 100) i) 0 * Real.exp (-100 * (t - (n₀ : ℝ) / 100)) - zAct ≤ G.x t i := by
  have h := activity_cells G i (physical_constants G hdata).1 hnm hlo hlh (by norm_num : (0 : ℝ) ≤ 5 / 10 ^ 8)
    hT (fun k hk hkm r hr ↦ hcell k (by omega) r hr i) ht
  have hz : 6 * (5 / 10 ^ 8 : ℝ) ≤ zAct := by norm_num [zAct]
  constructor <;> linarith [h.1, h.2]

include hdata hstart hcell in
/-- Activities and traces stay below `.9 + z` through the horizon. -/
theorem form_caps {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (140183 / 10)) (i : Fin 6) :
    G.x t i ≤ 9 / 10 + zAct ∧ G.r t i () ≤ 9 / 10 + zAct := by
  have hx (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (140183 / 10)) (k : Fin 6) : G.x s k ≤ 9 / 10 + zAct := by
    have h := act_band G hdata hcell (n₀ := 0) (m := cellCount) (Nat.zero_le _) le_rfl k
      (lo := 0) (hi := 9 / 10) le_rfl (by norm_num)
      (fun r _ ↦ ⟨(target_cap G hdata k r).1, (target_cap G hdata k r).2.le⟩)
      (t := s) ⟨by simpa using hs.1, by unfold cellCount; push_cast; linarith [hs.2]⟩
    have h0 : G.x ((0 : ℕ) / 100 : ℝ) k = 0 := by simpa using start_activity G hstart k
    rw [h0] at h
    have : max (0 - 9 / 10 : ℝ) 0 = 0 := by norm_num
    rw [this] at h
    linarith [h.1]
  refine ⟨hx t ht i, ?_⟩
  exact G.trace_le ht.1 le_rfl (fun j l ↦ by
      cases l; rw [show mindTrace (G.state 0) j () = G.r 0 j () from rfl, start_trace G hstart j]
      have := zAct_pos; linarith)
    (fun s hs ↦ hx s ⟨hs.1, hs.2.trans ht.2⟩) i ()

include hdata hstart hcell htube in
/-- With no primary delivery, every value stays within `2·10⁻⁴` through the horizon. -/
theorem form_values {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (140183 / 10))
    (hu : ∀ r ∈ Ioc 0 t, ∀ b, G.input r (port b) = 0) :
    ∀ i b, |G.v t i b ()| ≤ 2 / 10 ^ 4 := by
  have hcaps r (hr : r ∈ Icc (0 : ℝ) t) := form_caps G hdata hstart hcell ⟨hr.1, hr.2.trans ht.2⟩
  have hz : zAct ≤ 1 / 1000 := by norm_num [zAct]
  have hd r (hr : r ∈ Ioc 0 t) a :
      |assembledDrift G.data (G.input r) (G.pulse r) (G.state r) (valueRow a)| ≤
        0 + (6 / 100000) * ‖fun k : ValueRows ↦ G.state r (valueRow k)‖ := by
    rw [hdata]
    exact value_drift_bound (G.state r) (G.input r) (G.pulse r) (G.realPath r).property
      (fun i ↦ by have := (hcaps r ⟨hr.1.le, hr.2⟩ i).1; change G.x r i ≤ _; linarith)
      (fun i ↦ by have := (hcaps r ⟨hr.1.le, hr.2⟩ i).2; change G.r r i () ≤ _; linarith)
      (hu r hr) a
  have hexp : Real.exp ((6 / 100000) * t) ≤ 4 := by
    have he := Real.exp_le_exp.mpr (show (6 / 100000) * t ≤ (1 : ℝ) by nlinarith [ht.2])
    have he1 : Real.exp (1 : ℝ) ≤ 4 := by linarith [Real.exp_one_lt_d9]
    exact he.trans he1
  intro i k
  have hh := G.nonfloor_linear_from valueRow (fun _ ↦ rfl) le_rfl ht.1
    (W := 0) (b := 1 / 20000) (F := 0) (c := 6 / 100000)
    le_rfl (by norm_num) le_rfl (by norm_num)
    (fun a ↦ by
      change |G.v 0 a.1 a.2.1 ()| ≤ 0
      rw [start_value G hstart]
      norm_num)
    (fun r hr a ↦ by
      have h1 : |G.driver r.toNNReal (valueRow a)| ≤ 1 / 20000 := htube r ⟨hr.1, hr.2.trans ht.2⟩ (.inr a)
      rw [Real.toNNReal_zero, G.driver_zero, Pi.zero_apply, sub_zero]
      exact h1) hd (i, k, ())
  change |G.v t i k ()| ≤ _ at hh
  simp only [zero_add, sub_zero, zero_mul, zero_div, add_zero] at hh
  have h1 := mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 1 / 20000)
  linarith

/-- The drive with small values: the received input plus the focus term, within `5·10⁻⁶`. -/
theorem drive_close {u q : ℝ} (hu : 0 ≤ u) (hq : q ∈ ({0, 1} : Set ℝ)) (v : A617PaperConsumers.Formation.Values)
    (hv : ∀ b, |v b ()| ≤ 2 / 10 ^ 4) :
    u + q / 100 ≤ A617PaperConsumers.Formation.drive u q v ∧
      A617PaperConsumers.Formation.drive u q v ≤ u + q / 100 + 5 / 10 ^ 6 := by
  have h := A617PaperConsumers.Formation.drive_small_values (ε := 2 / 10 ^ 4) (by norm_num) hu hq v hv
  constructor
  · exact h.1
  · linarith [h.2]

theorem drive_zero_zero (v : A617PaperConsumers.Formation.Values) :
    A617PaperConsumers.Formation.drive 0 0 v = 0 := by
  simp [A617PaperConsumers.Formation.drive, Saturation.ratio]

end
end MindFormal.A705SupportPrograms.Shared
