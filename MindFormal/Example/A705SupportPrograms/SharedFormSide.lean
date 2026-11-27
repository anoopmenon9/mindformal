import MindFormal.Example.A705SupportPrograms.SharedFormDecay

set_option linter.style.header false
set_option linter.style.longLine false

/-! The side contents stay silent through any prefix on which their receiving rows stay under
`.01` and their activities under `.001`: no focus pulse, zero targets, activities and traces
within the reflected error `z`. Also the `A`/`B` drive at a given input. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable (G : PhysicalGlobalData 6 2 Unit Unit)
  (hdata : G.data = canonicalPresenceData (mind amplitude).drift)
  (hreads : G.reads = (mind amplitude).reads)
  (hstart : G.state 0 = (A617PaperConsumers.Formation.start : PhysicalState 6 2 Unit Unit).val)
  (hcell : ∀ k < cellCount, ∀ r ∈ Icc ((k : ℝ) / 100) ((k + 1 : ℝ) / 100), ∀ i : Fin 6,
    |G.driver r.toNNReal (actRow i) - G.driver ((k : ℝ) / 100).toNNReal (actRow i)| ≤ 5 / 10 ^ 8)
  (htube : ∀ r ∈ Icc (0 : ℝ) (140183 / 10), ∀ d : RelVal, |G.driver r.toNNReal (relValRow d)| ≤ 1 / 20000)
  (hside : ∀ s ∈ Icc (0 : ℝ) (140183 / 10), ∀ i : Fin 6, 2 ≤ i.val → G.input s i = 0)

theorem ports_side (b : Fin 2) : 2 ≤ (A617PaperConsumers.Formation.port b).val := by
  simp [A617PaperConsumers.Formation.port]; omega

include hdata hstart hcell htube hside in
theorem values_small {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (140183 / 10)) : ∀ i b, |G.v t i b ()| ≤ 2 / 10 ^ 4 :=
  form_values G hdata hstart hcell htube ht
    (fun q hq b ↦ hside q ⟨hq.1.le, hq.2.trans ht.2⟩ _ (ports_side b))

include hdata hstart hcell htube hside in
/-- The `A`/`B` drive at input `u`. -/
theorem ab_drive {r u : ℝ} (hr : r ∈ Icc (0 : ℝ) (140183 / 10)) (i : Fin 6) (hu : G.input r i = u) (hu0 : 0 ≤ u) :
    u ≤ A617PaperConsumers.Formation.drive (G.input r i) (G.pulse r i) (G.v r i) ∧
      A617PaperConsumers.Formation.drive (G.input r i) (G.pulse r i) (G.v r i) ≤ u + 1 / 100 + 5 / 10 ^ 6 := by
  rw [hu]
  have hD := drive_close (u := u) (q := G.pulse r i) hu0 (G.pulse_mem r i) (G.v r i)
    (values_small G hdata hstart hcell htube hside hr i)
  have hq : 0 ≤ G.pulse r i ∧ G.pulse r i ≤ 1 := by
    rcases G.pulse_mem r i with he | he <;> (rw [he]; norm_num)
  constructor <;> linarith [hD.1, hD.2, hq.1, hq.2]

include hdata hreads hstart hcell hside in
/-- Silence of the side contents through a prefix. -/
theorem side_silent {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (140183 / 10))
    (hrow : ∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → ∀ k, G.W r i k ≤ 1 / 100)
    (hq : ∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.x r i ≤ 1 / 1000) :
    (∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.pulse r i = 0) ∧
    (∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.target i r = 0) ∧
    (∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.x r i ≤ zAct ∧ G.r r i () ≤ zAct) := by
  have hrH (r : ℝ) (hr : r ∈ Icc 0 t) : r ∈ Icc (0 : ℝ) (140183 / 10) := ⟨hr.1, hr.2.trans ht.2⟩
  have hz := zAct_pos
  have hpulse : ∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.pulse r i = 0 := fun r hr i hi ↦
    side_pulse_zero G hreads ht.1 (fun s hs k hk ↦ lt_of_le_of_lt (hq s hs k hk) (by norm_num)) hr i hi
  have hx0 r (k : Fin 6) : 0 ≤ G.x r k := (G.realPath r).property.1 k
  have hxle r (hr : r ∈ Icc 0 t) (k : Fin 6) : G.x r k ≤ 1 := by
    have := (form_caps G hdata hstart hcell (hrH r hr) k).1; norm_num [zAct] at this ⊢; linarith
  have hsideJ : ∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.J r i ≤ 7 / 100 := by
    intro r hr i hi
    rw [form_raw G hdata, hside r (hrH r hr) i hi, hpulse r hr i hi, drive_zero_zero, sum_six]
    have hterm (k : Fin 6) : G.W r i k * G.x r k ≤ 1 / 100 := by
      by_cases hw : G.W r i k ≤ 0
      · exact (mul_nonpos_of_nonpos_of_nonneg hw (hx0 r k)).trans (by norm_num)
      · push Not at hw
        nlinarith [hrow r hr i hi k, hxle r hr k]
    have := (form_caps G hdata hstart hcell (hrH r hr) i).2
    apply max_le _ (by norm_num)
    norm_num [zAct] at this
    linarith [hterm 0, hterm 1, hterm 2, hterm 3, hterm 4, hterm 5]
  have hpool r : 1 ≤ pool 1 (G.J r) := by
    rw [A617PaperConsumers.pool_six]
    have h (k : Fin 6) : 0 ≤ G.J r k := G.data.transform.nonneg _
    linarith [h 0, h 1, h 2, h 3, h 4, h 5]
  have hJ0 r (k : Fin 6) : 0 ≤ G.J r k := G.data.transform.nonneg _
  have hsideT : ∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.target i r = 0 := by
    intro r hr i hi
    rw [form_target G hdata]
    apply le_antisymm _ (le_max_right _ _)
    apply (A617PaperConsumers.full_target_le (G.J r) (by norm_num) (hJ0 r) le_rfl i).mpr
    have := hsideJ r hr i hi
    have := hpool r
    nlinarith
  refine ⟨hpulse, hsideT, fun r hr i hi ↦ ?_⟩
  have hxs : ∀ s ∈ Icc 0 r, G.x s i ≤ zAct := by
    intro s hs
    have h := (act_band_at G hdata hcell 0 (t := s) (by norm_num; exact hs.1) (hs.2.trans (hrH r hr).2) i
      (lo := 0) (hi := 0) le_rfl le_rfl (fun q hq ↦ by
        have hq0 : (0 : ℝ) ≤ q := by have := hq.1.le; simpa using this
        rw [hsideT q ⟨hq0, hq.2.trans hs.2 |>.trans hr.2⟩ i hi]; exact ⟨le_rfl, le_rfl⟩)).1
    simp only [Nat.cast_zero, zero_div] at h
    rw [start_activity G hstart i] at h
    simpa using h
  refine ⟨hxs r ⟨hr.1, le_rfl⟩, ?_⟩
  exact A617PaperConsumers.single_trace_cap G i () le_rfl hr.1
    (by rw [show mindTrace (G.state 0) i () = G.r 0 i () from rfl, start_trace G hstart i]; exact hz.le)
    (fun s hs ↦ hxs s hs)

end
end MindFormal.A705SupportPrograms.Shared
