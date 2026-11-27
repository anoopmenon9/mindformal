import MindFormal.Example.A705SupportPrograms.SharedFormWeakEnd

set_option linter.style.header false
set_option linter.style.longLine false

/-! The weak pairing's signed writers on each `A`/`B` relation: the error writer's integral over
`[10502, 14000]` exceeds `.0034`, the binding writer's integral over `[5000, 14000]` is below
`-.911`. -/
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
  (hin : ∀ s ∈ Icc (0 : ℝ) 4000, G.input s 0 = 100 ∧ G.input s 1 = 100)
  (hq0 : ∀ s ∈ Ioo 4000 5000, G.input s 0 = 0 ∧ G.input s 1 = 0)
  (hw : ∀ s ∈ Icc (5000 : ℝ) 14000, G.input s 0 = 1 / 2 ∧ G.input s 1 = 1 / 2)

set_option maxHeartbeats 2000000 in
-- The contraction bands expand the forcing and retention products.
include hdata hreads hstart hcell htube hside hin hq0 hw in
/-- The weak pairing's late phase: the block below `.4897` from 10500 and below `.285` at 14000,
activities in `[.1099, .2601]` from 10501, traces in `[.1, .261]` from 10502. -/
theorem weak_late :
    (∀ i j : Fin 6, i.val < 2 → j.val < 2 → ∀ s ∈ Icc (10500 : ℝ) 14000, G.W s i j ≤ 4897 / 10000) ∧
    (∀ s ∈ Icc (10501 : ℝ) 14000, ∀ k : Fin 6, k.val < 2 → 1099 / 10000 ≤ G.x s k ∧ G.x s k ≤ 2601 / 10000) ∧
    (∀ s ∈ Icc (10502 : ℝ) 14000, ∀ k : Fin 6, k.val < 2 → 1 / 10 ≤ G.r s k () ∧ G.r s k () ≤ 261 / 1000) ∧
    (∀ i j : Fin 6, i.val < 2 → j.val < 2 → G.W 14000 i j ≤ 285 / 1000) := by
  have R := weak_box G hdata hreads hstart hcell htube hside hin hq0 hw
  have ht : (14000 : ℝ) ∈ Icc (5000 : ℝ) 14000 := ⟨by norm_num, le_rfl⟩
  have RQ := rehearsed_quiet G hdata hreads hstart hcell htube hside hin hq0
  have hz : zAct ≤ 52 / 10 ^ 8 := by norm_num [zAct]
  have hz0 := zAct_pos
  have hrate : G.data.rate () = 10 := (physical_constants G hdata).2.2.2.1
  have hβ : (0 : ℝ) ≤ G.data.β := by rw [(physical_constants G hdata).2.2.2.2]; norm_num
  have hgain (s : ℝ) : 0 ≤ G.gain s := by rw [gain_const G hdata]; norm_num
  have hx (s : ℝ) (k : Fin 6) : 0 ≤ G.x s k := (G.realPath s).property.1 k
  have hr (s : ℝ) (k : Fin 6) : 0 ≤ G.r s k () := (G.realPath s).property.2 k ()
  have hf (s : ℝ) (hs : s ∈ Ioc 5000 14000) := weak_facts G hdata hreads hstart hcell htube hside hin hq0 hw ht R hs
  have hfl (s : ℝ) (hs : s ∈ Icc 5002 14000) (k : Fin 6) (hk : k.val < 2) :=
    weak_floor G hdata hreads hstart hcell htube hside hin hq0 hw ht R hs k hk
  have hrc (s : ℝ) (hs : s ∈ Icc 4000 14000) (k : Fin 6) (hk : k.val < 2) :=
    weak_traces G hdata hreads hstart hcell htube hside hin hq0 R hs k hk
  have he10 := exp_neg_ten
  have he3 := exp_neg_three
  -- the first contraction, from 5003
  have band1 (i' j' : Fin 6) (hi' : i'.val < 2) (hj' : j'.val < 2) (s : ℝ) (hs : s ∈ Icc (10500 : ℝ) 14000) :
      G.W s i' j' ≤ 4897 / 10000 := by
    have hW3 := (weak_block G hdata hreads hstart hcell htube hside hin hq0 hw (t := 5003) ⟨by norm_num, by norm_num⟩
      (R.restrict (by norm_num)) i' j' hi' hj').2
    have hb := A617PaperConsumers.receiving_band G i' j' (a := 5003) (t := s - 5003) (lo := 0) (hi := 44 / 100)
      (b := 1 / 10000) (by norm_num) (by linarith [hs.1]) hβ (fun q _ ↦ hgain q)
      (fun q hq ↦ relation_increment G htube (by norm_num) hq.1 (by linarith [hq.2, hs.2]) i' j')
      (fun q hq ↦ by
        rw [form_loss G hdata, form_forcing G hdata, mul_zero]
        have hq' : q ∈ Ioc 5000 14000 := ⟨by linarith [hq.1], by linarith [hq.2, hs.2]⟩
        have hE := ((hf q hq').1 i' hi').1
        have hS := R.sum q ⟨hq'.1.le, hq'.2⟩
        have hfq := hfl q ⟨by linarith [hq.1], hq'.2⟩ i' hi'
        apply mul_nonneg (mul_nonneg (by norm_num) _) (hr q j')
        nlinarith [hx q 0, hx q 1])
      (fun q hq ↦ by
        rw [form_loss G hdata, form_forcing G hdata]
        have hq' : q ∈ Ioc 5000 14000 := ⟨by linarith [hq.1], by linarith [hq.2, hs.2]⟩
        have hE := ((hf q hq').1 i' hi').2
        have hfq := hfl q ⟨by linarith [hq.1], hq'.2⟩ i' hi'
        have hrq := hrc q ⟨by linarith [hq.1], hq'.2⟩ j' hj'
        have p1 := mul_le_mul_of_nonneg_right (show (1 / 100) * actualError G i' q + (99 / 100) * G.x q i' ≤
          (1 / 100) * (5102 / 10000) + (99 / 100) * G.x q i' by linarith) (hr q j')
        have p2 := mul_le_mul_of_nonneg_left hrq (show 0 ≤ (1 / 100) * (5102 / 10000) + (99 / 100) * G.x q i' by
          linarith [hx q i'])
        nlinarith)
    simp only at hb
    rw [show (5003 : ℝ) + (s - 5003) = s by ring] at hb
    have hR := A617PaperConsumers.retention_le_exp (μ := fun q ↦ ProjectedHistory.loss G i' (5003 + q)) (t := s - 5003)
      (c := (1 / 100) * ((99 / 100) * (719 / 10000))) (by linarith [hs.1])
      (loss_integrable_shift G i' (by norm_num) (by linarith [hs.1]))
      (fun q hq ↦ by
        rw [form_loss G hdata]
        have := hfl (5003 + q) ⟨by linarith [hq.1], by linarith [hq.2, hs.2]⟩ i' hi'
        nlinarith)
    have hE3 : Real.exp (-((1 / 100) * ((99 / 100) * (719 / 10000))) * (s - 5003)) ≤ 498 / 10000 :=
      (Real.exp_le_exp.mpr (by nlinarith [hs.1])).trans he3
    have hR0 : 0 ≤ doseRetention (fun q ↦ ProjectedHistory.loss G i' (5003 + q)) (s - 5003) := (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_right (show G.W 5003 i' j' - 44 / 100 ≤ 14323 / 10000 - 44 / 100 by linarith) hR0,
      hR.trans hE3]
  -- late facts and activity/trace bands
  have hlate (s : ℝ) (hs : s ∈ Icc (10500 : ℝ) 14000) :=
    weak_late_facts G hdata hreads hstart hcell htube hside hin hq0 hw R ⟨by linarith [hs.1], hs.2⟩
      (fun i' k hi' hk ↦ band1 i' k hi' hk s hs)
  have h105 : ((1050000 : ℕ) : ℝ) / 100 = 10500 := by norm_num
  have hxl (s : ℝ) (hs : s ∈ Icc (10501 : ℝ) 14000) (k : Fin 6) (hk : k.val < 2) :
      1099 / 10000 ≤ G.x s k ∧ G.x s k ≤ 2601 / 10000 := by
    have h := act_band_at G hdata hcell 1050000 (t := s) (by rw [h105]; linarith [hs.1]) (by linarith [hs.2]) k
      (lo := 11 / 100) (hi := 26 / 100) (by norm_num) (by norm_num)
      (fun q hq ↦ by rw [h105] at hq; exact (hlate q ⟨hq.1.le, hq.2.trans hs.2⟩).2 k hk)
    rw [h105] at h
    have he : Real.exp (-100 * (s - 10500)) ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith [hs.1])
    have hx105 := R.act 10500 ⟨by norm_num, by norm_num⟩ k hk
    have hm1 : max (G.x 10500 k - 26 / 100) 0 ≤ 38 / 100 := max_le (by linarith) (by norm_num)
    have hm2 : max (11 / 100 - G.x 10500 k) 0 ≤ 11 / 100 := max_le (by linarith [hx 10500 k]) (by norm_num)
    have hp := Real.exp_pos (-100 * (s - 10500))
    constructor
    · nlinarith [mul_le_mul hm2 (he.trans he10) hp.le (by norm_num), le_max_right (11 / 100 - G.x 10500 k) 0]
    · nlinarith [mul_le_mul hm1 (he.trans he10) hp.le (by norm_num), le_max_right (G.x 10500 k - 26 / 100) 0]
  have hrl (s : ℝ) (hs : s ∈ Icc (10502 : ℝ) 14000) (k : Fin 6) (hk : k.val < 2) :
      1 / 10 ≤ G.r s k () ∧ G.r s k () ≤ 261 / 1000 := by
    have h := A695LogicPaper.TC7.native_trace_from_bounds G k () (a := 10501) (t := s - 10501) (by norm_num)
      (by linarith [hs.1]) (by rw [hrate]; norm_num) (fun q hq ↦ hxl q ⟨hq.1, by linarith [hq.2, hs.2]⟩ k hk)
    rw [hrate, show (10501 : ℝ) + (s - 10501) = s by ring] at h
    have he : Real.exp (-10 * (s - 10501)) ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith [hs.1])
    have hr1 := hr 10501 k
    have hr2 := hrc 10501 ⟨by norm_num, by norm_num⟩ k hk
    have hp := Real.exp_pos (-10 * (s - 10501))
    change _ ≤ G.r s k () ∧ G.r s k () ≤ _ at h
    change 0 ≤ mindTrace (G.state 10501) k () at hr1
    change mindTrace (G.state 10501) k () ≤ _ at hr2
    constructor
    · nlinarith [mul_nonneg hr1 hp.le, mul_le_mul_of_nonneg_left (he.trans he10) (show (0 : ℝ) ≤ 1099 / 10000 by norm_num)]
    · nlinarith [mul_le_mul (show mindTrace (G.state 10501) k () - 2601 / 10000 ≤ 4101 / 10000 by linarith)
        (he.trans he10) hp.le (by norm_num)]
  -- the second contraction, from 10502
  have hW14 (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) : G.W 14000 i j ≤ 285 / 1000 := by
    have hW2 := band1 i j hi hj 10502 ⟨by norm_num, by norm_num⟩
    have hb := A617PaperConsumers.receiving_band G i j (a := 10502) (t := 3498) (lo := 0) (hi := 274 / 1000)
      (b := 1 / 10000) (by norm_num) (by norm_num) hβ (fun q _ ↦ hgain q)
      (fun q hq ↦ relation_increment G htube (by norm_num) hq.1 (by linarith [hq.2]) i j)
      (fun q hq ↦ by
        rw [form_loss G hdata, form_forcing G hdata, mul_zero]
        have hE := (hlate q ⟨by linarith [hq.1], by linarith [hq.2]⟩).1 i hi
        apply mul_nonneg (mul_nonneg (by norm_num) _) (hr q j)
        nlinarith [hx q i])
      (fun q hq ↦ by
        rw [form_loss G hdata, form_forcing G hdata]
        have hq' : q ∈ Ioc 5000 14000 := ⟨by linarith [hq.1], by linarith [hq.2]⟩
        have hE := ((hf q hq').1 i hi).2
        have hxq := hxl q ⟨by linarith [hq.1], by linarith [hq.2]⟩ i hi
        have hrq := hrl q ⟨hq.1, by linarith [hq.2]⟩ j hj
        have p1 := mul_le_mul_of_nonneg_right (show (1 / 100) * actualError G i q + (99 / 100) * G.x q i ≤
          (1 / 100) * (5102 / 10000) + (99 / 100) * G.x q i by linarith) (hr q j)
        have p2 := mul_le_mul_of_nonneg_left hrq.2 (show 0 ≤ (1 / 100) * (5102 / 10000) + (99 / 100) * G.x q i by
          linarith [hx q i])
        nlinarith)
    simp only at hb
    rw [show (10502 : ℝ) + 3498 = 14000 by norm_num] at hb
    have hR := A617PaperConsumers.retention_le_exp (μ := fun q ↦ ProjectedHistory.loss G i (10502 + q)) (t := 3498)
      (c := (1 / 100) * ((99 / 100) * (1099 / 10000))) (by norm_num)
      (loss_integrable_shift G i (by norm_num) (by norm_num))
      (fun q hq ↦ by
        rw [form_loss G hdata]
        have := (hxl (10502 + q) ⟨by linarith [hq.1], by linarith [hq.2]⟩ i hi).1
        nlinarith)
    have hE3 : Real.exp (-((1 / 100) * ((99 / 100) * (1099 / 10000))) * 3498) ≤ 498 / 10000 :=
      (Real.exp_le_exp.mpr (by norm_num)).trans he3
    have hR0 : 0 ≤ doseRetention (fun q ↦ ProjectedHistory.loss G i (10502 + q)) 3498 := (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_right (show G.W 10502 i j - 274 / 1000 ≤ 4897 / 10000 - 274 / 1000 by linarith) hR0,
      hR.trans hE3]
  exact ⟨band1, hxl, hrl, hW14⟩

set_option maxHeartbeats 2000000 in
-- The contraction bands expand the forcing and retention products.
include hdata hreads hstart hcell htube hside hin hq0 hw in
/-- The weak pairing's two signed writer integrals on each `A`/`B` relation. -/
theorem weak_signed (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :
    (34 / 10000 : ℝ) < (∫ s in (10502 : ℝ)..14000, errorWriter G i j s) ∧
      (∫ s in (5000 : ℝ)..14000, bindingWriter G i j s) < -(911 / 1000 : ℝ) := by
  have R := weak_box G hdata hreads hstart hcell htube hside hin hq0 hw
  have ht : (14000 : ℝ) ∈ Icc (5000 : ℝ) 14000 := ⟨by norm_num, le_rfl⟩
  have RQ := rehearsed_quiet G hdata hreads hstart hcell htube hside hin hq0
  have hz : zAct ≤ 52 / 10 ^ 8 := by norm_num [zAct]
  have hz0 := zAct_pos
  have hrate : G.data.rate () = 10 := (physical_constants G hdata).2.2.2.1
  have hβ : (0 : ℝ) ≤ G.data.β := by rw [(physical_constants G hdata).2.2.2.2]; norm_num
  have hgain (s : ℝ) : 0 ≤ G.gain s := by rw [gain_const G hdata]; norm_num
  have hx (s : ℝ) (k : Fin 6) : 0 ≤ G.x s k := (G.realPath s).property.1 k
  have hr (s : ℝ) (k : Fin 6) : 0 ≤ G.r s k () := (G.realPath s).property.2 k ()
  have hf (s : ℝ) (hs : s ∈ Ioc 5000 14000) := weak_facts G hdata hreads hstart hcell htube hside hin hq0 hw ht R hs
  have hfl (s : ℝ) (hs : s ∈ Icc 5002 14000) (k : Fin 6) (hk : k.val < 2) :=
    weak_floor G hdata hreads hstart hcell htube hside hin hq0 hw ht R hs k hk
  have hrc (s : ℝ) (hs : s ∈ Icc 4000 14000) (k : Fin 6) (hk : k.val < 2) :=
    weak_traces G hdata hreads hstart hcell htube hside hin hq0 R hs k hk
  have he10 := exp_neg_ten
  have he3 := exp_neg_three
  obtain ⟨band1, hxl, hrl, hW14'⟩ := weak_late G hdata hreads hstart hcell htube hside hin hq0 hw
  have hW14 := hW14' i j hi hj
  have hlate (s : ℝ) (hs : s ∈ Icc (10500 : ℝ) 14000) :=
    weak_late_facts G hdata hreads hstart hcell htube hside hin hq0 hw R ⟨by linarith [hs.1], hs.2⟩
      (fun i' k hi' hk ↦ band1 i' k hi' hk s hs)
  -- the error writer's terminal integral
  have hint (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) := writers_integrable G hdata i j ha hab
  constructor
  · have hm := intervalIntegral.integral_mono_on (show (10502 : ℝ) ≤ 14000 by norm_num)
      (intervalIntegrable_const (c := (1 / 100) * ((1 / 100) * (1 / 10) * (2056 / 10000))))
      (hint 10502 14000 (by norm_num) (by norm_num)).1
      (fun s hs ↦ by
        unfold errorWriter
        rw [gain_const G hdata]
        have hE := (hlate s ⟨by linarith [hs.1], hs.2⟩).1 i hi
        have hrs := (hrl s hs j hj).1
        have := mul_le_mul hrs hE (by norm_num) (hr s j)
        nlinarith)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  · -- the binding writer's integral over the weak pairing
    have hinc := physicalGlobal_increment G (.inl (i, j)) rfl (t0 := 5000) (t := 14000) (by norm_num) (by norm_num)
    change G.W 14000 i j - G.W 5000 i j = _ + _ at hinc
    have hsplit : (∫ s in (5000 : ℝ)..14000, assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j))) =
        (∫ s in (5000 : ℝ)..14000, errorWriter G i j s) + ∫ s in (5000 : ℝ)..14000, bindingWriter G i j s := by
      rw [← intervalIntegral.integral_add (hint 5000 14000 (by norm_num) (by norm_num)).1
        (hint 5000 14000 (by norm_num) (by norm_num)).2]
      exact intervalIntegral.integral_congr (fun s _ ↦ writer_split G hdata i j s)
    rw [hsplit] at hinc
    have herr := intervalIntegral.integral_mono_on_of_le_Ioo (show (5000 : ℝ) ≤ 14000 by norm_num)
      (intervalIntegrable_const (c := -(15234 / 10 ^ 9))) (hint 5000 14000 (by norm_num) (by norm_num)).1
      (fun s hs ↦ by
        unfold errorWriter
        rw [gain_const G hdata]
        have hs' : s ∈ Ioc 5000 14000 := ⟨hs.1, hs.2.le⟩
        have hE := ((hf s hs').1 i hi).1
        have hS := R.sum s ⟨hs.1.le, hs.2.le⟩
        have hrs := hrc s ⟨by linarith [hs.1], hs.2.le⟩ j hj
        have p1 := mul_le_mul_of_nonneg_left (show -(37146 / 100000) ≤ actualError G i s by nlinarith [hx s 0, hx s 1]) (hr s j)
        have p2 := mul_le_mul_of_nonneg_right hrs (show (0 : ℝ) ≤ 37146 / 100000 by norm_num)
        nlinarith)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at herr
    have hW5 := (quiet_block G hdata hreads hstart hcell htube hside hin (e := 5000) (by norm_num) hq0
      ⟨by norm_num, le_rfl⟩ RQ i j hi hj).1
    have hxi := relation_increment G htube (a := 5000) (s := 14000) (by norm_num) (by norm_num) (by norm_num) i j
    have hxi' := (abs_le.mp hxi).1
    linarith

end
end MindFormal.A705SupportPrograms.Shared
