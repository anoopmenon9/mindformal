import MindFormal.Run.A910SearchReturns.CuePhases
import MindFormal.Run.A910SearchReturns.ShiftedCorridor
set_option linter.style.header false
set_option linter.style.longLine false

/-! The 11.7 seed run on the cue family's instance. The thought (content 1)
is never presented; the cue (content 0) is presented at 1 before 200, the
world is blank until 218, and the cue alone is presented after. The thought's
own activity innovation follows the drive (3/4)·min(t,200) within b; every
other innovation stays within b of zero. The global box on [0,H], H ≤ 224: links
within 1/200 and activity at most 9/10, closed by one bootstrap, so no
focus occurs and q = 0. -/

namespace MindFormal.A910SearchReturns
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot
open scoped NNReal

/-- The seed world: the cue alone before 200 and from 218, nothing between. -/
def seedSched (t : ℝ) (i : Fin 2) : ℝ :=
  if t < 200 then (if i = 0 then 1 else 0) else if t < 218 then 0 else (if i = 0 then 1 else 0)

theorem seedSched_bounds (t : ℝ) (k : Fin 2) : 0 ≤ seedSched t k ∧ seedSched t k ≤ 1 := by
  unfold seedSched
  split_ifs <;> norm_num

theorem seedSched_one (t : ℝ) : seedSched t 1 = 0 := by
  unfold seedSched; split_ifs <;> simp_all

/-- The drive carried by the thought's own activity innovation. -/
def seedK (t : ℝ) (c : CoordinateIndex (Fin 2) 1 Unit Unit) : ℝ :=
  if c = .inr (.inl 1) then 3 / 4 * min t 200 else 0

/-- The drive rate: 3/4 up to 200, nothing after. -/
def seedRate (s : ℝ) : ℝ := if s ≤ 200 then 3 / 4 else 0

theorem seedRate_nonneg (s : ℝ) : 0 ≤ seedRate s := by unfold seedRate; split_ifs <;> norm_num

theorem seedRate_le (s : ℝ) : seedRate s ≤ 3 / 4 := by unfold seedRate; split_ifs <;> norm_num

theorem seedRate_integrable (a c : ℝ) : IntervalIntegrable seedRate volume a c := by
  have hm : Measurable seedRate := Measurable.ite measurableSet_Iic measurable_const measurable_const
  refine (intervalIntegrable_const (c := (3 / 4 : ℝ))).mono_fun hm.aestronglyMeasurable
    (ae_of_all _ fun s ↦ ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg (seedRate_nonneg s)]
  exact (seedRate_le s).trans (le_abs_self _)

theorem seedRate_integral {s : ℝ} (hs : 0 ≤ s) :
    ∫ u in (0 : ℝ)..s, seedRate u = 3 / 4 * min s 200 := by
  rcases le_total s 200 with h | h
  · rw [min_eq_left h, intervalIntegral.integral_congr (g := fun _ ↦ (3 / 4 : ℝ)) (fun u hu ↦ by
      rw [uIcc_of_le hs] at hu
      simp [seedRate, hu.2.trans h])]
    simp; ring
  · rw [min_eq_right h, ← intervalIntegral.integral_add_adjacent_intervals
      (seedRate_integrable 0 200) (seedRate_integrable 200 s)]
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (3 / 4 : ℝ)) (fun u hu ↦ by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 200)] at hu
      simp [seedRate, hu.2])]
    rw [intervalIntegral.integral_congr_Ioo_of_le h (g := fun _ ↦ (0 : ℝ)) (fun u hu ↦ by
      simp [seedRate, not_le.mpr hu.1])]
    simp; norm_num

structure SeedSetup (G : PhysicalGlobalData 2 1 Unit Unit) : Prop where
  data : G.data = cueData
  input : ∀ t, 0 ≤ t → G.input t = seedSched t
  reads : G.reads = cueReads
  start : G.state 0 = 0

/-- Every original innovation within b of its drive through H. -/
def SeedNoise (G : PhysicalGlobalData 2 1 Unit Unit) (H b : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) H, ∀ c, |G.driver t.toNNReal c - seedK t c| ≤ b

/-- The drive added to content i's target: the seed rate for the thought, none for the cue. -/
def seedAdd (i : Fin 2) (s : ℝ) : ℝ := if i = 1 then seedRate s else 0

theorem seedAdd_nonneg (i : Fin 2) (s : ℝ) : 0 ≤ seedAdd i s := by
  unfold seedAdd
  split_ifs
  · exact seedRate_nonneg s
  · exact le_rfl

theorem seedAdd_le (i : Fin 2) (s : ℝ) : seedAdd i s ≤ 3 / 4 := by
  unfold seedAdd
  split_ifs
  · exact seedRate_le s
  · norm_num

theorem seedAdd_integrable (i : Fin 2) (a c : ℝ) : IntervalIntegrable (seedAdd i) volume a c := by
  unfold seedAdd
  split_ifs
  · exact seedRate_integrable a c
  · exact intervalIntegrable_const

/-- The convolution of content i's actual target plus its drive, from the empty start. -/
def seedM (G : PhysicalGlobalData 2 1 Unit Unit) (i : Fin 2) (t : ℝ) : ℝ :=
  expConv 1 0 (fun s ↦ G.target i s + seedAdd i s) t

variable {G : PhysicalGlobalData 2 1 Unit Unit} {H b : ℝ}

theorem seed_b_nonneg (hn : SeedNoise G H b) (hH : 0 ≤ H) : 0 ≤ b :=
  (abs_nonneg _).trans (hn 0 ⟨le_rfl, hH⟩ (.inr (.inl 0)))

theorem seed_tgt_le_one (S : SeedSetup G) (i : Fin 2) (s : ℝ) : G.target i s ≤ 1 := by
  have := (G.target_bounds i s).2
  have hg : G.data.activity.g = 1 / 20000 := by rw [S.data]; rfl
  rw [hg] at this; linarith

/-- Activity within 2b of the convolution of its target plus its drive. -/
theorem SeedSetup.near (S : SeedSetup G) (hn : SeedNoise G H b) (i : Fin 2) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) H) : |mindActivity (G.state t) i - seedM G i t| ≤ 2 * b := by
  have hν : G.data.activity.ν = 1 := by rw [S.data]; rfl
  have h := activity_near_shifted G i (t1 := H) (ϖ := b) (seedAdd i) (seedAdd_nonneg i)
    (fun c _ ↦ seedAdd_integrable i 0 c) (fun s hs ↦ by
      have hk := hn s hs (.inr (.inl i))
      rw [hν, one_mul]
      fin_cases i
      · have h0 : ∫ u in (0 : ℝ)..s, seedAdd 0 u = 0 := by simp [seedAdd]
        simpa [h0, seedK] using hk
      · have h1 : ∫ u in (0 : ℝ)..s, seedAdd 1 u = 3 / 4 * min s 200 := by
          simp only [seedAdd, ite_true]; exact seedRate_integral hs.1
        simpa [h1, seedK] using hk) t ht
  rw [hν, S.start] at h
  simpa [seedM, mindActivity] using h

theorem SeedSetup.trace (S : SeedSetup G) (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    mindTrace (G.state t) i () = expConv 1 0 (fun s ↦ mindActivity (G.state s) i) t := by
  rw [A595Carried.actual_trace_convolution G i () ht, expConv_eq]
  have hr : G.data.rate () = 1 := by rw [S.data]; rfl
  rw [hr, S.start]
  simp [mindTrace]

theorem SeedSetup.link (S : SeedSetup G) (i j : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    mindRelation (G.state t) i j =
      (∫ s in (0 : ℝ)..t, assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)))
        + G.driver t.toNNReal (.inl (i, j)) := by
  have h := physicalGlobal_increment G (.inl (i, j)) rfl le_rfl ht
  have h0 : G.state 0 (.inl (i, j)) = 0 := by rw [S.start]; rfl
  rw [h0] at h
  have hz : G.driver (0 : ℝ).toNNReal (.inl (i, j)) = 0 := by
    rw [Real.toNNReal_zero, G.driver_zero]; rfl
  rw [hz] at h
  change G.state t (.inl (i, j)) = _
  linarith

/-- The transformed input of content k at time s, with q = 0. -/
def seedJ (G : PhysicalGlobalData 2 1 Unit Unit) (s : ℝ) (k : Fin 2) : ℝ :=
  max (seedSched s k + cuePred (G.state s) k) 0

theorem seedJ_nonneg (s : ℝ) (k : Fin 2) : 0 ≤ seedJ G s k := le_max_right _ _

/-- The target through the transformed inputs, once q = 0 at s. -/
theorem SeedSetup.target_J (S : SeedSetup G) (i : Fin 2) {s : ℝ} (hs : 0 ≤ s)
    (hq : G.pulse s = 0) :
    G.target i s = max (seedJ G s i / (1 + seedJ G s 0 + seedJ G s 1) - 1 / 20000) 0 := by
  unfold PhysicalGlobalData.target
  rw [S.data, S.input s hs, cue_target_eq, hq]
  simp [cue_inputs, seedJ]

theorem seed_J_bounds {s w : ℝ}
    (hW : ∀ i j, |mindRelation (G.state s) i j| ≤ w)
    (hx : ∀ j, 0 ≤ mindActivity (G.state s) j) (k : Fin 2) :
    seedSched s k - w * (mindActivity (G.state s) 0 + mindActivity (G.state s) 1) ≤ seedJ G s k ∧
      seedJ G s k ≤ seedSched s k +
        w * (mindActivity (G.state s) 0 + mindActivity (G.state s) 1) := by
  have hp := abs_le.mp (pred_abs_le (hW k) hx)
  have hu := (seedSched_bounds s k).1
  unfold seedJ
  constructor
  · exact (by linarith : seedSched s k - w * _ ≤ seedSched s k + cuePred (G.state s) k).trans
      (le_max_left _ _)
  · apply max_le (by linarith)
    have : 0 ≤ w * (mindActivity (G.state s) 0 + mindActivity (G.state s) 1) := by
      have := abs_nonneg (cuePred (G.state s) k); linarith
    linarith

/-- With activity at most 9/10 on [0,H] no focus occurs: q = 0 there. -/
theorem SeedSetup.pulse_zero (S : SeedSetup G) (H : ℝ≥0)
    (hx : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, mindActivity (G.state t) i ≤ 9 / 10) :
    ∀ t ∈ Icc (0 : ℝ) H, G.pulse t = 0 := by
  apply A641Awareness.pulse_zero_of_attention_quiet G H
  intro t ht i
  rw [S.reads]
  exact lt_of_le_of_lt (hx t ht i) (by norm_num [cueReads])

/-- Targets on a stretch where q = 0 and the links stay within 1/200, activity at most 9/10:
the cue's at most 51/100 and the thought's at most 1/100. -/
theorem SeedSetup.target_small (S : SeedSetup G) {s : ℝ} (hs : 0 ≤ s) (hq : G.pulse s = 0)
    (hW : ∀ i j, |mindRelation (G.state s) i j| ≤ 1 / 200)
    (hx : ∀ i, mindActivity (G.state s) i ≤ 9 / 10) :
    G.target 0 s ≤ 51 / 100 ∧ G.target 1 s ≤ 1 / 100 := by
  have hx0 (j : Fin 2) : 0 ≤ mindActivity (G.state s) j := (G.realPath s).property.1 j
  have hJ := seed_J_bounds hW hx0
  have hsum : mindActivity (G.state s) 0 + mindActivity (G.state s) 1 ≤ 9 / 5 := by
    linarith [hx 0, hx 1]
  have hsum0 : 0 ≤ mindActivity (G.state s) 0 + mindActivity (G.state s) 1 := by
    linarith [hx0 0, hx0 1]
  have hu0 := seedSched_bounds s 0
  have hJ0 : seedJ G s 0 ≤ 101 / 100 := by have := (hJ 0).2; nlinarith
  have hJ1 : seedJ G s 1 ≤ 1 / 100 := by
    have := (hJ 1).2; rw [seedSched_one] at this; nlinarith
  rw [S.target_J 0 hs hq, S.target_J 1 hs hq]
  constructor
  · apply max_le _ (by norm_num)
    have h0 := seedJ_nonneg (G := G) s 0
    have h1 := seedJ_nonneg (G := G) s 1
    have hd : seedJ G s 0 / (1 + seedJ G s 0 + seedJ G s 1) ≤ 51 / 100 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  · exact (tgt_le_own (by norm_num) (seedJ_nonneg s 1) (seedJ_nonneg s 0) (seedJ_nonneg s 1)).trans
      hJ1

end
end MindFormal.A910SearchReturns
