import MindFormal.Run.A908NativePairs.PersistData
import MindFormal.Run.A908NativePairs.Calendar
import MindFormal.Tools.A908NativePairs.StepConvolution
import MindFormal.Run.A908NativePairs.NativeWindow
import MindFormal.Tools.CompanionNoisePilot.Bootstrap
set_option linter.style.header false

/-! 05.20's shared witness family on actual native runs, from the start
with activities and traces 6/5 and 3/10, no links, and values v₀, v₁;
Y=O=x+v, awareness 1/50, attention and action bars 1/10, ρ=θ=1, zero
world input, every original innovation below 1/100000 through D=2.
Links stay within 1/1000 and values within 1/1000 of their starts;
activities obey the full-target convolution bounds. A label that
qualifies and strictly out-scores every qualified rival throughout is
selected at every release; the alternating start is selected first by
content 0 and at the release ρ=1 by content 1. -/

namespace MindFormal.A908NativePairs
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot
open scoped NNReal

/-- Y=O=x+v, awareness 1/50, attention and action bars 1/10. -/
def persReads : PhysicalNativeReads 2 1 Unit where
  attention := ⟨fun z ↦ z.val.1 + z.val.2 0 (), by fun_prop⟩
  output := ⟨fun z ↦ z.val.1 + z.val.2 0 (), by fun_prop⟩
  outputs _ := true
  awarenessBar := 1 / 50
  attentionBar := 1 / 10
  actionBar := 1 / 10

/-- The shared preparation: activities and traces 6/5 and 3/10, no links,
values v₀ and v₁. -/
def persStart (v₀ v₁ : ℝ) : RespState := fun c ↦ match c with
  | .inl _ => 0
  | .inr (.inl a) => if a = 0 then 6 / 5 else 3 / 10
  | .inr (.inr (.inl (a, _, _))) => if a = 0 then v₀ else v₁
  | .inr (.inr (.inr (a, _))) => if a = 0 then 6 / 5 else 3 / 10

theorem persStart_physical (v₀ v₁ : ℝ) : PhysicalMindState (persStart v₀ v₁) := by
  constructor
  · intro i; fin_cases i <;> norm_num [persStart, mindActivity]
  · intro i l; fin_cases i <;> norm_num [persStart, mindTrace]

@[simp] theorem persStart_x (v₀ v₁ : ℝ) (a : Fin 2) :
    mindActivity (persStart v₀ v₁) a = if a = 0 then 6 / 5 else 3 / 10 := rfl
@[simp] theorem persStart_v (v₀ v₁ : ℝ) (a : Fin 2) :
    mindValue (persStart v₀ v₁) a 0 () = if a = 0 then v₀ else v₁ := rfl

/-- One actual run of the shared family from the start (v₀, v₁). -/
structure PersSetup (G : PhysicalGlobalData 2 1 Unit Unit) (v₀ v₁ : ℝ) : Prop where
  data : G.data = persData
  input : ∀ t, G.input t = 0
  reads : G.reads = persReads
  focus_pause : G.pause true = 1
  action_pause : G.pause false = 1
  start : G.state 0 = persStart v₀ v₁
  v₀_le : |v₀| ≤ 3
  v₁_le : |v₁| ≤ 3

/-- Every original innovation below 1/100000 through D=2. -/
def PersNoise (G : PhysicalGlobalData 2 1 Unit Unit) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 2, ∀ c, |G.driver t.toNNReal c| ≤ 1 / 100000

variable {G : PhysicalGlobalData 2 1 Unit Unit} {v₀ v₁ : ℝ}

theorem PersSetup.guard (S : PersSetup G v₀ v₁) (t : ℝ) (i : Fin 2) :
    G.reads.guards true (G.realPath t) i = min (mindActivity (G.state t) i - 1 / 50)
      (mindActivity (G.state t) i + mindValue (G.state t) i 0 () - 1 / 10) := by
  rw [S.reads]; rfl

theorem PersSetup.score (S : PersSetup G v₀ v₁) (t : ℝ) (i : Fin 2) :
    G.reads.scores true (G.realPath t) i =
      mindActivity (G.state t) i + mindValue (G.state t) i 0 () := by
  rw [S.reads]; rfl

theorem PersSetup.target (S : PersSetup G v₀ v₁) (i : Fin 2) (s : ℝ) :
    G.target i s = normalizedTarget persData.activity.σ persData.activity.g
      (assembledInputs persData 0 (G.pulse s) (G.state s)) i := by
  unfold PhysicalGlobalData.target; rw [S.data, S.input s]

theorem PersSetup.conv (S : PersSetup G v₀ v₁) (i : Fin 2) (t : ℝ) :
    G.targetConv i t = expConv 1 (mindActivity (persStart v₀ v₁) i) (G.target i) t := by
  unfold PhysicalGlobalData.targetConv; rw [S.data, S.start]; rfl

theorem pers_x0 (v₀ v₁ : ℝ) (i : Fin 2) :
    3 / 10 ≤ mindActivity (persStart v₀ v₁) i ∧ mindActivity (persStart v₀ v₁) i ≤ 6 / 5 := by
  fin_cases i <;> norm_num [persStart, mindActivity]

/-- Global facts on [0,2]: the box, the convolution bracket and the decay floor. -/
theorem PersSetup.global (S : PersSetup G v₀ v₁) (hn : PersNoise G) :
    ∀ t ∈ Icc (0 : ℝ) 2, PersBox (G.state t) (persStart v₀ v₁) ∧
      ∀ i, |mindActivity (G.state t) i - G.targetConv i t| ≤ 2 * (1 / 100000) ∧
        mindActivity (persStart v₀ v₁) i * Real.exp (-t) - 2 * (1 / 100000) ≤
          mindActivity (G.state t) i := by
  have hnear (i : Fin 2) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
      |mindActivity (G.state t) i - G.targetConv i t| ≤ 2 * (1 / 100000) :=
    G.activity_near_targetConv i (t1 := 2) (fun s hs ↦ hn s hs _) t ht
  have hxup (i : Fin 2) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) : mindActivity (G.state t) i
      ≤ 13 / 10 := by
    have h1 := G.targetConv_le i ht.1
    rw [S.start] at h1
    have hg : 1 - G.data.activity.g = 9 / 10 := by rw [S.data]; norm_num [persData, pilotActivity]
    rw [hg] at h1
    have h2 := (pers_x0 v₀ v₁ i).2
    have := abs_le.mp (hnear i t ht)
    have : max (mindActivity (persStart v₀ v₁) i) (9 / 10) ≤ 6 / 5 := max_le h2 (by norm_num)
    linarith
  have hxlo (i : Fin 2) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
      mindActivity (persStart v₀ v₁) i * Real.exp (-t) - 2 * (1 / 100000) ≤
        mindActivity (G.state t) i := by
    have hm := expConv_mono (ν := 1) (x₀ := mindActivity (persStart v₀ v₁) i)
      (x₀' := mindActivity (persStart v₀ v₁) i) (T := fun _ ↦ 0) (T' := G.target i) one_pos ht.1
      le_rfl intervalIntegrable_const (G.target_integrable i ht.1)
      (fun w _ ↦ (G.target_bounds i w).1)
    rw [expConv_eq] at hm
    simp only [mul_zero, intervalIntegral.integral_zero, add_zero, neg_mul, one_mul] at hm
    rw [← S.conv] at hm
    have := abs_le.mp (hnear i t ht)
    linarith
  have hr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) (i : Fin 2) :
      0 ≤ mindTrace (G.state t) i () ∧ mindTrace (G.state t) i () ≤ 13 / 10 := by
    refine ⟨(G.realPath t).property.2 i (), G.trace_le ht.1 le_rfl ?_ ?_ i ()⟩
    · intro a l; rw [S.start]; cases l; fin_cases a <;> norm_num [persStart, mindTrace]
    · intro s hs a; exact hxup a s ⟨hs.1, hs.2.trans ht.2⟩
  -- the bootstrap for links and values
  set f : ℝ → ℝ := fun t ↦ max (max |mindRelation (G.state t) 0 0| |mindRelation (G.state t) 0 1|)
    (max (max |mindRelation (G.state t) 1 0| |mindRelation (G.state t) 1 1|)
      (max |mindValue (G.state t) 0 0 () - v₀| |mindValue (G.state t) 1 0 () - v₁|)) with hf
  have hfc : Continuous f := by
    have hc (c : RespIndex) : Continuous fun t ↦ G.state t c :=
      (continuous_apply c).comp G.state.continuous
    simp only [hf, mindRelation, mindValue]
    fun_prop
  have hbox_of (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) (hft : f t ≤ 1 / 1000) :
      PersBox (G.state t) (persStart v₀ v₁) := by
    simp only [hf, max_le_iff] at hft
    refine ⟨?_, ?_, fun a ↦ ⟨(G.realPath t).property.1 a, hxup a t ht⟩, hr t ht, ?_⟩
    · intro a b; fin_cases a <;> fin_cases b
      exacts [hft.1.1, hft.1.2, hft.2.1.1, hft.2.1.2]
    · intro a; fin_cases a
      · simpa using hft.2.2.1
      · simpa using hft.2.2.2
    · intro a; fin_cases a
      · simpa using S.v₀_le
      · simpa using S.v₁_le
  have improve : ∀ t ∈ Icc (0 : ℝ) 2, (∀ s ∈ Icc 0 t, f s ≤ 1 / 1000) → f t ≤ 7 / 10000 := by
    intro t ht hprev
    have hB (s : ℝ) (hs : s ∈ Ioo 0 t) : PersBox (G.state s) (persStart v₀ v₁) :=
      hbox_of s ⟨hs.1.le, hs.2.le.trans ht.2⟩ (hprev s ⟨hs.1.le, hs.2.le⟩)
    have hdr (s : ℝ) (hs : s ∈ Ioo 0 t) := pers_box_drift (hB s hs) (q := G.pulse s)
      (fun a ↦ G.pulse_mem s a)
    have hW (a b : Fin 2) : |mindRelation (G.state t) a b| ≤ 7 / 10000 := by
      have h := G.coord_bound (.inl (a, b)) rfl ht.1 (K := 1 / 5000)
        (fun s hs ↦ by rw [S.data, S.input s]; exact (hdr s hs).1 a b)
      rw [S.start] at h
      have hn' := hn t ht (.inl (a, b))
      simp only [persStart, sub_zero] at h
      simp only [mindRelation]
      linarith [ht.2]
    have hv (a : Fin 2) : |mindValue (G.state t) a 0 () - mindValue (persStart v₀ v₁) a 0 ()| ≤
        7 / 10000 := by
      have h := G.coord_bound (.inr (.inr (.inl (a, 0, ())))) rfl ht.1 (K := 1 / 3000)
        (fun s hs ↦ by rw [S.data, S.input s]; exact (hdr s hs).2 a)
      rw [S.start] at h
      have hn' := hn t ht (.inr (.inr (.inl (a, 0, ()))))
      simp only [mindValue]
      linarith [ht.2]
    have hv0 := hv 0; have hv1 := hv 1
    simp only [persStart_v] at hv0 hv1
    simp only [hf, max_le_iff]
    refine ⟨⟨hW 0 0, hW 0 1⟩, ⟨hW 1 0, hW 1 1⟩, ?_, ?_⟩
    · simpa using hv0
    · simpa using hv1
  have hf0 : f 0 = 0 := by
    simp only [hf, S.start]
    simp [persStart, mindRelation, mindValue]
  have hlt := strict_bootstrap f hfc.continuousOn (by rw [hf0]; norm_num)
    (fun t ht hprev ↦ (improve t ht hprev).trans_lt (by norm_num))
  intro t ht
  refine ⟨hbox_of t ht ((improve t ht (fun s hs ↦ (hlt s ⟨hs.1, hs.2.trans ht.2⟩).le)).trans
    (by norm_num)), fun i ↦ ⟨hnear i t ht, hxlo i t ht⟩⟩

/-- A single dominant winner w over [0,2]: it qualifies throughout and
strictly out-scores the rival whenever the rival qualifies. Then IV selects
w at every release kρ ≤ 2, its pulse is one and the rival's zero on [0,2],
and both activities at D=2 obey the full-target convolution bounds. -/
theorem PersSetup.single (S : PersSetup G v₀ v₁) (hn : PersNoise G) (w j : Fin 2) (hwj : w ≠ j)
    (hqx : 1 / 50 ≤ mindActivity (persStart v₀ v₁) w * Real.exp (-2) - 2 * (1 / 100000))
    (hqy : 1 / 10 ≤ mindActivity (persStart v₀ v₁) w * Real.exp (-2) - 2 * (1 / 100000) +
      mindValue (persStart v₀ v₁) w 0 () - 1 / 1000)
    (hdom : 13 / 10 + mindValue (persStart v₀ v₁) j 0 () + 1 / 1000 < 1 / 10 ∨
      13 / 10 + mindValue (persStart v₀ v₁) j 0 () + 1 / 1000 <
        mindActivity (persStart v₀ v₁) w * Real.exp (-2) - 2 * (1 / 100000) +
          mindValue (persStart v₀ v₁) w 0 () - 1 / 1000) :
    (∀ k : ℕ, (k : ℝ) ≤ 2 → ((G.native 2 true).search k).event = some ((k : ℝ), w)) ∧
    (∀ t ∈ Icc (0 : ℝ) 2, G.pulse t w = 1 ∧ G.pulse t j = 0) ∧
    Real.exp (-2) * mindActivity (persStart v₀ v₁) w +
        ((1 / 2 + persSal (mindValue (persStart v₀ v₁) w 0 ()) - 1 / 100) /
          (1 + (1 / 2 + persSal (mindValue (persStart v₀ v₁) w 0 ()) - 1 / 100) + 3 / 1000) -
            1 / 10) * (1 - Real.exp (-2)) - 2 * (1 / 100000) ≤ mindActivity (G.state 2) w ∧
    mindActivity (G.state 2) w ≤ Real.exp (-2) * mindActivity (persStart v₀ v₁) w +
        ((1 / 2 + persSal (mindValue (persStart v₀ v₁) w 0 ()) + 1 / 100) /
          (1 + (1 / 2 + persSal (mindValue (persStart v₀ v₁) w 0 ()) + 1 / 100)) - 1 / 10) *
            (1 - Real.exp (-2)) + 2 * (1 / 100000) ∧
    |mindActivity (G.state 2) j - Real.exp (-2) * mindActivity (persStart v₀ v₁) j| ≤
      2 * (1 / 100000) := by
  have hg := S.global hn
  have hjw : ∀ k : Fin 2, k ≠ w → k = j := by
    intro k hk; fin_cases k <;> fin_cases w <;> fin_cases j <;> simp_all
  have hq : ∀ t ∈ Icc (0 : ℝ) 2, 0 ≤ G.reads.guards true (G.realPath t) w := by
    intro t ht
    rw [S.guard]
    obtain ⟨B, hx⟩ := hg t ht
    have hxl := (hx w).2
    have he : Real.exp (-2) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith [ht.2])
    have hx0 := (pers_x0 v₀ v₁ w).1
    have hmul := mul_le_mul_of_nonneg_left he (by linarith : (0 : ℝ)
        ≤ mindActivity (persStart v₀ v₁) w)
    have hv := abs_le.mp (B.v w)
    apply le_min <;> linarith
  have hd : ∀ t ∈ Icc (0 : ℝ) 2, ∀ k, k ≠ w → 0 ≤ G.reads.guards true (G.realPath t) k →
      G.reads.scores true (G.realPath t) k < G.reads.scores true (G.realPath t) w := by
    intro t ht k hk hkq
    have hkj := hjw k hk; subst hkj
    rw [S.guard] at hkq
    rw [S.score, S.score]
    obtain ⟨B, hx⟩ := hg t ht
    have hxl := (hx w).2
    have he : Real.exp (-2) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith [ht.2])
    have hx0 := (pers_x0 v₀ v₁ w).1
    have hmul := mul_le_mul_of_nonneg_left he (by linarith : (0 : ℝ)
        ≤ mindActivity (persStart v₀ v₁) w)
    have hvw := abs_le.mp (B.v w)
    have hvk := abs_le.mp (B.v k)
    have hxk := (B.x k).2
    have hk2 := min_le_right _ _ |>.trans' hkq
    rcases hdom with h | h <;> linarith
  have hcal := dominant_calendar_prefix (G.native 2 true) le_rfl w hq hd
  have hpulse (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) : G.pulse t w = 1 ∧ G.pulse t j = 0 := by
    have h := dominant_calendar_pulse (G.native 2 true) le_rfl w hq hd ht
    rw [physicalGlobal_native_focus_field G 2 t ht w, physicalGlobal_native_focus_field G 2 t ht j]
    exact ⟨h.1, h.2 j hwj.symm⟩
  refine ⟨fun k hk ↦ by simpa [S.focus_pause] using hcal k (by rw [S.focus_pause]; simpa using hk),
    hpulse, ?_⟩
  have h2 : (2 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  have hnw := ((hg 2 h2).2 w).1
  have hnj := ((hg 2 h2).2 j).1
  have hTw : ∀ s ∈ Ioo (0 : ℝ) 2,
      (1 / 2 + persSal (mindValue (persStart v₀ v₁) w 0 ()) - 1 / 100) /
        (1 + (1 / 2 + persSal (mindValue (persStart v₀ v₁) w 0 ()) - 1 / 100) + 3 / 1000) -
          1 / 10 ≤ G.target w s ∧
      G.target w s ≤ (1 / 2 + persSal (mindValue (persStart v₀ v₁) w 0 ()) + 1 / 100) /
          (1 + (1 / 2 + persSal (mindValue (persStart v₀ v₁) w 0 ()) + 1 / 100)) - 1 / 10 := by
    intro s hs
    rw [S.target]
    exact pers_target_on (hg s ⟨hs.1.le, hs.2.le⟩).1 hwj (hpulse s ⟨hs.1.le, hs.2.le⟩).1
      (hpulse s ⟨hs.1.le, hs.2.le⟩).2
  have hTj : ∀ s ∈ Ioo (0 : ℝ) 2, (0 : ℝ) ≤ G.target j s ∧ G.target j s ≤ 0 := by
    intro s hs
    rw [S.target, pers_target_off (hg s ⟨hs.1.le, hs.2.le⟩).1 (hpulse s ⟨hs.1.le, hs.2.le⟩).2]
    exact ⟨le_rfl, le_rfl⟩
  have cw := expConv_two_phase (x₀ := mindActivity (persStart v₀ v₁) w) (t₁ := 2) (t := 2)
    (L₂ := 0) (U₂ := 0) (by norm_num) le_rfl (G.target_integrable w (by norm_num)) hTw
    (fun s hs ↦ absurd hs (by simp))
  have cj := expConv_two_phase (x₀ := mindActivity (persStart v₀ v₁) j) (t₁ := 2) (t := 2)
    (L₂ := 0) (U₂ := 0) (by norm_num) le_rfl (G.target_integrable j (by norm_num)) hTj
    (fun s hs ↦ absurd hs (by simp))
  rw [← S.conv] at cw cj
  simp only [sub_self, neg_zero, Real.exp_zero, mul_zero, add_zero, zero_mul] at cw cj
  have aw := abs_le.mp hnw
  have aj := abs_le.mp hnj
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_le]; constructor <;> linarith

end
end MindFormal.A908NativePairs
