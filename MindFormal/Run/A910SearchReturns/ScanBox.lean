import MindFormal.Run.A910SearchReturns.ScanData
import MindFormal.Run.A910SearchReturns.CueBox
set_option linter.style.header false
set_option linter.style.longLine false

/-! The scan family's box on [0,780] with every innovation within b ≤ 10⁻⁸:
activity in [0,1) so no focus occurs (q = 0), traces in [0,1], and every
link within 1/1000 (a bootstrap on the full II writer). Targets on the
four-content pool through the transformed inputs. -/

namespace MindFormal.A910SearchReturns
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot
open scoped NNReal

/-- The prediction Σ_j W_ij x_j. -/
def scanPred (s : ScanState) (i : Fin 4) : ℝ := ∑ j, mindRelation s i j * mindActivity s j

/-- The total activity. -/
def scanTot (s : ScanState) : ℝ := ∑ j, mindActivity s j

theorem scan_inputs (u q : Fin 4 → ℝ) (s : ScanState) (i : Fin 4) :
    assembledInputs scanData u q s i = max (u i + q i + scanPred s i) 0 := by
  simp [assembledInputs, rawInput, scanData, pilotTransform, scanPred]

theorem scan_link_drift (u q : Fin 4 → ℝ) (s : ScanState) (i j : Fin 4) :
    assembledDrift scanData u q s (.inl (i, j)) = 1 / 1000000 *
      (1 / 2 * mindTrace s j () * (u i + q i - scanPred s i) +
        1 / 2 * mindActivity s i * (mindTrace s j () - mindRelation s i j)) := by
  simp only [assembledDrift, Sum.elim_inl, scanPred]
  simp only [scanData]
  ring

theorem scan_target_eq (J : Fin 4 → ℝ) (i : Fin 4) :
    normalizedTarget scanData.activity.σ scanData.activity.g J i =
      max (J i / (1 + ∑ k, J k) - 1 / 500000) 0 := by
  simp [normalizedTarget, pool, scanData, pilotActivity]

/-- Lower target bound on the four-content pool. -/
theorem tgt4_lower {J : Fin 4 → ℝ} {i : Fin 4} {a S g : ℝ} (ha : 0 ≤ a) (hi : a ≤ J i)
    (h0 : ∀ k, 0 ≤ J k) (hS : ∑ k, J k ≤ S) :
    a / (1 + S) - g ≤ max (J i / (1 + ∑ k, J k) - g) 0 := by
  have hsum : 0 ≤ ∑ k, J k := Finset.sum_nonneg fun k _ ↦ h0 k
  have hP : 0 < 1 + ∑ k, J k := by linarith
  have hS' : 0 < 1 + S := by linarith
  have hd : a / (1 + S) ≤ J i / (1 + ∑ k, J k) := by
    rw [div_le_div_iff₀ hS' hP]; nlinarith
  exact (sub_le_sub_right hd g).trans (le_max_left _ _)

/-- The target is at most the own transformed input. -/
theorem tgt4_le_own {J : Fin 4 → ℝ} {i : Fin 4} {g : ℝ} (hg : 0 ≤ g) (h0 : ∀ k, 0 ≤ J k) :
    max (J i / (1 + ∑ k, J k) - g) 0 ≤ J i := by
  have hsum : 0 ≤ ∑ k, J k := Finset.sum_nonneg fun k _ ↦ h0 k
  have hd : J i / (1 + ∑ k, J k) ≤ J i := div_le_self (h0 i) (by linarith)
  exact max_le (by linarith) (h0 i)

/-- The target vanishes when the own transformed input is below g. -/
theorem tgt4_zero {J : Fin 4 → ℝ} {i : Fin 4} {g : ℝ} (h0 : ∀ k, 0 ≤ J k) (hi : J i < g) :
    max (J i / (1 + ∑ k, J k) - g) 0 = 0 := by
  have hsum : 0 ≤ ∑ k, J k := Finset.sum_nonneg fun k _ ↦ h0 k
  have hd : J i / (1 + ∑ k, J k) ≤ J i := div_le_self (h0 i) (by linarith)
  exact max_eq_right (by linarith)

/-- Upper target bound: J_i ≤ U and Σ J ≥ L ≥ 0. -/
theorem tgt4_upper {J : Fin 4 → ℝ} {i : Fin 4} {U L g : ℝ} (h0 : ∀ k, 0 ≤ J k) (hi : J i ≤ U)
    (hL0 : 0 ≤ L) (hL : L ≤ ∑ k, J k) :
    max (J i / (1 + ∑ k, J k) - g) 0 ≤ max (U / (1 + L) - g) 0 := by
  have hP : 0 < 1 + ∑ k, J k := by linarith
  have hd : J i / (1 + ∑ k, J k) ≤ U / (1 + L) := by
    rw [div_le_div_iff₀ hP (by linarith)]; nlinarith [h0 i]
  exact max_le_max (sub_le_sub_right hd g) le_rfl

theorem scanPred_abs_le {s : ScanState} {i : Fin 4} {w : ℝ}
    (hW : ∀ j, |mindRelation s i j| ≤ w) (hx : ∀ j, 0 ≤ mindActivity s j) :
    |scanPred s i| ≤ w * scanTot s := by
  unfold scanPred scanTot
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hx j)]
  exact mul_le_mul_of_nonneg_right (hW j) (hx j)

/-- The transformed input of content k at time s, with q = 0. -/
def scanJ (G : PhysicalGlobalData 4 1 Unit Unit) (s : ℝ) (k : Fin 4) : ℝ :=
  max (G.input s k + scanPred (G.state s) k) 0

theorem scanJ_nonneg {G : PhysicalGlobalData 4 1 Unit Unit} (s : ℝ) (k : Fin 4) :
    0 ≤ scanJ G s k := le_max_right _ _

/-- The convolution of content i's actual target from the empty start. -/
def scanM (G : PhysicalGlobalData 4 1 Unit Unit) (i : Fin 4) (t : ℝ) : ℝ :=
  expConv 1 0 (G.target i) t

variable {G : PhysicalGlobalData 4 1 Unit Unit} {n K : ℕ} {b : ℝ}

theorem scan_b_nonneg (hn : ScanNoise G b) : 0 ≤ b :=
  (abs_nonneg _).trans (hn 0 ⟨le_rfl, by norm_num⟩ (.inr (.inl 0)))

theorem scan_tgt_nonneg (i : Fin 4) (s : ℝ) : 0 ≤ G.target i s := (G.target_bounds i s).1

theorem scan_M_nonneg (i : Fin 4) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ scanM G i t :=
  (expConv_bounds (M := 1) one_pos ht le_rfl (G.target_integrable i ht)
    (fun w _ ↦ scan_tgt_nonneg i w) (fun w _ ↦ by
      have := (G.target_bounds i w).2
      have hg := G.data.activity.g_pos
      linarith)).1

theorem scan_M_zero (i : Fin 4) : scanM G i 0 = 0 := expConv_zero 1 0 _

variable (S : ScanSetup G n K)
include S

theorem ScanSetup.input (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 780) :
    G.input t = scanRead n K t (actionPast t (nativeActionHistory (G.native 780 false))) := by
  rw [physicalGlobal_input_eq G 780 t (by simpa using ht)]
  change G.read (max t 0) (actionPast (max t 0) ((G.toFinite 780).coupledHistory false).val) = _
  have h780 : ((780 : ℝ≥0) : ℝ) = 780 := by norm_num
  rw [max_eq_left ht.1, A595Carried.finite_history_native, S.read _ _ ht.1, h780]

theorem ScanSetup.g : G.data.activity.g = 1 / 500000 := by rw [S.data]; rfl

theorem ScanSetup.conv (i : Fin 4) (t : ℝ) : G.targetConv i t = scanM G i t := by
  unfold PhysicalGlobalData.targetConv scanM
  rw [show G.data.activity.ν = 1 by rw [S.data]; rfl, S.start]; rfl

theorem ScanSetup.tgt_le_one (i : Fin 4) (s : ℝ) : G.target i s ≤ 1 := by
  have := (G.target_bounds i s).2
  rw [S.g] at this; linarith

theorem ScanSetup.trace (i : Fin 4) {t : ℝ} (ht : 0 ≤ t) :
    mindTrace (G.state t) i () = expConv 1 0 (fun s ↦ mindActivity (G.state s) i) t := by
  rw [A595Carried.actual_trace_convolution G i () ht, expConv_eq]
  have hr : G.data.rate () = 1 := by rw [S.data]; rfl
  rw [hr, S.start]
  simp [mindTrace]

theorem ScanSetup.link (i j : Fin 4) {t : ℝ} (ht : 0 ≤ t) :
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

theorem ScanSetup.input_bounds (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 780) (k : Fin 4) :
    0 ≤ G.input s k ∧ G.input s k ≤ 1 := by
  rw [S.input s hs]; exact scanRead_bounds n K s _ k

variable (hn : ScanNoise G b) (hb : b ≤ 1 / 10 ^ 8)
include hn hb

omit hb in
theorem ScanSetup.near (i : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 780) :
    |mindActivity (G.state t) i - scanM G i t| ≤ 2 * b := by
  have h := G.activity_near_targetConv i (t1 := 780) (fun s hs ↦ hn s hs _) t ht
  rwa [S.conv] at h

theorem ScanSetup.activity_box :
    ∀ t ∈ Icc (0 : ℝ) 780, ∀ i, 0 ≤ mindActivity (G.state t) i ∧
      mindActivity (G.state t) i < 1 := by
  intro t ht i
  refine ⟨(G.realPath t).property.1 i, ?_⟩
  have hnear := abs_le.mp (S.near hn i ht)
  have hle := G.targetConv_le i ht.1
  rw [S.start, S.g, S.conv] at hle
  have hm : max (mindActivity (0 : ScanState) i) (1 - 1 / 500000) = 1 - 1 / 500000 :=
    max_eq_right (by simp [mindActivity]; norm_num)
  rw [hm] at hle
  linarith

theorem ScanSetup.pulse0 : ∀ t ∈ Icc (0 : ℝ) 780, G.pulse t = 0 := by
  apply A641Awareness.pulse_zero_of_attention_quiet G 780
  intro t ht i
  rw [S.reads]
  exact (S.activity_box hn hb t (by simpa using ht) i).2

theorem ScanSetup.trace_box :
    ∀ t ∈ Icc (0 : ℝ) 780, ∀ i, 0 ≤ mindTrace (G.state t) i () ∧
      mindTrace (G.state t) i () ≤ 1 := by
  intro t ht i
  rw [S.trace i ht.1]
  have hc : Continuous (fun s ↦ mindActivity (G.state s) i) :=
    (continuous_apply _).comp G.state.continuous
  have h := expConv_bounds (ν := 1) (x₀ := 0) (M := 1) one_pos ht.1 le_rfl
    (hc.intervalIntegrable _ _) (fun w hw ↦ (S.activity_box hn hb w
      ⟨hw.1, hw.2.trans ht.2⟩ i).1)
    (fun w hw ↦ (S.activity_box hn hb w ⟨hw.1, hw.2.trans ht.2⟩ i).2.le)
  exact ⟨h.1, h.2.trans (max_le (by norm_num) le_rfl)⟩

theorem ScanSetup.target_J (i : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 780) :
    G.target i s = max (scanJ G s i / (1 + ∑ k, scanJ G s k) - 1 / 500000) 0 := by
  unfold PhysicalGlobalData.target
  rw [S.data, scan_target_eq, S.pulse0 hn hb s hs]
  simp [scan_inputs, scanJ]

theorem ScanSetup.drift_eq (i j : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 780) :
    assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) = 1 / 1000000 *
      (1 / 2 * mindTrace (G.state s) j () * (G.input s i - scanPred (G.state s) i) +
        1 / 2 * mindActivity (G.state s) i *
          (mindTrace (G.state s) j () - mindRelation (G.state s) i j)) := by
  rw [S.data, S.pulse0 hn hb s hs, scan_link_drift]
  simp

/-- Every link stays within 1/1000 on [0,780]. -/
theorem ScanSetup.link_box :
    ∀ t ∈ Icc (0 : ℝ) 780, ∀ i j, |mindRelation (G.state t) i j| < 1 / 1000 := by
  have hb0 := scan_b_nonneg hn
  let f : ℝ → ℝ := fun t ↦ ∑ i, ∑ j, |mindRelation (G.state t) i j|
  have hf : Continuous f := by
    have hc (i j : Fin 4) : Continuous (fun t ↦ mindRelation (G.state t) i j) :=
      (continuous_apply _).comp G.state.continuous
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ (hc i j).abs
  have hcomp (t : ℝ) (i j : Fin 4) : |mindRelation (G.state t) i j| ≤ f t := by
    have h1 : |mindRelation (G.state t) i j| ≤ ∑ j', |mindRelation (G.state t) i j'| :=
      Finset.single_le_sum (f := fun j' ↦ |mindRelation (G.state t) i j'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j', |mindRelation (G.state t) i j'| ≤ f t :=
      Finset.single_le_sum (f := fun i' ↦ ∑ j', |mindRelation (G.state t) i' j'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith
  have h0 : f 0 < 16 / 1000 := by
    have : f 0 = 0 := by
      simp only [f, S.start]
      simp [mindRelation]
    rw [this]; norm_num
  have key : ∀ t ∈ Icc (0 : ℝ) 780, (∀ s ∈ Icc (0 : ℝ) t, f s ≤ 16 / 1000) →
      ∀ i j, |mindRelation (G.state t) i j| ≤ 82 / 100000 := by
    intro t ht hprev i j
    rw [S.link i j ht.1]
    have hdrift : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖assembledDrift G.data (G.input s) (G.pulse s)
        (G.state s) (.inl (i, j))‖ ≤ 1 / 1000000 * (1.04 : ℝ) := by
      intro s hs
      rw [uIoc_of_le ht.1] at hs
      have hs' : s ∈ Icc (0 : ℝ) 780 := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hW (a c : Fin 4) : |mindRelation (G.state s) a c| ≤ 16 / 1000 :=
        (hcomp s a c).trans (hprev s ⟨hs.1.le, hs.2⟩)
      have hx := S.activity_box hn hb s hs'
      have hr := S.trace_box hn hb s hs'
      rw [S.drift_eq hn hb i j hs']
      have hp := abs_le.mp (scanPred_abs_le (hW i) (fun c ↦ (hx c).1))
      have htot : scanTot (G.state s) ≤ 4 := by
        unfold scanTot
        calc _ ≤ ∑ _c : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun c _ ↦ (hx c).2.le
          _ = 4 := by simp
      have htot0 : 0 ≤ scanTot (G.state s) := Finset.sum_nonneg fun c _ ↦ (hx c).1
      have hu := S.input_bounds s hs' i
      have hxi := hx i
      have hrj := hr j
      have hWij := abs_le.mp (hW i j)
      have e1 : |G.input s i - scanPred (G.state s) i| ≤ 1 + 64 / 1000 := by
        rw [abs_le]; constructor <;> nlinarith
      have e2 : |mindTrace (G.state s) j () - mindRelation (G.state s) i j| ≤ 1 + 16 / 1000 := by
        rw [abs_le]; constructor <;> linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000000)]
      have t1 : |1 / 2 * mindTrace (G.state s) j () * (G.input s i - scanPred (G.state s) i)| ≤
          1 / 2 * (1 + 64 / 1000) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hrj.1]
        have := mul_le_mul hrj.2 e1 (abs_nonneg _) (by norm_num)
        nlinarith
      have t2 : |1 / 2 * mindActivity (G.state s) i * (mindTrace (G.state s) j () -
          mindRelation (G.state s) i j)| ≤ 1 / 2 * (1 + 16 / 1000) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hxi.1]
        have := mul_le_mul hxi.2.le e2 (abs_nonneg _) (by norm_num)
        nlinarith
      have := abs_add_le (1 / 2 * mindTrace (G.state s) j () * (G.input s i -
        scanPred (G.state s) i)) (1 / 2 * mindActivity (G.state s) i *
          (mindTrace (G.state s) j () - mindRelation (G.state s) i j))
      nlinarith
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const hdrift
    rw [sub_zero, abs_of_nonneg ht.1, Real.norm_eq_abs] at hI
    have hξ := abs_le.mp (hn t ht (.inl (i, j)))
    have hI' := abs_le.mp hI
    rw [abs_le]
    constructor <;> nlinarith [ht.2]
  have hboot := strict_bootstrap f hf.continuousOn h0 (fun t ht hprev ↦ by
    have hk := key t ht hprev
    calc f t ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, (82 / 100000 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hk i j
      _ < 16 / 1000 := by norm_num)
  intro t ht i j
  have := key t ht (fun s hs ↦ (hboot s ⟨hs.1, hs.2.trans ht.2⟩).le) i j
  linarith

end
end MindFormal.A910SearchReturns
