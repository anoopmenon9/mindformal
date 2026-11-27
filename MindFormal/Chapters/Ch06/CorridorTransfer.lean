import MindFormal.Chapters.Ch06.ClauseProofs
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
11.10 (SW1, SW16), 11.12 (SB9), 11.13 (SI4), 11.14 (SF19): the continuing-learning reference
transferred to the actual mind on the corridor event when the actual native focus history and
world input need not match the reference's. The corridor control charges their integrated
mismatch (its Δu and Δq); an instantaneous read compares the actual mode and input with the
reference's at that time, and the comparison term vanishes where they agree.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 02.12: the actual global focus pulse is binary. -/
theorem globalPulse_binary (G : PhysicalGlobalData N n T Λ) (t : ℝ) (j : Fin N) :
    G.pulse t j ∈ ({0, 1} : Set ℝ) := by
  unfold PhysicalGlobalData.pulse nativeFocusPulse
  split_ifs <;> simp

theorem attendedMode_binary (c j : Fin N) : attendedMode c j ∈ ({0, 1} : Set ℝ) := by
  unfold attendedMode
  split_ifs <;> simp

/-- 11.10 (SW16), 11.12 (SB9): on the corridor event, any read F of input, mode and state with
state sensitivity L at every bounded nonnegative input and binary mode differs from its reference
value by at most L·E plus the input difference at the actual state and the mode difference at the
reference state; both differences vanish where the actual input and mode are the reference's. -/
theorem mismatched_read_distance (C : LearningRun Ω N n T Λ J 𝒩)
    (F : (Fin N → ℝ) → (Fin N → ℝ) → MindState (Fin N) n T Λ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (sensitivity : ∀ u q x y, 0 ≤ u → ‖u‖ ≤ C.control.U → (∀ j, q j ∈ ({0, 1} : Set ℝ)) →
      ‖x‖ ≤ C.control.B + C.control.C → ‖y‖ ≤ C.control.B + C.control.C →
      |F u q x - F u q y| ≤ L * ‖x - y‖)
    {z : Ω} (hz : z ∈ C.good) (t : ℝ) (ht : t ∈ Icc 0 (C.horizon : ℝ)) :
    let G := C.data.toPhysicalNoiseData.globalData z
    let R := C.reference z
    let xr := R.path.IccExtend C.horizon.coe_nonneg t
    |F (G.input t) (G.pulse t) (G.state t) - F (R.input t) (R.mode t) xr| ≤
      L * C.control.error + |F (G.input t) (G.pulse t) (G.state t) -
        F (R.input t) (G.pulse t) (G.state t)| +
        |F (R.input t) (G.pulse t) xr - F (R.input t) (R.mode t) xr| := by
  intro G R xr
  have hb := (learning_good_spec C.control).2.2 z hz t ht
  have hr : ‖xr‖ ≤ C.control.B + C.control.C := by
    change ‖Set.IccExtend C.horizon.coe_nonneg (C.reference z).path t‖ ≤ _
    rw [Set.IccExtend_of_mem C.horizon.coe_nonneg _ ht]
    exact (C.control.reference_bound z ⟨t, ht⟩).trans (le_add_of_nonneg_right C.control.hC)
  have hs := sensitivity (R.input t) (G.pulse t) (G.state t) xr (R.input_nonnegative t ht)
    (C.control.reference_input z t ht) (globalPulse_binary G t) hb.2 hr
  have h2 : L * ‖G.state t - xr‖ ≤ L * C.control.error := mul_le_mul_of_nonneg_left hb.1 hL
  have t1 := abs_sub_le (F (G.input t) (G.pulse t) (G.state t))
    (F (R.input t) (G.pulse t) (G.state t)) (F (R.input t) (R.mode t) xr)
  have t2 := abs_sub_le (F (R.input t) (G.pulse t) (G.state t)) (F (R.input t) (G.pulse t) xr)
    (F (R.input t) (R.mode t) xr)
  linarith

/-- 11.10 (SW16): two finite families of values within δ of each other member by member have
maxima within δ. -/
theorem finset_sup'_dist {ι : Type*} (F : Finset ι) (hF : F.Nonempty) (f g : ι → ℝ) {δ : ℝ}
    (h : ∀ c ∈ F, |f c - g c| ≤ δ) : |F.sup' hF f - F.sup' hF g| ≤ δ := by
  rw [abs_le]
  constructor
  · obtain ⟨c, hc, hgc⟩ := F.exists_mem_eq_sup' hF g
    have h1 := F.le_sup' f hc
    have h2 := (abs_le.mp (h c hc)).1
    linarith
  · obtain ⟨c, hc, hfc⟩ := F.exists_mem_eq_sup' hF f
    have h1 := F.le_sup' g hc
    have h2 := (abs_le.mp (h c hc)).2
    linarith

/-- For any case of noise. At the constant case this theorem is `result_11_10_clause_7`. -/
theorem result_11_10_clause_7_general (C : NoiseLearning Ω N n T Λ J 𝒩) (i : Fin N)
    (u : Fin N → ℝ) {L need : ℝ} (hL : 0 ≤ L)
    (world : ∀ z, ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      (C.run.data.toPhysicalNoiseData.globalData z).input t = u)
    (referenceWorld : ∀ z, ∀ t ∈ Icc 0 (C.run.horizon : ℝ), (C.run.reference z).input t = u)
    (sensitivity : ∀ q x y, (∀ j, q j ∈ ({0, 1} : Set ℝ)) →
      ‖x‖ ≤ C.run.control.B + C.run.control.C → ‖y‖ ≤ C.run.control.B + C.run.control.C →
      |normalizedTarget C.run.data.toPhysicalNoiseData.data.activity.σ
          C.run.data.toPhysicalNoiseData.data.activity.g
          (assembledInputs C.run.data.toPhysicalNoiseData.data u q x) i -
        normalizedTarget C.run.data.toPhysicalNoiseData.data.activity.σ
          C.run.data.toPhysicalNoiseData.data.activity.g
          (assembledInputs C.run.data.toPhysicalNoiseData.data u q y) i| ≤ L * ‖x - y‖) :
    let d := C.run.data.toPhysicalNoiseData.data
    let Tq := fun (q : Fin N → ℝ) (x : MindState (Fin N) n T Λ) ↦
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q x) i
    let xr := fun z t ↦ (C.run.reference z).path.IccExtend C.run.horizon.coe_nonneg t
    let Dq := fun z t ↦ |Tq ((C.run.data.toPhysicalNoiseData.globalData z).pulse t) (xr z t) -
      (C.run.reference z).target i t|
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      (∀ k c, (C.run.focus z).release k ∈ Icc 0 (C.run.horizon : ℝ) →
        LearningFocusMargin C.run C.experiment.admission.attention_lipschitz z c
          ((C.run.focus z).release k) →
        ((C.run.focus z).search k).event = some ((C.run.focus z).release k, c)) ∧
      ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
        (∀ j, |C.run.coordinate z j t - C.run.refCoordinate z j t| ≤ C.run.control.error) ∧
        |actualTarget C.run.data.toPhysicalNoiseData i z t -
          Tq ((C.run.data.toPhysicalNoiseData.globalData z).pulse t) (xr z t)| ≤
          L * C.run.control.error ∧
        ((C.run.data.toPhysicalNoiseData.globalData z).pulse t = (C.run.reference z).mode t →
          Dq z t = 0) ∧
        |actualTarget C.run.data.toPhysicalNoiseData i z t - (C.run.reference z).target i t| ≤
          L * C.run.control.error + Dq z t ∧
        (need + L * C.run.control.error + Dq z t < (C.run.reference z).target i t →
          need < actualTarget C.run.data.toPhysicalNoiseData i z t) ∧
        ((C.run.reference z).target i t < need - L * C.run.control.error - Dq z t →
          actualTarget C.run.data.toPhysicalNoiseData i z t < need) ∧
        (∀ F : Finset (Fin N), ∀ hF : F.Nonempty,
          |F.sup' hF (fun c ↦ Tq (attendedMode c)
              ((C.run.data.toPhysicalNoiseData.globalData z).state t)) -
            F.sup' hF (fun c ↦ Tq (attendedMode c) (xr z t))| ≤ L * C.run.control.error) ∧
        (need + C.run.control.error ≤ C.run.refCoordinate z (.inr (.inl i)) t →
          need ≤ C.run.coordinate z (.inr (.inl i)) t) ∧
        (C.run.refCoordinate z (.inr (.inl i)) t < need - C.run.control.error →
          C.run.coordinate z (.inr (.inl i)) t < need)} := by
  intro d Tq xr Dq
  refine (learningRun_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz
  have hY := C.experiment.admission.attention_lipschitz
  refine ⟨fun k c hk hm ↦ learningRun_focus_release C.run hY z hz k c hk hm, fun t ht ↦ ?_⟩
  set G := C.run.data.toPhysicalNoiseData.globalData z with hG
  set R := C.run.reference z with hR
  have hb := (learning_good_spec C.run.control).2.2 z hz t ht
  have hr : ‖xr z t‖ ≤ C.run.control.B + C.run.control.C := by
    change ‖Set.IccExtend C.run.horizon.coe_nonneg (C.run.reference z).path t‖ ≤ _
    rw [Set.IccExtend_of_mem C.run.horizon.coe_nonneg _ ht]
    exact (C.run.control.reference_bound z ⟨t, ht⟩).trans
      (le_add_of_nonneg_right C.run.control.hC)
  have hact : actualTarget C.run.data.toPhysicalNoiseData i z t = Tq (G.pulse t) (G.state t) := by
    unfold actualTarget PhysicalGlobalData.J
    rw [world z t ht]
    rfl
  have href : R.target i t = Tq (R.mode t) (xr z t) := by
    unfold LearningReference.target
    rw [referenceWorld z t ht]
  have hs : |Tq (G.pulse t) (G.state t) - Tq (G.pulse t) (xr z t)| ≤ L * C.run.control.error :=
    (sensitivity _ _ _ (globalPulse_binary G t) hb.2 hr).trans
      (mul_le_mul_of_nonneg_left hb.1 hL)
  have hd (j : CoordinateIndex (Fin N) n T Λ) := learningRun_coordinate_distance C.run z hz j t ht
  have hx := abs_le.mp (hd (.inr (.inl i)))
  have hDq : Dq z t = |Tq (G.pulse t) (xr z t) - R.target i t| := rfl
  have htri := abs_sub_le (Tq (G.pulse t) (G.state t)) (Tq (G.pulse t) (xr z t)) (R.target i t)
  have hmain : |actualTarget C.run.data.toPhysicalNoiseData i z t - R.target i t| ≤
      L * C.run.control.error + Dq z t := by
    rw [hact, hDq]
    linarith
  have hm := abs_le.mp hmain
  refine ⟨hd, by rw [hact]; exact hs, fun hq ↦ ?_, hmain, fun h ↦ by linarith,
    fun h ↦ by linarith, fun F hF ↦ ?_, fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [hDq, href, hq, sub_self, abs_zero]
  · exact finset_sup'_dist F hF _ _ fun c _ ↦
      (sensitivity _ _ _ (attendedMode_binary c) hb.2 hr).trans
        (mul_le_mul_of_nonneg_left hb.1 hL)

/-- For any case of noise. At the constant case this theorem is `result_11_12_clause_6`. -/
theorem result_11_12_clause_6_general (C : NoiseLearning Ω N n T Λ J 𝒩) (i : Fin N)
    {L need : ℝ} (hL : 0 ≤ L) (hn : 0 < need)
    (sensitivity : ∀ u q x y, 0 ≤ u → ‖u‖ ≤ C.run.control.U → (∀ j, q j ∈ ({0, 1} : Set ℝ)) →
      ‖x‖ ≤ C.run.control.B + C.run.control.C → ‖y‖ ≤ C.run.control.B + C.run.control.C →
      |((1 - (C.run.data.toPhysicalNoiseData.data.activity.g + need)) *
          assembledInputs C.run.data.toPhysicalNoiseData.data u q x i -
        (C.run.data.toPhysicalNoiseData.data.activity.g + need) *
          (C.run.data.toPhysicalNoiseData.data.activity.σ + ∑ j ∈ Finset.univ.erase i,
            assembledInputs C.run.data.toPhysicalNoiseData.data u q x j)) -
       ((1 - (C.run.data.toPhysicalNoiseData.data.activity.g + need)) *
          assembledInputs C.run.data.toPhysicalNoiseData.data u q y i -
        (C.run.data.toPhysicalNoiseData.data.activity.g + need) *
          (C.run.data.toPhysicalNoiseData.data.activity.σ + ∑ j ∈ Finset.univ.erase i,
            assembledInputs C.run.data.toPhysicalNoiseData.data u q y j))| ≤ L * ‖x - y‖) :
    let d := C.run.data.toPhysicalNoiseData.data
    let ϑ := d.activity.g + need
    let Rv := fun (u q : Fin N → ℝ) (x : MindState (Fin N) n T Λ) ↦
      (1 - ϑ) * assembledInputs d u q x i -
        ϑ * (d.activity.σ + ∑ j ∈ Finset.univ.erase i, assembledInputs d u q x j)
    let xr := fun z t ↦ (C.run.reference z).path.IccExtend C.run.horizon.coe_nonneg t
    let refReserve := fun z t ↦ (1 - ϑ) * (C.run.reference z).useful i t -
      ϑ * (C.run.reference z).rest i t
    let G := fun z ↦ C.run.data.toPhysicalNoiseData.globalData z
    let Dw := fun z t ↦ |Rv ((G z).input t) ((G z).pulse t) ((G z).state t) -
      Rv ((C.run.reference z).input t) ((G z).pulse t) ((G z).state t)|
    let Dq := fun z t ↦ |Rv ((C.run.reference z).input t) ((G z).pulse t) (xr z t) -
      refReserve z t|
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      (∀ k c, (C.run.focus z).release k ∈ Icc 0 (C.run.horizon : ℝ) →
        LearningFocusMargin C.run C.experiment.admission.attention_lipschitz z c
          ((C.run.focus z).release k) →
        ((C.run.focus z).search k).event = some ((C.run.focus z).release k, c)) ∧
      ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
        (∀ j, |C.run.coordinate z j t - C.run.refCoordinate z j t| ≤ C.run.control.error) ∧
        ((G z).input t = (C.run.reference z).input t → Dw z t = 0) ∧
        ((G z).pulse t = (C.run.reference z).mode t → Dq z t = 0) ∧
        |Rv ((G z).input t) ((G z).pulse t) ((G z).state t) - refReserve z t| ≤
          L * C.run.control.error + Dw z t + Dq z t ∧
        (L * C.run.control.error + Dw z t + Dq z t < refReserve z t →
          need < actualTarget C.run.data.toPhysicalNoiseData i z t) ∧
        (refReserve z t < -(L * C.run.control.error + Dw z t + Dq z t) →
          actualTarget C.run.data.toPhysicalNoiseData i z t ≤ need) ∧
        (need + C.run.control.error ≤ C.run.refCoordinate z (.inr (.inl i)) t →
          need ≤ C.run.coordinate z (.inr (.inl i)) t)} := by
  intro d ϑ Rv xr refReserve G Dw Dq
  refine (learningRun_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz
  have hY := C.experiment.admission.attention_lipschitz
  refine ⟨fun k c hk hm ↦ learningRun_focus_release C.run hY z hz k c hk hm, fun t ht ↦ ?_⟩
  have hR := mismatched_read_distance C.run Rv hL sensitivity hz t ht
  dsimp only at hR
  have href : Rv ((C.run.reference z).input t) ((C.run.reference z).mode t) (xr z t) =
      refReserve z t := rfl
  rw [href] at hR
  have hd (j : CoordinateIndex (Fin N) n T Λ) := learningRun_coordinate_distance C.run z hz j t ht
  have hx := abs_le.mp (hd (.inr (.inl i)))
  have hRa := abs_le.mp hR
  have hJ : ∀ j, 0 ≤ (G z).J t j := fun _ ↦ d.transform.nonneg _
  have key : need < actualTarget C.run.data.toPhysicalNoiseData i z t ↔
      0 < Rv ((G z).input t) ((G z).pulse t) ((G z).state t) := by
    unfold actualTarget
    rw [target_reserve_iff d.activity.σ_pos _ hJ i hn, ← sub_pos]
    rfl
  refine ⟨hd, fun hu ↦ ?_, fun hq ↦ ?_, hR, fun h ↦ key.mpr (by linarith), fun h ↦ ?_,
    fun h ↦ by linarith⟩
  · change |Rv ((G z).input t) ((G z).pulse t) ((G z).state t) -
      Rv ((C.run.reference z).input t) ((G z).pulse t) ((G z).state t)| = 0
    rw [hu, sub_self, abs_zero]
  · change |Rv ((C.run.reference z).input t) ((G z).pulse t) (xr z t) - refReserve z t| = 0
    rw [hq, href, sub_self, abs_zero]
  · rw [← not_lt, key]
    linarith

/-- 11.10 (SW1), 11.13 (SI4): native cue access within a search, on the reference with the
corridor's errors. In the actual run's search k, opened at its release, the cue has the native
margins by time t (aware and qualifying with the computed errors: its own awareness and score
race), and at every time of that search from its release up to t at which a rival could qualify
within the errors, the cue already has those margins and outranks the rival by twice the score
error. The cue may first qualify at any time of the search, not only at its release. -/
def LearningSearchAccess (C : LearningRun Ω N n T Λ J 𝒩)
    (hY : LocallyLipschitz C.data.reads.attention) (z : Ω) (i : Fin N) (k : ℕ) (t : ℝ) : Prop :=
  (C.data.reads.awarenessBar + C.control.error ≤ C.refCoordinate z (.inr (.inl i)) t ∧
    C.data.reads.attentionBar + C.control.scoreError _ hY ≤ C.refAttention z i t) ∧
  ∀ s ∈ Icc ((C.focus z).release k) t, ∀ j, j ≠ i →
    C.data.reads.awarenessBar - C.control.error ≤ C.refCoordinate z (.inr (.inl j)) s →
    C.data.reads.attentionBar - C.control.scoreError _ hY ≤ C.refAttention z j s →
    C.data.reads.awarenessBar + C.control.error ≤ C.refCoordinate z (.inr (.inl i)) s ∧
    C.data.reads.attentionBar + C.control.scoreError _ hY ≤ C.refAttention z i s ∧
    C.refAttention z j s + 2 * C.control.scoreError _ hY < C.refAttention z i s

/-- 11.10 (SW1), 11.13 (SI4): on the corridor event, native access within search k by a time t
in the horizon, no earlier than the search's release, makes the actual search select the cue at
some time from its release to t: its first qualification may come later than the release (its
own awareness and score race), and no rival can win before or at it. -/
theorem learningRun_focus_window (C : LearningRun Ω N n T Λ J 𝒩)
    (hY : LocallyLipschitz C.data.reads.attention) (z : Ω) (hz : z ∈ C.good) (k : ℕ) (i : Fin N)
    {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ C.horizon) (hrt : (C.focus z).release k ≤ t)
    (ha : LearningSearchAccess C hY z i k t) :
    ∃ s ∈ Icc ((C.focus z).release k) t, ((C.focus z).search k).event = some (s, i) := by
  let X := fun j s ↦ C.coordinate z (.inr (.inl j)) s
  let Y := fun j s ↦ learningScoreActual C.data.toPhysicalNoiseData C.data.reads.attention z j s
  have dx (j : Fin N) (s : ℝ) (hs : s ∈ Icc 0 (C.horizon : ℝ)) :=
    abs_le.mp (learningRun_coordinate_distance C z hz (.inr (.inl j)) s hs)
  have dy (j : Fin N) (s : ℝ) (hs : s ∈ Icc 0 (C.horizon : ℝ)) :=
    abs_le.mp (learning_score_distance C.control _ hY z hz j s hs)
  have qualify (j : Fin N) (s : ℝ) :
      0 ≤ C.data.reads.guards true ((C.data.toPhysicalNoiseData.globalData z).realPath s) j ↔
      C.data.reads.awarenessBar ≤ X j s ∧ C.data.reads.attentionBar ≤ Y j s := by
    simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk, ite_true, le_min_iff, sub_nonneg]
    rfl
  -- the cue qualifies in the actual run at t
  have hqt : C.data.reads.awarenessBar ≤ X i t ∧ C.data.reads.attentionBar ≤ Y i t := by
    have h1 := (dx i t ⟨ht0, htH⟩).1
    have h2 := (dy i t ⟨ht0, htH⟩).1
    have hw := ha.1.1
    have hy := ha.1.2
    change _ ≤ learningScoreReference C.reference C.data.reads.attention z i t at hy
    constructor <;> dsimp [X, Y] <;> linarith
  obtain ⟨s, j, he, hst⟩ := native_qualified_by ((C.focus z).search k) ⟨hrt, htH⟩ i
    ((qualify i t).mpr hqt)
  have hat := ((C.focus z).search k).attained s j he
  have hs0 : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg _) (C.focus z).positive_pause.le).trans
    (native_event_time_lower (C.focus z) k s j he)
  have hsH : s ∈ Icc 0 (C.horizon : ℝ) := ⟨hs0, hat.2.1⟩
  refine ⟨s, ⟨hat.1, hst⟩, ?_⟩
  by_cases hji : j = i
  · rw [← hji]; exact he
  · exfalso
    have hqj := (qualify j s).mp hat.2.2
    have mx : C.data.reads.awarenessBar - C.control.error ≤
        C.refCoordinate z (.inr (.inl j)) s := by
      have := (dx j s hsH).2; dsimp [X] at hqj; linarith [hqj.1]
    have my : C.data.reads.attentionBar - C.control.scoreError _ hY ≤ C.refAttention z j s := by
      have := (dy j s hsH).2
      change _ ≤ learningScoreReference C.reference C.data.reads.attention z j s
      dsimp [Y] at hqj; linarith [hqj.2]
    obtain ⟨hwi, hyi, hlead⟩ := ha.2 s ⟨hat.1, hst⟩ j hji mx my
    have hqi : C.data.reads.awarenessBar ≤ X i s ∧ C.data.reads.attentionBar ≤ Y i s := by
      have h1 := (dx i s hsH).1
      have h2 := (dy i s hsH).1
      change _ ≤ learningScoreReference C.reference C.data.reads.attention z i s at hyi
      constructor <;> dsimp [X, Y] <;> linarith
    have hmax := ((C.focus z).search k).maximal s j he i ((qualify i s).mpr hqi)
    change Y i s ≤ Y j s at hmax
    dsimp [LearningRun.refAttention] at hlead
    have h1 := (dy i s hsH).1
    have h2 := (dy j s hsH).2
    dsimp [Y] at hmax
    linarith

/-- For any case of noise. At the constant case this theorem is `result_11_13_clause_3`. -/
theorem result_11_13_clause_3_general (C : NoiseLearning Ω N n T Λ J 𝒩) (i cue : Fin N)
    {taccess Tlow α εx : ℝ} (hacc : 0 ≤ taccess) (hα : 0 < α) (hT : α + εx < Tlow)
    (hreach : taccess + Real.log (Tlow / (Tlow - (α + εx))) /
      C.run.data.toPhysicalNoiseData.data.activity.ν ≤ C.run.horizon)
    (clearance : C.run.control.error ≤ εx)
    (access : ∀ z ∈ C.run.good, ∃ k, ∃ t ∈ Icc 0 taccess, (C.run.focus z).release k ≤ t ∧
      LearningSearchAccess C.run C.experiment.admission.attention_lipschitz z cue k t)
    (support : ∀ z ∈ C.run.good, ∀ s ∈ Ioc taccess (taccess + Real.log (Tlow / (Tlow - (α + εx))) /
      C.run.data.toPhysicalNoiseData.data.activity.ν), Tlow ≤ (C.run.reference z).target i s) :
    let Hreach := taccess + Real.log (Tlow / (Tlow - (α + εx))) /
      C.run.data.toPhysicalNoiseData.data.activity.ν
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      (∃ k, ∃ s ∈ Icc ((C.run.focus z).release k) taccess,
        ((C.run.focus z).search k).event = some (s, cue)) ∧
      ∃ s ∈ Icc taccess Hreach, α ≤ C.run.coordinate z (.inr (.inl i)) s} := by
  intro Hreach
  refine (learningRun_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz
  have hν := C.run.data.toPhysicalNoiseData.data.activity.ν_pos
  have hE : 0 ≤ C.run.control.error :=
    (abs_nonneg _).trans (learningRun_coordinate_distance C.run z hz (.inr (.inl i)) 0
      ⟨le_rfl, C.run.horizon.coe_nonneg⟩)
  have hD : 0 ≤ Real.log (Tlow / (Tlow - (α + εx))) /
      C.run.data.toPhysicalNoiseData.data.activity.ν :=
    div_nonneg (Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))) hν.le
  obtain ⟨k, t, ht, hrt, ha⟩ := access z hz
  obtain ⟨s, hs, he⟩ := learningRun_focus_window C.run _ z hz k cue ht.1
    (ht.2.trans ((le_add_of_nonneg_right hD).trans hreach)) hrt ha
  refine ⟨⟨k, s, ⟨hs.1, hs.2.trans ht.2⟩, he⟩, Hreach, ⟨le_add_of_nonneg_right hD, le_rfl⟩, ?_⟩
  have harr := reference_arrival (C.run.reference z) i hacc (by linarith) hT hreach (support z hz)
  have hd := (abs_le.mp (learningRun_coordinate_distance C.run z hz (.inr (.inl i)) Hreach
    ⟨hacc.trans (le_add_of_nonneg_right hD), hreach⟩)).1
  change α + εx ≤ C.run.refCoordinate z (.inr (.inl i)) Hreach at harr
  linarith

/-- For any case of noise. At the constant case this theorem is `result_11_10_clause_8_access`. -/
theorem result_11_10_clause_8_access_general (C : NoiseLearning Ω N n T Λ J 𝒩) (i cue : Fin N)
    {taccess need ε : ℝ} (hacc : 0 ≤ taccess) (hn : 0 < need) (hε : 0 < ε)
    (hreach : taccess + Real.log ((need + 2 * ε) / ε) /
      C.run.data.toPhysicalNoiseData.data.activity.ν ≤ C.run.horizon)
    (clearance : C.run.control.error ≤ ε)
    (access : ∀ z ∈ C.run.good, ∃ k, ∃ t ∈ Icc 0 taccess, (C.run.focus z).release k ≤ t ∧
      LearningSearchAccess C.run C.experiment.admission.attention_lipschitz z cue k t)
    (support : ∀ z ∈ C.run.good, ∀ s ∈ Ioc taccess (taccess + Real.log ((need + 2 * ε) / ε) /
      C.run.data.toPhysicalNoiseData.data.activity.ν),
        need + 2 * ε ≤ (C.run.reference z).target i s) :
    let Haware := taccess + Real.log ((need + 2 * ε) / ε) /
      C.run.data.toPhysicalNoiseData.data.activity.ν
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      (∃ k, ∃ s ∈ Icc ((C.run.focus z).release k) taccess,
        ((C.run.focus z).search k).event = some (s, cue)) ∧
      ∃ s ∈ Icc taccess Haware, need ≤ C.run.coordinate z (.inr (.inl i)) s} := by
  have hr : (need + 2 * ε) / (need + 2 * ε - (need + ε)) = (need + 2 * ε) / ε := by ring_nf
  have h := result_11_13_clause_3_general C i cue (Tlow := need + 2 * ε) (εx := ε) hacc hn
    (by linarith) (by rw [hr]; exact hreach) clearance access (by rw [hr]; exact support)
  simp only [hr] at h
  exact h

/-- 11.13 (SI2)-(SI4), noise shrinking, constant noise: the scaled family's within-reach
probability, its explicit bill and its limit. Its constant-case statement is
`result_11_13_clause_3_family`. -/
theorem scaled_family_reach (C : ℝ → AdmittedLearning Ω N n T Λ J) {H : ℝ≥0}
    (G : CoordinateIndex (Fin N) n T Λ → J → ℝ) (b : J → ℝ) (hb : ∀ j, 0 < b j)
    (i cue : Fin N) {taccess Tlow α εx : ℝ} (hacc : 0 ≤ taccess) (hα : 0 < α)
    (hT : α + εx < Tlow)
    (horizon : ∀ χ : ℝ, 0 < χ → (C χ).horizon = H)
    (matrix : ∀ χ : ℝ, 0 < χ → (C χ).experiment.constant.matrix = fun d j ↦ χ * G d j)
    (levels : ∀ χ : ℝ, 0 < χ → (C χ).control.levels = fun j ↦ b j / χ)
    (worldFailure : Tendsto (fun χ ↦ (C χ).control.εu) (𝓝[>] 0) (𝓝 0))
    (hreach : ∀ χ : ℝ, 0 < χ → taccess + Real.log (Tlow / (Tlow - (α + εx))) /
      (C χ).run.data.toPhysicalNoiseData.data.activity.ν ≤ (C χ).run.horizon)
    (clearance : ∀ χ : ℝ, 0 < χ → (C χ).run.control.error ≤ εx)
    (access : ∀ χ : ℝ, 0 < χ → ∀ z ∈ (C χ).run.good, ∃ k, ∃ t ∈ Icc 0 taccess,
      ((C χ).run.focus z).release k ≤ t ∧
      LearningSearchAccess (C χ).run (C χ).experiment.admission.attention_lipschitz z cue k t)
    (support : ∀ χ : ℝ, 0 < χ → ∀ z ∈ (C χ).run.good, ∀ s ∈ Ioc taccess
      (taccess + Real.log (Tlow / (Tlow - (α + εx))) /
        (C χ).run.data.toPhysicalNoiseData.data.activity.ν),
      Tlow ≤ ((C χ).run.reference z).target i s) :
    let P := fun χ ↦ (C χ).run.data.μ.real {z |
      (∃ k, ∃ s ∈ Icc (((C χ).run.focus z).release k) taccess,
        (((C χ).run.focus z).search k).event = some (s, cue)) ∧
      ∃ s ∈ Icc taccess (taccess + Real.log (Tlow / (Tlow - (α + εx))) /
          (C χ).run.data.toPhysicalNoiseData.data.activity.ν),
        α ≤ (C χ).run.coordinate z (.inr (.inl i)) s}
    (∀ χ : ℝ, 0 < χ → ∀ d, ∑ j, |(C χ).experiment.constant.matrix d j| * (C χ).control.levels j =
      ∑ j, |G d j| * b j) ∧
    (∀ χ : ℝ, 0 < χ →
      1 - min 1 ((C χ).control.εu + sourceExcursionFailure H (fun j ↦ b j / χ)) ≤ P χ) ∧
    Tendsto P (𝓝[>] 0) (𝓝 1) := by
  intro P
  have hlow : ∀ χ : ℝ, 0 < χ →
      1 - min 1 ((C χ).control.εu + sourceExcursionFailure H (fun j ↦ b j / χ)) ≤ P χ := by
    intro χ hχ
    have h := result_11_13_clause_3_general (C χ).toNoise i cue hacc hα hT (hreach χ hχ)
      (clearance χ hχ) (access χ hχ) (support χ hχ)
    have hf : (C χ).toNoise.run.control.failure =
        min 1 ((C χ).control.εu + sourceExcursionFailure (C χ).horizon (C χ).control.levels) :=
      rfl
    have hs : sourceExcursionFailure (C χ).horizon (C χ).control.levels =
        sourceExcursionFailure H (fun j ↦ b j / χ) := by
      rw [levels χ hχ, horizon χ hχ]
    rw [hf, hs] at h
    exact h
  refine ⟨fun χ hχ d ↦ ?_, hlow, ?_⟩
  · rw [matrix χ hχ, levels χ hχ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [abs_mul, abs_of_pos hχ]
    field_simp
  · by_cases hH : H = 0
    · have hzero : ∀ χ : ℝ, sourceExcursionFailure H (fun j ↦ b j / χ) = 0 := by
        intro χ
        simp [sourceExcursionFailure, hH]
      have hlim : Tendsto (fun χ ↦ 1 - ((C χ).control.εu + 0)) (𝓝[>] 0) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub worldFailure
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with χ hχ
        have := hlow χ hχ
        rw [hzero χ] at this
        exact le_trans (by linarith [min_le_right (1 : ℝ) ((C χ).control.εu + 0)]) this
      · filter_upwards with χ
        have : IsProbabilityMeasure (C χ).run.data.μ := (C χ).run.probability
        exact measureReal_le_one
    · have hsf := (scaled_source_failure (lt_of_le_of_ne zero_le (Ne.symm hH)) G b hb).2
      have hlim : Tendsto (fun χ ↦ 1 - ((C χ).control.εu +
          sourceExcursionFailure H (fun j ↦ b j / χ))) (𝓝[>] 0) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (worldFailure.add hsf)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with χ hχ
        exact le_trans (by linarith [min_le_right (1 : ℝ) ((C χ).control.εu +
          sourceExcursionFailure H (fun j ↦ b j / χ))]) (hlow χ hχ)
      · filter_upwards with χ
        have : IsProbabilityMeasure (C χ).run.data.μ := (C χ).run.probability
        exact measureReal_le_one

/-- For any case of noise. At the constant case this theorem is `result_11_14_clause_12_actual`. -/
theorem result_11_14_clause_12_actual_general (C : NoiseLearning Ω N n T Λ J 𝒩) (i : Fin N)
    {t0 t Tup needOld : ℝ} (h0 : 0 ≤ t0) (ht : t0 ≤ t) (hH : t ≤ C.run.horizon)
    (hTup : 0 < Tup)
    (sf19 : ∀ z ∈ C.run.good, ∀ s ∈ Ioc t0 t,
      (1 - (C.run.data.toPhysicalNoiseData.data.activity.g + Tup)) *
          (C.run.reference z).useful i s ≤
        (C.run.data.toPhysicalNoiseData.data.activity.g + Tup) * (C.run.reference z).rest i s) :
    let ν := C.run.data.toPhysicalNoiseData.data.activity.ν
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      (∀ s ∈ Ioc t0 t, (C.run.reference z).target i s ≤ Tup) ∧
      C.run.refCoordinate z (.inr (.inl i)) t ≤
        Tup + (C.run.refCoordinate z (.inr (.inl i)) t0 - Tup) * Real.exp (-ν * (t - t0)) ∧
      C.run.coordinate z (.inr (.inl i)) t ≤
        Tup + (C.run.refCoordinate z (.inr (.inl i)) t0 - Tup) * Real.exp (-ν * (t - t0)) +
          C.run.control.error ∧
      (Tup + (C.run.refCoordinate z (.inr (.inl i)) t0 - Tup) * Real.exp (-ν * (t - t0)) +
          C.run.control.error < needOld → C.run.coordinate z (.inr (.inl i)) t < needOld)} := by
  intro ν
  refine (learningRun_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz
  have hup : ∀ s ∈ Ioc t0 t, (C.run.reference z).target i s ≤ Tup := by
    intro s hs
    have hshare := (C.run.reference z).target_share i s
    have hJ := (C.run.reference z).useful_nonneg i s
    have hRp := (C.run.reference z).rest_pos i s
    have h := sf19 z hz s hs
    by_contra hlt
    push Not at hlt
    have hiff := target_reserve_iff (g := C.run.data.toPhysicalNoiseData.data.activity.g)
      C.run.data.toPhysicalNoiseData.data.activity.σ_pos
      (assembledInputs C.run.data.toPhysicalNoiseData.data ((C.run.reference z).input s)
        ((C.run.reference z).mode s)
        ((C.run.reference z).path.IccExtend C.run.horizon.coe_nonneg s))
      (fun _ ↦ C.run.data.toPhysicalNoiseData.data.transform.nonneg _) i hTup
    have := hiff.mp hlt
    change (C.run.data.toPhysicalNoiseData.data.activity.g + Tup) * (C.run.reference z).rest i s <
      (1 - (C.run.data.toPhysicalNoiseData.data.activity.g + Tup)) *
        (C.run.reference z).useful i s at this
    linarith
  have href := ((learningReference_activity_bounds (C.run.reference z) i h0 ht hH).2 hup)
  have hx := (abs_le.mp (learningRun_coordinate_distance C.run z hz (.inr (.inl i)) t
    ⟨h0.trans ht, hH⟩)).2
  change C.run.refCoordinate z (.inr (.inl i)) t ≤ referenceActivity ν Tup
    (C.run.refCoordinate z (.inr (.inl i)) t0) (t - t0) at href
  unfold referenceActivity at href
  refine ⟨hup, href, by linarith, fun h ↦ by linarith⟩

end
end MindFormal
