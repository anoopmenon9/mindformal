import MindFormal.Tools.BrownianMaximal
set_option linter.style.header false

/-!
Native events as stopping times. A guard process `G t ω i` has one coordinate a candidate, with
continuous paths, each coordinate adapted. The native event after a release time `σ` is the first
time at or after `σ` at which some candidate's guard is nonnegative, the first candidate to reach
its bar, or `⊤` if none ever does. When `σ` is a stopping time, so is the event: it is at most `s`
exactly when some guard is nonnegative at some time of `[σ, s]`, and by continuity that is read on
the rational grid of `[0, s]`: for each `k`, at a grid time at or after `σ` the guard exceeds
`-1/(k+1)`, so its maximum on `[σ, s]` is nonnegative. A stopping time delayed by a pause is one
too, so the successive events of a native schedule, each search released one pause after the
previous event, are all stopping times. Guards that agree up to an event give the same event.
-/

namespace MindFormal
noncomputable section
open MeasureTheory Filter Topology
open scoped NNReal

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}

open Classical in
/-- **The native event after `σ`**: the first time at or after `σ` at which some guard is
nonnegative, or `⊤` if none ever is. -/
def nativeTime (G : ℝ≥0 → Ω → ι → ℝ) (σ : Ω → WithTop ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  if ∃ t : ℝ≥0, σ ω ≤ t ∧ ∃ i, 0 ≤ G t ω i then
    ((sInf {t : ℝ≥0 | σ ω ≤ t ∧ ∃ i, 0 ≤ G t ω i} : ℝ≥0) : WithTop ℝ≥0)
  else ⊤

omit mΩ in
/-- The times at or after `σ` at which some guard is nonnegative form a closed set. -/
theorem isClosed_native [Finite ι] {G : ℝ≥0 → Ω → ι → ℝ} {σ : Ω → WithTop ℝ≥0} {ω : Ω}
    (hc : ∀ i, Continuous fun t ↦ G t ω i) :
    IsClosed {t : ℝ≥0 | σ ω ≤ t ∧ ∃ i, 0 ≤ G t ω i} := by
  have h1 : IsClosed {t : ℝ≥0 | σ ω ≤ t} := by
    induction σ ω using WithTop.recTopCoe with
    | top =>
      have h : {t : ℝ≥0 | (⊤ : WithTop ℝ≥0) ≤ t} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun t (ht : (⊤ : WithTop ℝ≥0) ≤ t) ↦
          WithTop.coe_ne_top (top_le_iff.mp ht)
      rw [h]
      exact isClosed_empty
    | coe r =>
      simp only [WithTop.coe_le_coe]
      exact isClosed_le continuous_const continuous_id
  have h2 : IsClosed {t : ℝ≥0 | ∃ i, 0 ≤ G t ω i} := by
    have h : {t : ℝ≥0 | ∃ i, 0 ≤ G t ω i} = ⋃ i, {t | 0 ≤ G t ω i} := by
      ext t
      simp
    rw [h]
    exact isClosed_iUnion_of_finite fun i ↦ isClosed_le continuous_const (hc i)
  exact h1.inter h2

omit mΩ in
/-- For continuous guards, the native event after `σ` is at most `s` exactly when some guard is
nonnegative at some time of `[σ, s]`. -/
theorem nativeTime_le_iff [Finite ι] {G : ℝ≥0 → Ω → ι → ℝ} {σ : Ω → WithTop ℝ≥0} {ω : Ω}
    (hc : ∀ i, Continuous fun t ↦ G t ω i) (s : ℝ≥0) :
    nativeTime G σ ω ≤ s ↔ ∃ t ≤ s, σ ω ≤ t ∧ ∃ i, 0 ≤ G t ω i := by
  classical
  by_cases h : ∃ t : ℝ≥0, σ ω ≤ t ∧ ∃ i, 0 ≤ G t ω i
  · simp only [nativeTime, h, ↓reduceIte, WithTop.coe_le_coe]
    constructor
    · intro hle
      exact ⟨_, hle, (isClosed_native hc).csInf_mem h (OrderBot.bddBelow _)⟩
    · rintro ⟨t, hts, ht⟩
      exact (csInf_le (OrderBot.bddBelow _)
        (show t ∈ {t : ℝ≥0 | σ ω ≤ t ∧ ∃ i, 0 ≤ G t ω i} from ht)).trans hts
  · simp only [nativeTime, h, ↓reduceIte, top_le_iff, WithTop.coe_ne_top, false_iff]
    rintro ⟨t, -, ht⟩
    exact h ⟨t, ht⟩

/-- **A continuous path is nonnegative at some time of `[x, s]` exactly when, for each `k`, it
exceeds `-1/(k+1)` at a time of the rational grid of `[0, s]` at or after `x`.** -/
theorem exists_native_iff_grid {φ : ℝ≥0 → ℝ} (hφ : Continuous φ) (x : WithTop ℝ≥0) (s : ℝ≥0) :
    (∃ t ≤ s, x ≤ t ∧ 0 ≤ φ t) ↔ x ≤ s ∧ ∀ k : ℕ, ∃ q : ℚ,
      x ≤ rationalGridTime s q ∧ -(1 / ((k : ℝ) + 1)) < φ (rationalGridTime s q) := by
  constructor
  · rintro ⟨t, hts, hxt, ht⟩
    refine ⟨hxt.trans (WithTop.coe_le_coe.mpr hts), fun k ↦ ?_⟩
    have hk : -(1 / ((k : ℝ) + 1)) < 0 := neg_neg_of_pos (by positivity)
    have hcont : Continuous fun y : ℝ ↦ φ (min y.toNNReal s) :=
      hφ.comp (continuous_real_toNNReal.min continuous_const)
    have hU : IsOpen {y : ℝ | -(1 / ((k : ℝ) + 1)) < φ (min y.toNNReal s)} :=
      isOpen_lt continuous_const hcont
    have htU : (t : ℝ) ∈ {y : ℝ | -(1 / ((k : ℝ) + 1)) < φ (min y.toNNReal s)} := by
      change _ < φ (min (t : ℝ).toNNReal s)
      rw [Real.toNNReal_coe, min_eq_left hts]
      exact hk.trans_le ht
    obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds (hU.mem_nhds htU)
      ⟨(t : ℝ) + 1, lt_add_one _⟩
    have hm1 : (t : ℝ) < ((t : ℝ) + u) / 2 := by linarith
    have hm2 : ((t : ℝ) + u) / 2 < u := by linarith
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open (hU.inter isOpen_Ioi)
      ⟨_, hsub ⟨hm1.le, hm2⟩, hm1⟩
    refine ⟨q, ?_, hq.1⟩
    have h1 : t ≤ (q : ℝ).toNNReal := by
      simpa using Real.toNNReal_le_toNNReal (le_of_lt (show (t : ℝ) < q from hq.2))
    exact hxt.trans (WithTop.coe_le_coe.mpr (le_min h1 hts))
  · rintro ⟨hxs, hk⟩
    obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hxs)
    have hrs : r ≤ s := WithTop.coe_le_coe.mp hxs
    obtain ⟨t, ht, hmax⟩ := (isCompact_Icc (a := r) (b := s)).exists_isMaxOn
      (Set.nonempty_Icc.mpr hrs) hφ.continuousOn
    refine ⟨t, ht.2, WithTop.coe_le_coe.mpr ht.1, not_lt.mp fun hneg ↦ ?_⟩
    obtain ⟨k, hk'⟩ := exists_nat_one_div_lt (neg_pos.mpr hneg)
    obtain ⟨q, hq1, hq2⟩ := hk k
    have hle : φ (rationalGridTime s q) ≤ φ t :=
      hmax ⟨WithTop.coe_le_coe.mp hq1, min_le_right _ _⟩
    linarith

/-- **The native event after a stopping time is a stopping time**, for guards with continuous
paths and adapted coordinates. -/
theorem isStoppingTime_nativeTime [Finite ι] {G : ℝ≥0 → Ω → ι → ℝ}
    (hG : ∀ i, StronglyAdapted ℱ fun t ω ↦ G t ω i) (hc : ∀ ω i, Continuous fun t ↦ G t ω i)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) : IsStoppingTime ℱ (nativeTime G σ) := by
  intro s
  have hset : {ω | nativeTime G σ ω ≤ s} = ⋃ i, ({ω | σ ω ≤ s} ∩ ⋂ k : ℕ, ⋃ q : ℚ,
      ({ω | σ ω ≤ rationalGridTime s q} ∩
        {ω | -(1 / ((k : ℝ) + 1)) < G (rationalGridTime s q) ω i})) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
    rw [nativeTime_le_iff (hc ω) s]
    constructor
    · rintro ⟨t, hts, hσt, i, hi⟩
      exact ⟨i, (exists_native_iff_grid (hc ω i) (σ ω) s).mp ⟨t, hts, hσt, hi⟩⟩
    · rintro ⟨i, hi⟩
      obtain ⟨t, hts, hσt, h⟩ := (exists_native_iff_grid (hc ω i) (σ ω) s).mpr hi
      exact ⟨t, hts, hσt, i, h⟩
  rw [hset]
  refine MeasurableSet.iUnion fun i ↦ (hσ s).inter
    (MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun q ↦ ?_)
  have hq : rationalGridTime s q ≤ s := min_le_right _ _
  have hm : Measurable[ℱ s] fun ω ↦ G (rationalGridTime s q) ω i :=
    ((hG i _).mono (ℱ.mono hq)).measurable
  have h1 : MeasurableSet[ℱ s] {ω | σ ω ≤ rationalGridTime s q} := ℱ.mono hq _ (hσ _)
  let : MeasurableSpace Ω := ℱ s
  exact h1.inter (measurableSet_lt measurable_const hm)

/-- **A stopping time delayed by a pause is a stopping time.** -/
theorem isStoppingTime_add_const {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (p : ℝ≥0) :
    IsStoppingTime ℱ fun ω ↦ τ ω + p := by
  intro s
  by_cases hps : p ≤ s
  · have hset : {ω | τ ω + p ≤ s} = {ω | τ ω ≤ (s - p : ℝ≥0)} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      induction τ ω using WithTop.recTopCoe with
      | top => simp only [WithTop.top_add, top_le_iff, WithTop.coe_ne_top, iff_self]
      | coe r =>
        rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
        exact (le_tsub_iff_right hps).symm
    rw [hset]
    exact ℱ.mono tsub_le_self _ (hτ _)
  · have hset : {ω | τ ω + p ≤ s} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      induction τ ω using WithTop.recTopCoe with
      | top => simp only [WithTop.top_add, top_le_iff, WithTop.coe_ne_top, not_false_eq_true]
      | coe r =>
        intro h
        rw [← WithTop.coe_add, WithTop.coe_le_coe] at h
        exact hps (le_add_self.trans h)
    rw [hset]
    exact @MeasurableSet.empty _ (ℱ s)

/-- **The native schedule**: event `0` is the first after time `0`, and event `n + 1` the first
after event `n` and one pause. -/
def nativeEvent (G : ℝ≥0 → Ω → ι → ℝ) (pause : ℝ≥0) : ℕ → Ω → WithTop ℝ≥0
  | 0 => nativeTime G fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)
  | n + 1 => nativeTime G fun ω ↦ nativeEvent G pause n ω + pause

/-- **Every event of a native schedule is a stopping time**, for guards with continuous paths and
adapted coordinates. -/
theorem isStoppingTime_nativeEvent [Finite ι] {G : ℝ≥0 → Ω → ι → ℝ}
    (hG : ∀ i, StronglyAdapted ℱ fun t ω ↦ G t ω i) (hc : ∀ ω i, Continuous fun t ↦ G t ω i)
    (pause : ℝ≥0) : ∀ n, IsStoppingTime ℱ (nativeEvent G pause n)
  | 0 => isStoppingTime_nativeTime hG hc (isStoppingTime_const ℱ 0)
  | n + 1 => isStoppingTime_nativeTime hG hc
      (isStoppingTime_add_const (isStoppingTime_nativeEvent hG hc pause n) pause)

/-- Two times that are below the same finite times are equal. -/
theorem eq_of_le_coe_iff {a b : WithTop ℝ≥0} (h : ∀ s : ℝ≥0, a ≤ s ↔ b ≤ s) : a = b := by
  refine le_antisymm ?_ ?_
  · induction b using WithTop.recTopCoe with
    | top => exact le_top
    | coe s => exact (h s).mpr le_rfl
  · induction a using WithTop.recTopCoe with
    | top => exact le_top
    | coe s => exact (h s).mp le_rfl

omit mΩ in
/-- **Guards that agree up to an event give the same event.** -/
theorem nativeTime_congr [Finite ι] {G G' : ℝ≥0 → Ω → ι → ℝ} {σ : Ω → WithTop ℝ≥0} {ω : Ω}
    (hc : ∀ i, Continuous fun t ↦ G t ω i) (hc' : ∀ i, Continuous fun t ↦ G' t ω i)
    (h : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ nativeTime G σ ω → G t ω = G' t ω) :
    nativeTime G' σ ω = nativeTime G σ ω := by
  refine eq_of_le_coe_iff fun s ↦ ?_
  rw [nativeTime_le_iff hc' s]
  constructor
  · rintro ⟨t, hts, hσt, i, hi⟩
    by_cases htτ : (t : WithTop ℝ≥0) ≤ nativeTime G σ ω
    · exact (nativeTime_le_iff hc s).mpr ⟨t, hts, hσt, i, by rwa [h t htτ]⟩
    · exact (not_le.mp htτ).le.trans (WithTop.coe_le_coe.mpr hts)
  · intro hle
    obtain ⟨t₀, ht₀⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
    obtain ⟨t, htt₀, hσt, i, hi⟩ := (nativeTime_le_iff hc t₀).mp ht₀.ge
    have htτ : (t : WithTop ℝ≥0) ≤ nativeTime G σ ω := ht₀ ▸ WithTop.coe_le_coe.mpr htt₀
    refine ⟨t, htt₀.trans (WithTop.coe_le_coe.mp (ht₀ ▸ hle)), hσt, i, ?_⟩
    rwa [← h t htτ]

end
end MindFormal
