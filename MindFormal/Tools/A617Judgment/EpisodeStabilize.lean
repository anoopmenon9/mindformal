import MindFormal.Tools.A617Judgment.EpisodeCounts
import MindFormal.Tools.A617Judgment.EpisodeBins
import MindFormal.Tools.A617Judgment.EpisodeJumpSum
set_option linter.style.header false

/-! Finite-grid world reconstructions stabilize to the actual clock
schedule. Every count in the reconstruction is an actual Poisson count. -/
namespace MindFormal.A617Judgment.Episodes.Clock
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open LevyStochCalc.Poisson
open scoped NNReal ENNReal
variable {I : Type*}

open Classical in
def listCounts (events : List (FiniteJumps.Event I)) (T : ℝ) (n k : ℕ) (m : I → I) : ℕ :=
  (events.map fun e ↦ if e ∈ bin T n k ×ˢ {m} then 1 else 0).sum

open Classical in
theorem cast_count {α : Type*} (L : List α) (p : α → Prop) :
    (((L.map fun e ↦ if p e then 1 else 0).sum : ℕ) : ℝ≥0∞) =
      (L.map fun e ↦ if p e then (1 : ℝ≥0∞) else 0).sum := by
  classical
  induction L with
  | nil => simp
  | cons e L ih =>
    by_cases he : p e <;> simp [he,ih]

variable [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]

omit [Fintype I] [DecidableEq I] in
theorem binCount_schedule [Finite I] (q : ℝ≥0) (ρ : Measure (I → I)) [IsProbabilityMeasure ρ]
    (ω : Space (I → I)) (hω : Good ω) {T : ℝ} (hT : 0 ≤ T) {K : ℕ}
    (hTK : T < K) {n k : ℕ} (hk : k < n) (m : I → I) :
    binCount (randomMeasure q ρ) T n k m ω = listCounts (schedule ω K) T n k m := by
  classical
  have he := superposition_apply_schedule ω hω hTK (bin T n k ×ˢ {m})
    (measurableSet_Ioc.prod (measurableSet_singleton m))
    (Set.prod_mono (bin_subset_past hT hk) (Set.subset_univ _))
  change ⌊(superposition ω (bin T n k ×ˢ {m})).toReal⌋₊ = _
  rw [he,← cast_count]
  simp only [ENNReal.toReal_natCast,Nat.floor_natCast,listCounts]
  congr 1
  apply List.map_congr_left
  intro e _
  split_ifs <;> rfl

omit [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem listCounts_filter (events : List (FiniteJumps.Event I)) {T : ℝ} (hT : 0 ≤ T)
    {n k : ℕ} (hk : k < n) (m : I → I) :
    listCounts (events.filter (fun e ↦ decide (e.1 ≤ T))) T n k m =
      listCounts events T n k m := by
  classical
  induction events with
  | nil => rfl
  | cons e es ih =>
    by_cases he : e.1 ≤ T
    · simp only [List.filter_cons,decide_eq_true_eq,he,ite_true]
      change (if e ∈ bin T n k ×ˢ {m} then 1 else 0) +
        listCounts (es.filter (fun e ↦ decide (e.1 ≤ T))) T n k m =
        (if e ∈ bin T n k ×ˢ {m} then 1 else 0) + listCounts es T n k m
      rw [ih]
    · have hn : e ∉ bin T n k ×ˢ {m} := by
        intro hh
        exact he (bin_subset_past hT hk hh.1)
      simp only [List.filter_cons,decide_eq_true_eq,he,ite_false]
      change listCounts (es.filter (fun e ↦ decide (e.1 ≤ T))) T n k m =
        (if e ∈ bin T n k ×ˢ {m} then 1 else 0) + listCounts es T n k m
      rw [ih,ite_eq_right hn,zero_add]

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem eventCounts_labels (events : List (FiniteJumps.Event I))
    {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    (ht : ∀ e ∈ events, e.1 ∈ Ioc 0 T) (k : ℕ) (m : I → I) :
    eventCounts (events.map (fun e ↦ (binLabel T n e.1,e.2))) k m =
      listCounts events T n k m := by
  classical
  unfold eventCounts listCounts
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  have hh := binLabel_eq_iff (k := k) hT hn (ht e he)
  have hi : (binLabel T n e.1 = k ∧ e.2 = m) ↔ e ∈ bin T n k ×ˢ {m} := by
    simpa only [Set.mem_prod,Set.mem_singleton_iff] using and_congr_left (fun _ ↦ hh)
  simp only [Function.comp_apply,propext hi]
  split_ifs <;> rfl

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem gridFold_listCounts (events : List (FiniteJumps.Event I)) (initial : I)
    {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    (ht : ∀ e ∈ events, e.1 ∈ Ioc 0 T)
    (hs : events.Pairwise (fun e f ↦ e.1 < f.1))
    (hgap : ∀ e ∈ events, ∀ f ∈ events, e.1 < f.1 → T / n < f.1 - e.1) :
    gridFold (fun k m ↦ listCounts events T n k m) initial n =
      FiniteJumps.evolve initial events := by
  classical
  let labels := events.map (fun e ↦ (binLabel T n e.1,e.2))
  have hl : labels.Pairwise (fun e f ↦ e.1 < f.1) := by
    apply List.pairwise_map.2
    apply hs.imp_of_mem
    intro e f he hf hef
    exact binLabel_lt hT hn (ht e he) (ht f hf) (hgap e he f hf hef)
  have hb : ∀ e ∈ labels, e.1 < n := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.1 he
    exact (binLabel_spec hn (ht f hf)).1
  have hc : (fun k m ↦ listCounts events T n k m) = eventCounts labels := by
    funext k m
    exact (eventCounts_labels events hT hn ht k m).symm
  rw [hc,gridFold_events initial n labels hl hb]
  simp only [evolveLabels,labels,FiniteJumps.evolve,List.foldl_map]

theorem gridWorld_eventually (q : ℝ≥0) (ρ : Measure (I → I)) [IsProbabilityMeasure ρ]
    (ω : Space (I → I)) (hω : Simple ω) (initial : I) {T : ℝ} (hT : 0 < T)
    {K : ℕ} (hTK : T < K) :
    ∀ᶠ n in atTop, gridWorld (randomMeasure q ρ) T (n+1) initial ω =
      world ω K initial T := by
  classical
  let events := (schedule ω K).filter (fun e ↦ decide (e.1 ≤ T))
  have ht : ∀ e ∈ events, e.1 ∈ Ioc 0 T := by
    intro e he
    have hh := List.mem_filter.1 he
    exact ⟨schedule_positive ω hω K e hh.1,of_decide_eq_true hh.2⟩
  have hs : events.Pairwise (fun e f ↦ e.1 < f.1) := (schedule_strict ω hω K).filter _
  filter_upwards [bins_eventually_separate events T] with n hn
  unfold gridWorld
  have hc : ∀ k < n+1, (fun m ↦ binCount (randomMeasure q ρ) T (n+1) k m ω) =
      (fun m ↦ listCounts events T (n+1) k m) := by
    intro k hk
    funext m
    rw [binCount_schedule q ρ ω hω.1 hT.le hTK hk m]
    exact (listCounts_filter _ hT.le hk m).symm
  rw [gridFold_congr _ _ initial (n+1) hc,
    gridFold_listCounts events initial hT (Nat.succ_pos n) ht hs hn]
  exact FiniteJumps.evolve_filter initial (schedule ω K) T

theorem nativeWorld_eq (q : ℝ≥0) (ρ : Measure (I → I)) [IsProbabilityMeasure ρ]
    (ω : Space (I → I)) (hω : Simple ω) (initial : I) {T : ℝ} (hT : 0 < T)
    {K : ℕ} (hTK : T < K) :
    nativeWorld (randomMeasure q ρ) initial T ω = world ω K initial T := by
  classical
  unfold nativeWorld
  rw [ite_eq_right (not_le.mpr hT)]
  exact eventualValue_of_eventually initial _ (gridWorld_eventually q ρ ω hω initial hT hTK)

end
end MindFormal.A617Judgment.Episodes.Clock
