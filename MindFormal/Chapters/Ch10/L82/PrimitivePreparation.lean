import MindFormal.Chapters.Ch10.L82.PrimitiveDelivery
import MindFormal.Equations.NativeComparison

set_option linter.style.header false
set_option linter.style.whitespace false

/-! One nonempty positive-parameter CR0 ordinary family and its common
prepared start. The start values are arbitrary finite real coordinates.
Preparation is declared source E, not a claim of learning the local table.
Only the initial native mark is proved here; later paper scans still need
their own continuing complete-operation certificate. -/
namespace MindFormal.Logic.L82.Paper
noncomputable section
open Set
open scoped NNReal

def preparedRowRadius (n : ℕ) : ℝ := 1/(128*(n+4))
def preparedReadScale (n : ℕ) : ℝ := 1/(8192*(n+4))

def preparedPresence (n : ℕ) : ℝ :=
  min (activityRoom (n+4)/(16*(n+4)))
    (preparedRowRadius n*rowDecayRoom (n+4)/(96*(n+4)))

theorem prepared_radius_positive (n : ℕ) : 0<preparedRowRadius n := by
  unfold preparedRowRadius
  positivity

theorem prepared_radius_bound (n : ℕ) : preparedRowRadius n ≤ 1/(64*(n+4)) := by
  unfold preparedRowRadius
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [show (0:ℝ) ≤ n by positivity]

theorem prepared_read_scale_bounds (n : ℕ) :
    0<preparedReadScale n ∧ preparedReadScale n ≤ 1/(4096*(n+4)) := by
  unfold preparedReadScale
  constructor
  · positivity
  · apply one_div_le_one_div_of_le (by positivity)
    nlinarith [show (0:ℝ) ≤ n by positivity]

theorem prepared_presence_bounds (n : ℕ) :
    0<preparedPresence n ∧
      preparedPresence n ≤ activityRoom (n+4)/(16*(n+4)) ∧
      preparedPresence n ≤ preparedRowRadius n*rowDecayRoom (n+4)/(96*(n+4)) := by
  have hn : (4:ℝ) ≤ n+4 := by exact_mod_cast (show 4 ≤ n+4 by omega)
  have hm := (room_bounds hn).1
  have hd := (decay_room_bounds hn).1
  have hK := prepared_radius_positive n
  exact ⟨lt_min (by positivity) (by positivity),min_le_left _ _,min_le_right _ _⟩

def fixedParameters (n : ℕ) : ComputationalParameters (n+4) where
  size := by omega
  ν := 20
  χ := preparedReadScale n
  c := preparedPresence n
  σ := ordinaryNoise (n+4) (preparedRowRadius n)
  ν_lower := le_rfl
  χ_pos := (prepared_read_scale_bounds n).1
  c_pos := (prepared_presence_bounds n).1
  σ_pos := ordinary_noise_positive
    (by exact_mod_cast (show 4 ≤ n+4 by omega)) (prepared_radius_positive n)
  κ := paperDelivery n
  κ_nonnegative := paper_delivery_nonnegative n

/-- The amplitude depends on the final finite cap and the one repertoire
size, before any program query/profile is selected. Value noise is positive
as well; no bound on the moving values is part of the preparation. -/
theorem fixed_noise_price (n : ℕ) :
    ordinaryFailurePrice (n+4) (preparedRowRadius n)<(1:ℝ)/(51200*primitiveCap) :=
  ordinary_failure_price (by exact_mod_cast (show 4 ≤ n+4 by omega)) (prepared_radius_positive n)

def preparedActivity (n : ℕ) (i : Fin (n+4)) : ℝ :=
  if i=0 then 7/10 else 3*activityRoom (n+4)/2

def preparedStart (n : ℕ) (v : Fin (n+4) → PageFamily.Values) :
    PhysicalState (n+4) 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl _ => 0
    | .inr (.inl i) => preparedActivity n i
    | .inr (.inr (.inl (i,b,t))) => v i b t
    | .inr (.inr (.inr _)) => 0,
    by constructor
       · intro i
         change 0 ≤ preparedActivity n i
         unfold preparedActivity
         split_ifs
         · norm_num
         · have hm := (room_bounds (by exact_mod_cast (show 4 ≤ n+4 by omega) : (4:ℝ) ≤ n+4)).1
           positivity
       · intro _ _
         exact le_rfl⟩

theorem prepared_activity_bounds (n : ℕ) (i : Fin (n+4)) :
    3*activityRoom (n+4)/2 ≤ preparedActivity n i ∧ preparedActivity n i ≤ 11/10 := by
  have hm := room_bounds (by exact_mod_cast (show 4 ≤ n+4 by omega) : (4:ℝ) ≤ n+4)
  unfold preparedActivity
  split_ifs <;> constructor <;> linarith [hm.1,hm.2]

theorem prepared_all_fields (n : ℕ) (v : Fin (n+4) → PageFamily.Values) :
    (∀ i,3*activityRoom (n+4)/2 ≤ mindActivity (preparedStart n v).val i ∧
      mindActivity (preparedStart n v).val i ≤ 11/10) ∧
    (∀ i l,mindTrace (preparedStart n v).val i l∈Icc (0:ℝ) 2) ∧
    (∀ i j,|mindRelation (preparedStart n v).val i j| ≤ preparedRowRadius n) ∧
    (∀ i b t,mindValue (preparedStart n v).val i b t=v i b t) := by
  refine ⟨prepared_activity_bounds n,
    fun _ _ ↦ ⟨le_rfl,by change (0:ℝ) ≤ 2; norm_num⟩,?_,fun _ _ _ ↦ rfl⟩
  intro i j
  change |(0:ℝ)| ≤ preparedRowRadius n
  simpa only [abs_zero] using (prepared_radius_positive n).le

theorem prepared_scores (n : ℕ) (v : Fin (n+4) → PageFamily.Values)
    (c : Bool) (i : Fin (n+4)) :
    (fixedParameters n).mind.reads.scores c (preparedStart n v) i=
      PageFamily.score (preparedReadScale n) (preparedActivity n i,v i) := by
  cases c <;> rfl

theorem prepared_score_margins (n : ℕ) (v : Fin (n+4) → PageFamily.Values) (c : Bool) :
    (40/100:ℝ)<(fixedParameters n).mind.reads.scores c (preparedStart n v) 0 ∧
      ∀ i : Fin (n+4),i≠0 →
        (fixedParameters n).mind.reads.scores c (preparedStart n v) i<13/100 := by
  have hn : (4:ℝ) ≤ n+4 := by exact_mod_cast (show 4 ≤ n+4 by omega)
  have hχ := prepared_read_scale_bounds n
  have hc := (le_div_iff₀ (by positivity : (0:ℝ)<4096*(n+4))).mp hχ.2
  have hχb : preparedReadScale n ≤ 1/16384 := by nlinarith [hχ.1]
  have hm := room_bounds hn
  constructor
  · rw [prepared_scores]
    simp only [preparedActivity,ite_true]
    have he := (abs_lt.mp (PageFamily.score_error hχ.1
      (preparedActivity n 0,v 0))).1
    simp only [preparedActivity,ite_true] at he
    linarith
  · intro i hi
    rw [prepared_scores]
    have he := (abs_lt.mp (PageFamily.score_error hχ.1
      (preparedActivity n i,v i))).2
    rw [preparedActivity,ite_eq_right hi] at he ⊢
    dsimp only at he
    linarith

/-- Native maximum-score selection, with finite label priority only
for equal scores. Values are not reset to make the first mark qualify. -/
theorem prepared_initial_act (n : ℕ) (v : Fin (n+4) → PageFamily.Values)
    (P : PhysicalGlobalData (n+4) 2 Unit Unit)
    (hstart : P.start=preparedStart n v)
    (hreads : P.reads=(fixedParameters n).mind.reads) (H : ℝ≥0) (c : Bool) :
    ((P.native H c).search 0).event=some (0,0) := by
  have hp : P.realPath 0=preparedStart n v := by
    apply Subtype.ext
    exact (physicalGlobal_state_zero P).trans (congrArg Subtype.val hstart)
  have hm := prepared_score_margins n v c
  have hguard : 0 ≤ P.reads.guards c (P.realPath 0) 0 := by
    rw [hp,hreads]
    cases c with
    | false =>
      change 0 ≤ (fixedParameters n).mind.reads.scores false (preparedStart n v) 0-3/10
      linarith [hm.1]
    | true =>
      change 0 ≤ min (preparedActivity n 0-1/5)
        ((fixedParameters n).mind.reads.scores true (preparedStart n v) 0-1/4)
      apply le_min
      · norm_num [preparedActivity]
      · linarith [hm.1]
  apply (native_event_iff ((P.native H c).search 0) 0).2
  refine ⟨?_,H.coe_nonneg,hguard,?_,?_,?_⟩
  · rw [(P.native H c).initial_release]
  · intro s hs hs0 j
    rw [(P.native H c).initial_release] at hs
    exact False.elim (not_lt_of_ge hs hs0)
  · intro j _
    rw [hp,hreads]
    by_cases hj : j=0
    · subst j
      exact le_rfl
    · exact (hm.2 j hj).le.trans (by linarith [hm.1])
  · intro j _ _
    exact Fin.zero_le j

end
end MindFormal.Logic.L82.Paper
