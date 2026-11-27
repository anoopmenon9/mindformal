import MindFormal.Chapters.Ch11.A630PaperPrograms.TM2.Family
import MindFormal.Equations.NativeComparison

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A630TM2
noncomputable section
open Set Logic.L82.Paper
open scoped NNReal BigOperators

def delivery (N : ℕ) : (Fin N → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun u b := ∑ i, (if b = 0 then 1 else
    1 + ((i.val : ℝ) + 1) / (N + 1)) * u i
  map_add' u v := by
    funext b
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    funext b
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem delivery_nonnegative (N : ℕ) (u : Fin N → ℝ) (hu : 0 ≤ u) :
    0 ≤ delivery N u := by
  intro b
  change 0 ≤ ∑ i, (if b = 0 then 1 else
    1 + ((i.val : ℝ) + 1) / (N + 1)) * u i
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg _ (hu i)
  split_ifs <;> positivity

def fixedParameters (n : ℕ) : Parameters (n + 4) where
  size := by omega
  ν := 20
  χ := preparedReadScale n
  c := preparedPresence n
  σ := fixedNoise n
  ν_lower := le_rfl
  χ_pos := (prepared_read_scale_bounds n).1
  c_pos := (prepared_presence_bounds n).1
  σ_pos := fixed_noise_positive n
  κ := delivery (n + 4)
  κ_nonnegative := delivery_nonnegative (n + 4)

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
    (64/100:ℝ)<(fixedParameters n).mind.reads.scores c (preparedStart n v) 0 ∧
      ∀ i : Fin (n+4),i≠0 →
        (fixedParameters n).mind.reads.scores c (preparedStart n v) i<12/100 := by
  have hn : (4:ℝ) ≤ n+4 := by exact_mod_cast (show 4 ≤ n+4 by omega)
  have hχ := prepared_read_scale_bounds n
  have hc := (le_div_iff₀ (by positivity : (0:ℝ)<1024*(n+4))).mp hχ.2
  have hχb : preparedReadScale n ≤ 1/4096 := by nlinarith [hχ.1]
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
      change 0 ≤ (fixedParameters n).mind.reads.scores false (preparedStart n v) 0-2/5
      linarith [hm.1]
    | true =>
      change 0 ≤ min (preparedActivity n 0-1/5)
        ((fixedParameters n).mind.reads.scores true (preparedStart n v) 0-3/10)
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
end MindFormal.A630TM2
