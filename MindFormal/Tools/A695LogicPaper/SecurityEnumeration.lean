import MindFormal.Tools.SecurityGrid.Enumeration

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.SecurityProgram
open scoped BigOperators

/-- Literal base-Q+1 counter traversal, including rejected tuples. The
table arithmetic below is evaluated on these data rather than chosen from
an existential security optimizer. -/
def counterTuples (Q : ℕ) : (m : ℕ) → List (Fin m → ℕ)
  | 0 => [Fin.elim0]
  | m+1 => (List.range (Q+1)).flatMap fun a ↦
      (counterTuples Q m).map (Fin.cons a)

theorem mem_counterTuples (Q m : ℕ) (u : Fin m → ℕ) :
    u ∈ counterTuples Q m ↔ ∀ i,u i ≤ Q := by
  induction m with
  | zero => simp [counterTuples,Subsingleton.elim u Fin.elim0]
  | succ m ih =>
    constructor
    · intro h i
      obtain ⟨a,ha,hw⟩ := List.mem_flatMap.mp h
      obtain ⟨v,hv,he⟩ := List.mem_map.mp hw
      rw [← he]
      cases i using Fin.cases with
      | zero => simpa using Nat.le_of_lt_succ (List.mem_range.mp ha)
      | succ i => simpa using (ih v).mp hv i
    · intro h
      apply List.mem_flatMap.mpr
      refine ⟨u 0,List.mem_range.mpr (Nat.lt_succ_of_le (h 0)),?_⟩
      exact List.mem_map.mpr ⟨Fin.tail u,(ih _).mpr (fun i ↦ h i.succ),
        Fin.cons_self_tail u⟩

theorem counterTuples_length (Q m : ℕ) :
    (counterTuples Q m).length=(Q+1)^m := by
  induction m with
  | zero => simp [counterTuples]
  | succ m ih => simp [counterTuples,List.length_flatMap,ih,pow_succ,Nat.mul_comm]

variable {m n Q : ℕ}

def columnSum (pay : Fin (m+1) → Fin (n+1) → ℚ) (u : Fin (m+1) → ℕ)
    (b : Fin (n+1)) : ℚ := ∑ i,(u i : ℚ)*pay i b

def minimumColumn (pay : Fin (m+1) → Fin (n+1) → ℚ)
    (u : Fin (m+1) → ℕ) : ℚ :=
  Finset.univ.inf' Finset.univ_nonempty (columnSum pay u)

def firstCounts (m Q : ℕ) : Fin (m+1) → ℕ := Fin.cons Q (fun _ ↦ 0)

theorem firstCounts_sum (m Q : ℕ) : ∑ i,firstCounts m Q i=Q := by
  simp [firstCounts,Fin.sum_univ_succ]

/-- Strict improvement retains the first encountered maximizer. The
sum test rejects a counter tuple; no admissible candidate is pruned. -/
def keepBetter (pay : Fin (m+1) → Fin (n+1) → ℚ) (Q : ℕ)
    (best trial : Fin (m+1) → ℕ) : Fin (m+1) → ℕ :=
  if (∑ i,trial i)=Q ∧ minimumColumn pay best < minimumColumn pay trial
  then trial else best

def optimize (pay : Fin (m+1) → Fin (n+1) → ℚ) (Q : ℕ) : Fin (m+1) → ℕ :=
  (counterTuples Q (m+1)).foldl (keepBetter pay Q) (firstCounts m Q)

theorem keepBetter_admissible (pay : Fin (m+1) → Fin (n+1) → ℚ)
    (Q : ℕ) (best trial : Fin (m+1) → ℕ) (hb : ∑ i,best i=Q) :
    ∑ i,keepBetter pay Q best trial i=Q := by
  unfold keepBetter
  split_ifs with h
  · exact h.1
  · exact hb

theorem keepBetter_monotone (pay : Fin (m+1) → Fin (n+1) → ℚ)
    (Q : ℕ) (best trial : Fin (m+1) → ℕ) :
    minimumColumn pay best ≤ minimumColumn pay (keepBetter pay Q best trial) := by
  unfold keepBetter
  split_ifs with h
  · exact h.2.le
  · exact le_rfl

theorem keepBetter_trial (pay : Fin (m+1) → Fin (n+1) → ℚ)
    (Q : ℕ) (best trial : Fin (m+1) → ℕ) (ht : ∑ i,trial i=Q) :
    minimumColumn pay trial ≤ minimumColumn pay (keepBetter pay Q best trial) := by
  unfold keepBetter
  split_ifs with h
  · exact le_rfl
  · exact le_of_not_gt (fun hlt ↦ h ⟨ht,hlt⟩)

theorem fold_admissible (pay : Fin (m+1) → Fin (n+1) → ℚ) (Q : ℕ)
    (xs : List (Fin (m+1) → ℕ)) (best : Fin (m+1) → ℕ) (hb : ∑ i,best i=Q) :
    ∑ i,(xs.foldl (keepBetter pay Q) best) i=Q := by
  induction xs generalizing best with
  | nil => exact hb
  | cons a xs ih => exact ih _ (keepBetter_admissible pay Q best a hb)

theorem fold_monotone (pay : Fin (m+1) → Fin (n+1) → ℚ) (Q : ℕ)
    (xs : List (Fin (m+1) → ℕ)) (best : Fin (m+1) → ℕ) :
    minimumColumn pay best ≤ minimumColumn pay (xs.foldl (keepBetter pay Q) best) := by
  induction xs generalizing best with
  | nil => exact le_rfl
  | cons a xs ih => exact (keepBetter_monotone pay Q best a).trans (ih _)

theorem fold_dominates (pay : Fin (m+1) → Fin (n+1) → ℚ) (Q : ℕ)
    (xs : List (Fin (m+1) → ℕ)) (best trial : Fin (m+1) → ℕ)
    (ht : trial ∈ xs) (hs : ∑ i,trial i=Q) :
    minimumColumn pay trial ≤ minimumColumn pay (xs.foldl (keepBetter pay Q) best) := by
  induction xs generalizing best with
  | nil => simp at ht
  | cons a xs ih =>
    rcases List.mem_cons.mp ht with he | ht
    · subst a
      exact (keepBetter_trial pay Q best trial hs).trans (fold_monotone pay Q xs _)
    · exact ih _ ht

/-- The algorithm returns a normalized count vector and dominates every
grid candidate. Its only inputs are the represented table and denominator. -/
theorem optimize_spec (pay : Fin (m+1) → Fin (n+1) → ℚ) (Q : ℕ) :
    (∑ i,optimize pay Q i)=Q ∧
      ∀ u : Fin (m+1) → ℕ,(∑ i,u i)=Q →
        minimumColumn pay u ≤ minimumColumn pay (optimize pay Q) := by
  refine ⟨fold_admissible pay Q _ _ (firstCounts_sum m Q),?_⟩
  intro u hu
  apply fold_dominates pay Q (counterTuples Q (m+1)) (firstCounts m Q) u ?_ hu
  apply (mem_counterTuples Q (m+1) u).mpr
  intro i
  rw [← hu]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

def computedGrid (pay : Fin (m+1) → Fin (n+1) → ℚ) (Q : ℕ) :
    MindFormal.Security.Grid m Q := ⟨optimize pay Q,(optimize_spec pay Q).1⟩

theorem minimumColumn_cast (pay : Fin (m+1) → Fin (n+1) → ℚ)
    (u : Fin (m+1) → ℕ) :
    (minimumColumn pay u : ℝ)=
      MindFormal.Security.worst (fun i b ↦ (pay i b : ℝ)) (fun i ↦ (u i : ℝ)) := by
  unfold minimumColumn MindFormal.Security.worst columnSum
  rw [Finset.apply_inf'_eq_inf'_comp _ _ Rat.cast_min]
  congr 1
  funext b
  simp [MindFormal.Security.column]

/-- Exact rational arithmetic computes the optimizer; the real-valued
proof reuses only the already verified TV rounding estimate. -/
theorem computedGrid_dominates (pay : Fin (m+1) → Fin (n+1) → ℚ)
    (hQ : 1 ≤ Q) (u : MindFormal.Security.Grid m Q) :
    MindFormal.Security.worst (fun i b ↦ (pay i b : ℝ)) (MindFormal.Security.gridMixture u) ≤
      MindFormal.Security.worst (fun i b ↦ (pay i b : ℝ))
        (MindFormal.Security.gridMixture (computedGrid pay Q)) := by
  have hq : (0 : ℝ)<Q := by exact_mod_cast (show 0<Q by omega)
  have hs := (optimize_spec pay Q).2 u.val u.property
  have hsR : (minimumColumn pay u.val : ℝ) ≤ (minimumColumn pay (optimize pay Q) : ℝ) :=
    Rat.cast_le.mpr hs
  rw [minimumColumn_cast,minimumColumn_cast] at hsR
  apply (MindFormal.Security.le_worst_iff _ _ _).mpr
  intro b
  have hh := hsR.trans (MindFormal.Security.worst_le
    (fun i b ↦ (pay i b : ℝ)) (fun i ↦ (optimize pay Q i : ℝ)) b)
  have hleft :
      MindFormal.Security.worst (fun i b ↦ (pay i b : ℝ)) (fun i ↦ (u.val i : ℝ))=
        (Q : ℝ)*MindFormal.Security.worst (fun i b ↦ (pay i b : ℝ))
          (MindFormal.Security.gridMixture u) := by
    unfold MindFormal.Security.worst
    rw [Finset.apply_inf'_eq_inf'_comp _ (fun x : ℝ ↦ (Q : ℝ)*x)
      (fun x y ↦ mul_min_of_nonneg x y hq.le)]
    congr 1
    funext c
    simp only [Function.comp_apply,MindFormal.Security.column,
      MindFormal.Security.gridMixture,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp
  rw [hleft] at hh
  change _ ≤ ∑ i,(optimize pay Q i : ℝ)/(Q : ℝ)*(pay i b : ℝ)
  have hh' := (div_le_div_of_nonneg_right hh hq.le)
  rw [mul_div_cancel_left₀ _ hq.ne'] at hh'
  convert hh' using 1
  unfold MindFormal.Security.column
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem computed_security (pay : Fin (m+1) → Fin (n+1) → ℚ)
    (hQ : 1 ≤ Q) {R : ℝ} (hR : 0 ≤ R)
    (oscillation : ∀ b i j,|(pay i b : ℝ)-pay j b| ≤ R) :
    MindFormal.Security.value (fun i b ↦ (pay i b : ℝ))-R*((m : ℝ)/(Q : ℝ)) ≤
      MindFormal.Security.worst (fun i b ↦ (pay i b : ℝ))
        (MindFormal.Security.gridMixture (computedGrid pay Q)) := by
  have h := MindFormal.Security.enumeration_security
    (fun i b ↦ (pay i b : ℝ)) hQ R hR oscillation
  exact h.trans (computedGrid_dominates pay hQ
    (MindFormal.Security.enumerated (Q := Q) (fun i b ↦ (pay i b : ℝ))))

end MindFormal.A695LogicPaper.SecurityProgram
