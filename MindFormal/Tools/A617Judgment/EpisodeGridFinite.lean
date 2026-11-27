import MindFormal.Tools.A617Judgment.EpisodeGrid
set_option linter.style.header false

/-! Finite counting reconstructions recover the chronological order once
no two retained atoms occupy the same time bin. -/
namespace MindFormal.A617Judgment.Episodes.Clock
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem fold_counts_zero (L : List (I → I)) (s : I) (c : (I → I) → ℕ)
    (hc : ∀ m ∈ L, c m = 0) :
    L.foldl (fun state mark ↦ (mark^[c mark]) state) s = s := by
  induction L generalizing s with
  | nil => rfl
  | cons a L ih =>
    simp only [List.foldl_cons,hc a (List.mem_cons_self),Function.iterate_zero,id_eq]
    exact ih s (fun m hm ↦ hc m (List.mem_cons_of_mem _ hm))

theorem fold_counts_single (L : List (I → I)) (hL : L.Nodup)
    (m : I → I) (hm : m ∈ L) (s : I) :
    L.foldl (fun state mark ↦ (mark^[if mark = m then 1 else 0]) state) s = m s := by
  induction L generalizing s with
  | nil => simp at hm
  | cons a L ih =>
    have ha := List.nodup_cons.1 hL
    by_cases ham : a = m
    · subst a
      simp only [List.foldl_cons,ite_true,Function.iterate_one]
      exact fold_counts_zero L (m s) _ (fun b hb ↦ by
        have hbm : b ≠ m := by intro he; subst b; exact ha.1 hb
        exact ite_eq_right hbm)
    · simp only [List.foldl_cons,ite_eq_right ham,Function.iterate_zero,id_eq]
      exact ih ha.2 (List.mem_of_ne_of_mem (Ne.symm ham) hm) s

theorem sweep_zero (s : I) : sweep (fun _ ↦ 0) s = s :=
  fold_counts_zero _ s _ (fun _ _ ↦ rfl)

theorem sweep_single (m : I → I) (s : I) :
    sweep (fun mark ↦ if mark = m then 1 else 0) s = m s :=
  fold_counts_single _ (Finset.nodup_toList _) m (by simp) s

theorem gridFold_congr (c d : ℕ → (I → I) → ℕ) (initial : I) (n : ℕ)
    (hcd : ∀ k < n, c k = d k) : gridFold c initial n = gridFold d initial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gridFold,hcd n (Nat.lt_succ_self n),
      ih (fun k hk ↦ hcd k (Nat.lt_succ_of_lt hk))]

def eventCounts (events : List (ℕ × (I → I))) (k : ℕ) (m : I → I) : ℕ :=
  (events.map fun e ↦ if e.1 = k ∧ e.2 = m then 1 else 0).sum

theorem eventCounts_append (a b : List (ℕ × (I → I))) (k : ℕ) (m : I → I) :
    eventCounts (a ++ b) k m = eventCounts a k m + eventCounts b k m := by
  simp [eventCounts]

theorem eventCounts_zero (events : List (ℕ × (I → I))) (k : ℕ)
    (hc : ∀ e ∈ events, e.1 ≠ k) : eventCounts events k = fun _ ↦ 0 := by
  funext m
  induction events with
  | nil => rfl
  | cons e es ih =>
    simp only [eventCounts,List.map_cons,List.sum_cons]
    have he := hc e (List.mem_cons_self)
    have hi := ih (fun d hd ↦ hc d (List.mem_cons_of_mem _ hd))
    change (if e.1 = k ∧ e.2 = m then 1 else 0) + eventCounts es k m = 0
    rw [ite_eq_right (fun h ↦ he h.1),hi,zero_add]

def evolveLabels (initial : I) (events : List (ℕ × (I → I))) : I :=
  events.foldl (fun s e ↦ e.2 s) initial

theorem gridFold_events (initial : I) (n : ℕ) (events : List (ℕ × (I → I)))
    (horder : events.Pairwise (fun e f ↦ e.1 < f.1))
    (hbelow : ∀ e ∈ events, e.1 < n) :
    gridFold (eventCounts events) initial n = evolveLabels initial events := by
  induction n generalizing events with
  | zero =>
    have he : events = [] := List.eq_nil_iff_forall_not_mem.2 fun e he ↦
      Nat.not_lt_zero _ (hbelow e he)
    subst events
    rfl
  | succ n ih =>
    rcases List.eq_nil_or_concat' events with he | ⟨a,e,rfl⟩
    · subst events
      have hz : eventCounts ([] : List (ℕ × (I → I))) = fun _ _ ↦ 0 := rfl
      rw [gridFold,hz,sweep_zero]
      exact ih [] (by simp) (by simp)
    · have hs := List.pairwise_append.1 horder
      have hea (f) (hf : f ∈ a) : f.1 < e.1 := hs.2.2 f hf e (by simp)
      have hen : e.1 ≤ n := Nat.le_of_lt_succ (hbelow e (by simp))
      by_cases he : e.1 < n
      · have hb (f) (hf : f ∈ a ++ [e]) : f.1 < n := by
          rcases List.mem_append.1 hf with hf | hf
          · exact (hea f hf).trans he
          · have hfe : f = e := List.mem_singleton.1 hf
            exact hfe ▸ he
        rw [gridFold,eventCounts_zero _ n (fun f hf ↦ (hb f hf).ne),sweep_zero]
        exact ih _ horder hb
      · have hen' : e.1 = n := Nat.le_antisymm hen (Nat.le_of_not_gt he)
        have hba (f) (hf : f ∈ a) : f.1 < n := hen' ▸ hea f hf
        have hc : ∀ k < n, eventCounts (a ++ [e]) k = eventCounts a k := by
          intro k hk
          funext m
          rw [eventCounts_append]
          have hne : e.1 ≠ k := hen' ▸ (Nat.ne_of_gt hk)
          simp [eventCounts,hne]
        have hcn : eventCounts (a ++ [e]) n =
            fun m ↦ if m = e.2 then 1 else 0 := by
          funext m
          rw [eventCounts_append,congrFun
            (eventCounts_zero a n (fun f hf ↦ (hba f hf).ne)) m]
          simp [eventCounts,hen',eq_comm]
        rw [gridFold,hcn,sweep_single,gridFold_congr _ _ initial n hc,ih a hs.1 hba]
        simp [evolveLabels,List.foldl_append]

end
end MindFormal.A617Judgment.Episodes.Clock
