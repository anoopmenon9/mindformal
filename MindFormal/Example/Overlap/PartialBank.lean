import MindFormal.Example.Overlap.WritingWindow
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The deterministic partial desired matrix during the prescribed
lexicographic program. These are comparison functions, never assigned states. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set
attribute [local instance] Classical.decEq Classical.propDecidable

def program (B : Bank) (ks : List (Fin 324)) : List Stage :=
  ks.flatMap (edgeStages B)++[primeStage 16,cooldown]

def edgeWeight (B : Bank) (k l : Fin 324) : ℝ := if l = k then B.weight k else 0

def partialBank (B : Bank) : List (Fin 324) → ℝ → Fin 324 → ℝ
  | [], _, _ => 0
  | k::ks, t, l => if t ≤ L then 0 else if t ≤ L+h0 then
      edgeWeight B k l*((t-L)/h0) else
      edgeWeight B k l+partialBank B ks (t-(L+h0)) l

theorem edge_weight_nonnegative (B : Bank) (k l : Fin 324) : 0 ≤ edgeWeight B k l := by
  dsimp [edgeWeight]
  split_ifs
  · exact B.nonnegative k
  · exact le_rfl

theorem pulse_rate_eq (B : Bank) (k l : Fin 324) :
    pulseRate B k (receiver l) (sender l) = edgeWeight B k l/h0 := by
  have he : receiver l = receiver k ∧ sender l = sender k ↔ l = k := by
    constructor
    · rintro ⟨hi,hj⟩
      rw [← edge_encode l,hi,hj,edge_encode]
    · rintro rfl
      exact ⟨rfl,rfl⟩
  simp only [pulseRate,he,edgeWeight]
  split_ifs <;> simp

theorem partial_bank_bounds (B : Bank) (ks : List (Fin 324)) (t : ℝ) (l : Fin 324) :
    0 ≤ partialBank B ks t l ∧ partialBank B ks t l ≤ (ks.map (fun k ↦ edgeWeight B k l)).sum := by
  induction ks generalizing t with
  | nil => simp [partialBank]
  | cons k ks ih =>
    have hk := edge_weight_nonnegative B k l
    have hs : 0 ≤ (ks.map (fun k ↦ edgeWeight B k l)).sum := by
      exact List.sum_nonneg (by intro x hx; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx; exact edge_weight_nonnegative B j l)
    simp only [partialBank,List.map_cons,List.sum_cons]
    split_ifs with h1 h2
    · exact ⟨le_rfl,by linarith⟩
    · have htime : 0 ≤ (t-L)/h0 ∧ (t-L)/h0 ≤ 1 := by
        constructor
        · exact div_nonneg (by linarith) h0_pos.le
        · apply (div_le_one h0_pos).mpr
          linarith
      exact ⟨mul_nonneg hk htime.1,by nlinarith⟩
    · have hh := ih (t-(L+h0))
      exact ⟨add_nonneg hk hh.1,add_le_add le_rfl hh.2⟩

theorem edge_sum (B : Bank) (ks : List (Fin 324)) (hn : ks.Nodup) (l : Fin 324) :
    (ks.map (fun k ↦ edgeWeight B k l)).sum = if l ∈ ks then B.weight l else 0 := by
  rw [← List.sum_toFinset (fun k ↦ edgeWeight B k l) hn]
  simp [edgeWeight]

theorem partial_bank_capped (B : Bank) (ks : List (Fin 324)) (hn : ks.Nodup)
    (t : ℝ) (l : Fin 324) : partialBank B ks t l ∈ Icc (0 : ℝ) 2 := by
  have hh := partial_bank_bounds B ks t l
  rw [edge_sum B ks hn] at hh
  refine ⟨hh.1,hh.2.trans ?_⟩
  split_ifs
  · exact B.capped l
  · norm_num

theorem partial_bank_finished (B : Bank) (ks : List (Fin 324)) {t : ℝ}
    (ht : (ks.length : ℝ)*(L+h0) ≤ t) (l : Fin 324) :
    partialBank B ks t l = (ks.map (fun k ↦ edgeWeight B k l)).sum := by
  induction ks generalizing t with
  | nil => simp [partialBank]
  | cons k ks ih =>
    have hl := L_pos
    have hh := h0_pos
    have hn : 0 ≤ (ks.length : ℝ) := Nat.cast_nonneg _
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at ht
    have htL : ¬t ≤ L := by nlinarith
    simp only [partialBank,ite_eq_right htL,List.map_cons,List.sum_cons]
    by_cases heq : t ≤ L+h0
    · have ht' : t = L+h0 := by nlinarith
      have hks : ks = [] := by
        have hlen : (ks.length : ℝ) = 0 := by nlinarith
        have hlen' : ks.length = 0 := by exact_mod_cast hlen
        exact List.length_eq_zero_iff.mp hlen'
      subst t
      subst ks
      simp [h0_pos.ne']
    · simp only [ite_eq_right heq]
      rw [ih (by nlinarith)]

theorem partial_bank_final (B : Bank) (l : Fin 324) :
    partialBank B B.edges (trainEnd B) l = B.weight l := by
  rw [partial_bank_finished B B.edges (by rw [training_duration]; linarith [L_pos]),
    edge_sum B B.edges B.edges_nodup]
  split_ifs with h
  · rfl
  · have hn := mt (B.edges_mem l).mpr h
    exact (le_antisymm (le_of_not_gt hn) (B.nonnegative l)).symm

theorem program_empty_input_bound (B : Bank) (u : ℝ) (i : Fin 18) :
    calendarInput (program B []) u i ∈ Icc (0 : ℝ) U0 := by
  simp only [program,List.flatMap_nil,List.nil_append,calendarInput,primeStage,cooldown]
  split_ifs
  · dsimp [singleInput]
    split_ifs
    · exact ⟨U0_pos.le,le_rfl⟩
    · exact ⟨le_rfl,U0_pos.le⟩
  · exact ⟨le_rfl,U0_pos.le⟩
  · exact ⟨le_rfl,U0_pos.le⟩

theorem program_prime (B : Bank) (k : Fin 324) (ks : List (Fin 324)) {u : ℝ}
    (hu : u ≤ L) : calendarInput (program B (k::ks)) u = singleInput (sender k) U0 := by
  simp [program,edgeStages,calendarInput,primeStage,hu]

theorem program_pulse (B : Bank) (k : Fin 324) (ks : List (Fin 324)) {u : ℝ}
    (hu : u ∈ Ioc L (L+h0)) :
    calendarInput (program B (k::ks)) u = singleInput (receiver k) (pulseHeight B k) := by
  have h1 : ¬u ≤ L := not_le.mpr hu.1
  have h2 : u-L ≤ h0 := by linarith [hu.2]
  simp [program,edgeStages,calendarInput,primeStage,pulseStage,h1,h2]

theorem program_tail (B : Bank) (k : Fin 324) (ks : List (Fin 324)) {u : ℝ}
    (hu : L+h0 < u) :
    calendarInput (program B (k::ks)) u = calendarInput (program B ks) (u-(L+h0)) := by
  have h1 : ¬u ≤ L := by linarith [h0_pos]
  have h2 : ¬u-L ≤ h0 := by linarith
  simp only [program,List.flatMap_cons,edgeStages,List.cons_append,List.nil_append,
    calendarInput,primeStage,pulseStage,ite_eq_right h1,ite_eq_right h2]
  congr 1
  ring

end
end MindFormal.OverlapSource
