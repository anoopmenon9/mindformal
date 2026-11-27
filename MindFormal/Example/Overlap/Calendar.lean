import MindFormal.Example.Overlap.Drift
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! 05.10 §6: the finite lexicographic teaching input. A Bank is a
declared experimental target with the source's elementary matrix restrictions,
not an entering learned state or a certificate that teaching succeeds. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def receiver (k : Fin 324) : Fin 18 := ⟨k.val/18,by have := k.isLt; omega⟩
def sender (k : Fin 324) : Fin 18 := ⟨k.val%18,Nat.mod_lt _ (by decide)⟩
def edgeIndex (i j : Fin 18) : Fin 324 := ⟨i.val*18+j.val,by have := i.isLt; have := j.isLt; omega⟩

theorem edge_decode (i j : Fin 18) : receiver (edgeIndex i j) = i ∧
    sender (edgeIndex i j) = j := by
  constructor <;> apply Fin.ext <;> dsimp [receiver,sender,edgeIndex]
  all_goals have := i.isLt; have := j.isLt; omega

theorem edge_encode (k : Fin 324) : edgeIndex (receiver k) (sender k) = k := by
  apply Fin.ext
  dsimp [receiver,sender,edgeIndex]
  omega

structure Bank where
  weight : Fin 324 → ℝ
  nonnegative : ∀ k, 0 ≤ weight k
  capped : ∀ k, weight k ≤ 2
  sparse : (Finset.univ.filter (fun k ↦ 0 < weight k)).card ≤ 48
  no_primary : ∀ k, receiver k = 16 ∨ sender k = 16 → weight k = 0

def Bank.matrix (B : Bank) (i j : Fin 18) : ℝ := B.weight (edgeIndex i j)
def Bank.support (B : Bank) : Finset (Fin 324) := Finset.univ.filter (fun k ↦ 0 < B.weight k)
def Bank.edges (B : Bank) : List (Fin 324) := B.support.sort

theorem Bank.edges_mem (B : Bank) (k : Fin 324) : k ∈ B.edges ↔ 0 < B.weight k := by
  simp [Bank.edges,Bank.support]

theorem Bank.edges_nodup (B : Bank) : B.edges.Nodup := Finset.sort_nodup _ _

theorem Bank.edges_ordered (B : Bank) : B.edges.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _

theorem Bank.edge_count (B : Bank) : B.edges.length ≤ 48 := by
  simpa only [Bank.edges,Finset.length_sort,Bank.support] using B.sparse

theorem Bank.no_primary_edges (B : Bank) (k : Fin 324) (hk : k ∈ B.edges) :
    receiver k ≠ 16 ∧ sender k ≠ 16 := by
  have hp := (B.edges_mem k).mp hk
  constructor
  · intro he; have := B.no_primary k (Or.inl he); linarith
  · intro he; have := B.no_primary k (Or.inr he); linarith

theorem Bank.total_increment (B : Bank) : (B.edges.map B.weight).sum ≤ 96 := by
  rw [← List.sum_toFinset B.weight B.edges_nodup]
  have he : B.edges.toFinset = B.support := Finset.sort_toFinset _ _
  rw [he]
  calc
    _ ≤ ∑ _ ∈ B.support, (2 : ℝ) := Finset.sum_le_sum fun k _ ↦ B.capped k
    _ = (B.support.card : ℝ)*2 := by simp
    _ ≤ 96 := by have hc : (B.support.card : ℝ) ≤ 48 := by exact_mod_cast B.sparse
                 linarith

structure Stage where
  duration : ℝ
  input : Fin 18 → ℝ

def singleInput (i : Fin 18) (u : ℝ) : Fin 18 → ℝ := fun j ↦ if j = i then u else 0
def primeStage (i : Fin 18) : Stage := ⟨L,singleInput i U0⟩
def pulseHeight (B : Bank) (k : Fin 324) : ℝ := B.weight k/(m*(1/2)*p*h0)
def pulseStage (B : Bank) (k : Fin 324) : Stage := ⟨h0,singleInput (receiver k) (pulseHeight B k)⟩
def edgeStages (B : Bank) (k : Fin 324) : List Stage := [primeStage (sender k),pulseStage B k]
def cooldown : Stage := ⟨L,fun _ ↦ 0⟩

/-- No observed state or error enters this finite prescribed list. -/
def training (B : Bank) : List Stage := B.edges.flatMap (edgeStages B)++[primeStage 16,cooldown]
def trainEnd (B : Bank) : ℝ := ((training B).map Stage.duration).sum

theorem pulse_height_nonnegative (B : Bank) (k : Fin 324) : 0 ≤ pulseHeight B k := by
  have := m_pos; have := h0_pos
  exact div_nonneg (B.nonnegative k) (by dsimp [p]; positivity)

theorem pulse_height_positive (B : Bank) (k : Fin 324) (hk : k ∈ B.edges) :
    0 < pulseHeight B k := by
  have := m_pos; have := h0_pos
  exact div_pos ((B.edges_mem k).mp hk) (by dsimp [p]; positivity)

theorem pulse_calibration (B : Bank) (k : Fin 324) :
    m*(1/2)*p*(pulseHeight B k)*h0 = B.weight k := by
  have := m_pos.ne'; have := h0_pos.ne'
  dsimp [pulseHeight,p]
  field_simp

theorem training_stage_positive (B : Bank) (s : Stage) (hs : s ∈ training B) :
    0 < s.duration ∧ ∀ i, 0 ≤ s.input i := by
  have hsingle (i : Fin 18) {v : ℝ} (hv : 0 ≤ v) : ∀ j, 0 ≤ singleInput i v j := by
    intro j; dsimp [singleInput]; split_ifs <;> positivity
  simp only [training,List.mem_append,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with ⟨k,_,hs⟩ | hs
  · simp only [edgeStages,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨L_pos,hsingle _ U0_pos.le⟩
    · exact ⟨h0_pos,hsingle _ (pulse_height_nonnegative B k)⟩
  · rcases hs with rfl | rfl
    · exact ⟨L_pos,hsingle _ U0_pos.le⟩
    · exact ⟨L_pos,fun _ ↦ le_rfl⟩

theorem training_stage_count (B : Bank) : (training B).length = 2*B.edges.length+2 := by
  simp [training,edgeStages,List.length_flatMap]
  omega

private theorem edge_duration_sum (B : Bank) (ks : List (Fin 324)) :
    ((ks.flatMap (edgeStages B)).map Stage.duration).sum = (ks.length : ℝ)*(L+h0) := by
  induction ks with
  | nil => simp
  | cons k ks ih => simp [edgeStages,primeStage,pulseStage,ih]; ring

theorem training_duration (B : Bank) : trainEnd B = (B.edges.length : ℝ)*(L+h0)+2*L := by
  simp [trainEnd,training,List.map_append,List.sum_append,edge_duration_sum,primeStage,cooldown]
  ring

theorem training_duration_bounds (B : Bank) : 0 < trainEnd B ∧ trainEnd B ≤ Htr := by
  rw [training_duration]
  have hc : (B.edges.length : ℝ) ≤ 48 := by exact_mod_cast B.edge_count
  have hn : 0 ≤ (B.edges.length : ℝ) := Nat.cast_nonneg _
  have hl := L_pos
  have hh := h0_pos
  dsimp [Htr]
  constructor <;> nlinarith

end
end MindFormal.OverlapSource
