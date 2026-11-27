import Mathlib
set_option linter.style.header false

/-! Positive comparison odds on any undirected comparison domain. Every finite
closed comparison walk is tested, including returns and repeated vertices. -/
namespace MindFormal.SharedSupportRepresentation
noncomputable section
open SimpleGraph
open scoped BigOperators
variable {V : Type*} {G : SimpleGraph V}

def walkProduct (odds : V → V → ℝ) {a b : V} : G.Walk a b → ℝ
  | .nil => 1
  | .cons (u := u) (v := v) _ p => odds u v * walkProduct odds p

theorem walkProduct_pos {odds : V → V → ℝ}
    (hpos : ∀ a b, G.Adj a b → 0 < odds a b) {a b : V} (p : G.Walk a b) :
    0 < walkProduct odds p := by
  induction p with
  | nil => exact zero_lt_one
  | cons h p ih => exact mul_pos (hpos _ _ h) ih

theorem walkProduct_append (odds : V → V → ℝ) {a b c : V}
    (p : G.Walk a b) (q : G.Walk b c) :
    walkProduct odds (p.append q) = walkProduct odds p * walkProduct odds q := by
  induction p with
  | nil => simp [walkProduct]
  | cons h p ih => simp [SimpleGraph.Walk.cons_append, walkProduct, ih, mul_assoc]

def CycleLaw (G : SimpleGraph V) (odds : V → V → ℝ) : Prop :=
  (∀ a b, G.Adj a b → odds a b * odds b a = 1) ∧
    ∀ a (p : G.Walk a a), walkProduct odds p = 1

def PositiveWeights (G : SimpleGraph V) (odds : V → V → ℝ) (w : V → ℝ) : Prop :=
  (∀ a, 0 < w a) ∧ ∀ a b, G.Adj a b → odds a b = w a / w b

theorem represented_walk {odds : V → V → ℝ} {w : V → ℝ}
    (hw : PositiveWeights G odds w) {a b : V} (p : G.Walk a b) :
    walkProduct odds p = w a / w b := by
  induction p with
  | nil => simp [walkProduct, (hw.1 _).ne']
  | @cons u v z h p ih =>
    rw [walkProduct, hw.2 _ _ h, ih]
    field_simp [(hw.1 v).ne', (hw.1 z).ne']

theorem path_independent {odds : V → V → ℝ}
    (hpos : ∀ a b, G.Adj a b → 0 < odds a b) (hc : CycleLaw G odds)
    {a b : V} (p q : G.Walk a b) : walkProduct odds p = walkProduct odds q := by
  have hp := hc.2 a (p.append q.reverse)
  have hq := hc.2 a (q.append q.reverse)
  rw [walkProduct_append] at hp hq
  exact (mul_left_inj' (walkProduct_pos hpos q.reverse).ne').mp (hp.trans hq.symm)

def componentRoute (c : G.ConnectedComponent) (v : V)
    (hv : G.connectedComponentMk v = c) : G.Walk c.out v :=
  Classical.choice (ConnectedComponent.exact ((Quot.out_eq c).trans hv.symm))

def componentWeight (odds : V → V → ℝ) (c : G.ConnectedComponent) (v : V) : ℝ := by
  classical
  exact if hv : G.connectedComponentMk v = c then
    (walkProduct odds (componentRoute c v hv))⁻¹ else 1

theorem componentWeight_pos {odds : V → V → ℝ}
    (hpos : ∀ a b, G.Adj a b → 0 < odds a b) (c : G.ConnectedComponent) (v : V) :
    0 < componentWeight odds c v := by
  classical
  unfold componentWeight
  split_ifs
  · exact inv_pos.mpr (walkProduct_pos hpos _)
  · exact zero_lt_one

theorem componentWeight_edge {odds : V → V → ℝ}
    (hpos : ∀ a b, G.Adj a b → 0 < odds a b) (hc : CycleLaw G odds)
    (c : G.ConnectedComponent) {a b : V}
    (ha : G.connectedComponentMk a = c) (hb : G.connectedComponentMk b = c)
    (hab : G.Adj a b) : odds a b = componentWeight odds c a / componentWeight odds c b := by
  classical
  have he := path_independent hpos hc
    ((componentRoute c a ha).append hab.toWalk) (componentRoute c b hb)
  simp only [walkProduct_append, Adj.toWalk, walkProduct, mul_one] at he
  rw [componentWeight, componentWeight, dite_eq_left ha, dite_eq_left hb]
  have hp := walkProduct_pos hpos (componentRoute c a ha)
  have hq := walkProduct_pos hpos (componentRoute c b hb)
  field_simp [hp.ne', hq.ne']
  nlinarith [he]

/-- Choosing one route per vertex is the spanning-tree construction's algebra.
The closed-walk test proves every other route gives the same weights. Separate
connected components are allowed and carry separate arbitrary positive scales. -/
theorem positive_weights_iff {odds : V → V → ℝ}
    (hpos : ∀ a b, G.Adj a b → 0 < odds a b) :
    (∃ w, PositiveWeights G odds w) ↔ CycleLaw G odds := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨?_, fun a p ↦ ?_⟩
    · intro a b hab
      rw [hw.2 a b hab, hw.2 b a hab.symm]
      field_simp [(hw.1 a).ne', (hw.1 b).ne']
    · simpa [(hw.1 a).ne'] using represented_walk hw p
  · intro hc
    let w : V → ℝ := fun v ↦ componentWeight odds (G.connectedComponentMk v) v
    refine ⟨w, fun v ↦ componentWeight_pos hpos _ v, ?_⟩
    intro a b hab
    have he := ConnectedComponent.connectedComponentMk_eq_of_adj hab
    change odds a b = componentWeight odds (G.connectedComponentMk a) a /
      componentWeight odds (G.connectedComponentMk b) b
    rw [← he]
    exact componentWeight_edge hpos hc _ rfl he.symm hab

theorem component_scale {odds : V → V → ℝ} {w z : V → ℝ}
    (hw : PositiveWeights G odds w) (hz : PositiveWeights G odds z)
    {a b : V} (hab : G.Reachable a b) : z a / w a = z b / w b := by
  obtain ⟨p⟩ := hab
  have he := (represented_walk hw p).symm.trans (represented_walk hz p)
  have ha := (hw.1 a).ne'
  have hb := (hw.1 b).ne'
  have hza := (hz.1 a).ne'
  have hzb := (hz.1 b).ne'
  field_simp at he ⊢
  nlinarith [he]

theorem rescale_weights {odds : V → V → ℝ} {w : V → ℝ}
    (hw : PositiveWeights G odds w) (k : G.ConnectedComponent → ℝ)
    (hk : ∀ c, 0 < k c) :
    PositiveWeights G odds (fun v ↦ k (G.connectedComponentMk v) * w v) := by
  refine ⟨fun v ↦ mul_pos (hk _) (hw.1 v), ?_⟩
  intro a b hab
  change odds a b = (k (G.connectedComponentMk a) * w a) /
    (k (G.connectedComponentMk b) * w b)
  rw [hw.2 a b hab, ConnectedComponent.connectedComponentMk_eq_of_adj hab]
  exact (mul_div_mul_left _ _ (hk _).ne').symm

theorem normalize_weights [Fintype V] [Nonempty V] {odds : V → V → ℝ} {w : V → ℝ}
    (hw : PositiveWeights G odds w) :
    0 < ∑ v, w v ∧ PositiveWeights G odds (fun v ↦ w v / ∑ j, w j) ∧
      (∑ v, w v / ∑ j, w j) = 1 := by
  have hs : 0 < ∑ v, w v := Finset.sum_pos (fun v _ ↦ hw.1 v) Finset.univ_nonempty
  refine ⟨hs, ?_, ?_⟩
  · refine ⟨fun v ↦ div_pos (hw.1 v) hs, ?_⟩
    intro a b hab
    rw [hw.2 a b hab]
    field_simp
  · rw [← Finset.sum_div, div_self hs.ne']

theorem probability_from_odds {p a b : ℝ} (hp : p < 1)
    (ha : 0 < a) (hb : 0 < b) (he : p / (1 - p) = a / b) :
    p = a / (a + b) := by
  have hd : 1 - p ≠ 0 := by linarith
  have hs : a + b ≠ 0 := (add_pos ha hb).ne'
  field_simp at he ⊢
  nlinarith [he]

theorem odds_from_probability {p a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : p = a / (a + b)) : p / (1 - p) = a / b := by
  have hs : a + b ≠ 0 := (add_pos ha hb).ne'
  have hd : 1 - a / (a + b) = b / (a + b) := by field_simp; ring
  rw [he, hd, div_div_div_cancel_right₀ hs]

def BinaryWeights (G : SimpleGraph V) (p : V → V → ℝ) (w : V → ℝ) : Prop :=
  (∀ a, 0 < w a) ∧ ∀ a b, G.Adj a b → p a b = w a / (w a + w b)

theorem binary_weights_equiv {p : V → V → ℝ} {w : V → ℝ}
    (hp : ∀ a b, G.Adj a b → p a b < 1) :
    BinaryWeights G p w ↔ PositiveWeights G (fun a b ↦ p a b / (1 - p a b)) w := by
  constructor
  · intro hw
    exact ⟨hw.1, fun a b hab ↦ odds_from_probability (hw.1 a) (hw.1 b) (hw.2 a b hab)⟩
  · intro hw
    exact ⟨hw.1, fun a b hab ↦ probability_from_odds (hp a b hab)
      (hw.1 a) (hw.1 b) (hw.2 a b hab)⟩

theorem binary_weights_iff {p : V → V → ℝ}
    (hp : ∀ a b, G.Adj a b → 0 < p a b ∧ p a b < 1) :
    (∃ w, BinaryWeights G p w) ↔ CycleLaw G (fun a b ↦ p a b / (1 - p a b)) := by
  rw [show (∃ w, BinaryWeights G p w) ↔
      ∃ w, PositiveWeights G (fun a b ↦ p a b / (1 - p a b)) w from
    exists_congr fun w ↦ binary_weights_equiv (fun a b hab ↦ (hp a b hab).2)]
  exact positive_weights_iff fun a b hab ↦ div_pos (hp a b hab).1 (by linarith [(hp a b hab).2])

theorem root_normalized {odds : V → V → ℝ} (hc : CycleLaw G odds)
    (c : G.ConnectedComponent) : componentWeight odds c c.out = 1 := by
  classical
  have hr : G.connectedComponentMk c.out = c := Quot.out_eq c
  rw [componentWeight, dite_eq_left hr, hc.2 c.out (componentRoute c c.out hr), inv_one]

theorem normalized_unique [Fintype V] [Nonempty V] {odds : V → V → ℝ}
    (hG : G.Preconnected) {w z : V → ℝ} (hw : PositiveWeights G odds w)
    (hz : PositiveWeights G odds z) (hsw : ∑ v, w v = 1) (hsz : ∑ v, z v = 1) : w = z := by
  obtain ⟨a⟩ := ‹Nonempty V›
  have he : ∀ v, z v = (z a / w a) * w v := by
    intro v
    exact (div_eq_iff (hw.1 v).ne').mp (component_scale hw hz (hG a v)).symm
  have hsum : (∑ v, z v) = (z a / w a) * ∑ v, w v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ he v
  rw [hsw, hsz, mul_one] at hsum
  ext v
  rw [he v, ← hsum, one_mul]

end
end MindFormal.SharedSupportRepresentation
