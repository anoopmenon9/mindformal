import MindFormal.Run.A784CutWellPosed.Chain
import MindFormal.Run.A784CutWellPosed.Peano
set_option linter.style.header false

/-! Second derivatives of the product of complete transitions.

`ins1 y k` is the product with the generator of factor `k` inserted after it, `ins2 y j k`
(`j ≤ k`) the product with generators inserted after `k` and after `j` (twice after `k` when
`j = k`). Inside a box of durations where the continuation functions of the product, of every
once- and twice-inserted product lie in the generator domains (`DomBox`) and the twice-inserted
products depend continuously on the durations (`ContBox`), every coordinate derivative of the
product is the once-inserted product (`value_deriv`) and every coordinate derivative of a
once-inserted product is the twice-inserted product at the two positions, whichever comes first
(`ins1_deriv`; the later position by Peano's theorem). -/

namespace MindFormal.A784CutWellPosed.Spacing
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology A764RetentionMonotone A775KilledProbe
open scoped NNReal

variable {X : Type*} [MeasurableSpace X] {P : Set X}
  {S : ℕ → Flow P} {μ₀ : Measure X} {M : ℕ} {H : X → ℝ}

variable (S μ₀ M H) in
/-- The product with the generator of factor `k` inserted after it. -/
def ins1 (y : ℕ → ℝ) (k : ℕ) : ℝ := placed S y μ₀ k (gen (S k) (cont S y M H k))

variable (S μ₀ M H) in
/-- The product with generators inserted after `k` and after `j ≤ k`. -/
def ins2 (y : ℕ → ℝ) (j k : ℕ) : ℝ :=
  placed S y μ₀ j (gen (S j) (between S y j k (gen (S k) (cont S y M H k))))

/-- A box of durations: the coordinates of `W` within `ρ` of the center `c`, the others `base`. -/
def InBox (base c : ℕ → ℝ) (W : Finset ℕ) (ρ : ℝ) (y : ℕ → ℝ) : Prop :=
  (∀ i ∈ W, |y i - c i| < ρ) ∧ ∀ i ∉ W, y i = base i

variable (S M H) in
/-- The continuation functions of the product and of its once- and twice-inserted products, at
the free positions `W`, lie in the generator domains throughout the box. -/
def DomBox (base c : ℕ → ℝ) (W : Finset ℕ) (ρ : ℝ) : Prop :=
  ∀ y, InBox base c W ρ y → ∀ k ∈ W,
    InDom (S k) (cont S y M H k) ∧ InDom (S k) (gen (S k) (cont S y M H k)) ∧
    ∀ j ∈ W, j ≤ k →
      InDom (S j) (between S y j k (gen (S k) (cont S y M H k))) ∧
      InDom (S j) (gen (S j) (between S y j k (gen (S k) (cont S y M H k))))

variable (S μ₀ M H) in
/-- The twice-inserted products depend continuously on the free durations throughout the box. -/
def ContBox (base c : ℕ → ℝ) (W : Finset ℕ) (ρ : ℝ) : Prop :=
  ∀ j ∈ W, ∀ k ∈ W, j ≤ k → ∀ y, InBox base c W ρ y → ∀ ε > 0, ∃ η > 0, ∀ y',
    InBox base c W ρ y' → (∀ i ∈ W, |y' i - y i| < η) →
      |ins2 S μ₀ M H y' j k - ins2 S μ₀ M H y j k| ≤ ε

theorem cont_update {y : ℕ → ℝ} {j k : ℕ} (hjk : j ≤ k) (r : ℝ) :
    cont S (Function.update y j r) M H k = cont S y M H k :=
  between_congr (fun i hi _ ↦ Function.update_of_ne (by omega) _ _) H

theorem between_update {y : ℕ → ℝ} {j k i : ℕ} (hij : i ≤ j) (φ : X → ℝ) (r : ℝ) :
    between S (Function.update y i r) j k φ = between S y j k φ :=
  between_congr (fun l hl _ ↦ Function.update_of_ne (by omega) _ _) φ

theorem between_self (y : ℕ → ℝ) (k : ℕ) (φ : X → ℝ) : between S y k k φ = φ := by
  simp [between]

/-- A coordinate derivative of the product is the once-inserted product. -/
theorem value_deriv (hμ : OnP P μ₀) (hH : BoundedRead H) {y : ℕ → ℝ} {k : ℕ} (hkM : k < M)
    (hd : InDom (S k) (cont S y M H k)) (hd' : InDom (S k) (gen (S k) (cont S y M H k)))
    (hy : 0 < y k) :
    HasDerivAt (fun r ↦ value S (Function.update y k r) μ₀ M H) (ins1 S μ₀ M H y k) (y k) := by
  have heq : (fun r ↦ value S (Function.update y k r) μ₀ M H) =
      fun r ↦ placed S (Function.update y k r) μ₀ k (cont S y M H k) := by
    funext r
    rw [value_eq_placed _ hμ hH hkM, cont_update le_rfl]
  rw [heq]
  have h := placed_hasDerivAt (S := S) y hμ (le_refl k) (boundedRead_between hH _ _ _)
    (by rwa [between_self]) (by rwa [between_self]) hy
  rwa [between_self] at h

/-- An earlier coordinate derivative of a once-inserted product is the twice-inserted product. -/
theorem ins1_deriv_le (hμ : OnP P μ₀) {y : ℕ → ℝ} {j k : ℕ} (hjk : j ≤ k)
    (hdk : InDom (S k) (cont S y M H k))
    (hd : InDom (S j) (between S y j k (gen (S k) (cont S y M H k))))
    (hd' : InDom (S j) (gen (S j) (between S y j k (gen (S k) (cont S y M H k)))))
    (hy : 0 < y j) :
    HasDerivAt (fun r ↦ ins1 S μ₀ M H (Function.update y j r) k) (ins2 S μ₀ M H y j k) (y j) := by
  have heq : (fun r ↦ ins1 S μ₀ M H (Function.update y j r) k) =
      fun r ↦ placed S (Function.update y j r) μ₀ k (gen (S k) (cont S y M H k)) := by
    funext r
    rw [ins1, cont_update hjk]
  rw [heq]
  exact placed_hasDerivAt y hμ hjk hdk.gen_spec.1 hd hd' hy

theorem InBox.update {base c : ℕ → ℝ} {W : Finset ℕ} {ρ : ℝ} {y : ℕ → ℝ}
    (hy : InBox base c W ρ y) {i : ℕ} (hi : i ∈ W) {x : ℝ} (hx : |x - c i| < ρ) :
    InBox base c W ρ (Function.update y i x) := by
  refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
  · by_cases hli : l = i
    · subst hli; rwa [Function.update_self]
    · rw [Function.update_of_ne hli]; exact hy.1 l hl
  · rw [Function.update_of_ne (by rintro rfl; exact hl hi)]; exact hy.2 l hl

/-- **A later coordinate derivative of a once-inserted product** is the twice-inserted product
with the earlier position first: Peano's theorem on the box. -/
theorem ins1_deriv_gt (hμ : OnP P μ₀) (hH : BoundedRead H) {base c : ℕ → ℝ} {W : Finset ℕ}
    {ρ : ℝ} (hWM : ∀ i ∈ W, i < M) (hpos : ∀ y, InBox base c W ρ y → ∀ i ∈ W, 0 < y i)
    (hdom : DomBox S M H base c W ρ) (hcont : ContBox S μ₀ M H base c W ρ)
    {y : ℕ → ℝ} (hy : InBox base c W ρ y) {j k : ℕ} (hj : j ∈ W) (hk : k ∈ W) (hkj : k < j) :
    HasDerivAt (fun r ↦ ins1 S μ₀ M H (Function.update y j r) k) (ins2 S μ₀ M H y k j) (y j) := by
  have hjk : j ≠ k := (Nat.ne_of_lt hkj).symm
  set w : ℝ → ℝ → ℕ → ℝ := fun x z ↦ Function.update (Function.update y j x) k z with hw
  set δ := min (ρ - |y j - c j|) (ρ - |y k - c k|) with hδdef
  have hδ : 0 < δ := lt_min (by linarith [hy.1 j hj]) (by linarith [hy.1 k hk])
  have hwbox : ∀ x z, |x - y j| < δ → |z - y k| < δ → InBox base c W ρ (w x z) := by
    intro x z hx hz
    have hx' : |x - c j| < ρ := by
      calc |x - c j| ≤ |x - y j| + |y j - c j| := by
            simpa using abs_sub_le x (y j) (c j)
        _ < ρ := by linarith [min_le_left (ρ - |y j - c j|) (ρ - |y k - c k|)]
    have hz' : |z - c k| < ρ := by
      calc |z - c k| ≤ |z - y k| + |y k - c k| := by
            simpa using abs_sub_le z (y k) (c k)
        _ < ρ := by linarith [min_le_right (ρ - |y j - c j|) (ρ - |y k - c k|)]
    exact (hy.update hj hx').update hk hz'
  have hwj : ∀ x z, w x z j = x := fun x z ↦ by
    simp only [hw, Function.update_of_ne hjk, Function.update_self]
  have hwk : ∀ x z, w x z k = z := fun x z ↦ by simp only [hw, Function.update_self]
  have hupj : ∀ x z r, Function.update (w x z) j r = w r z := fun x z r ↦ by
    simp only [hw]
    rw [Function.update_comm hjk, Function.update_idem, Function.update_comm hjk.symm]
  have hupk : ∀ x z r, Function.update (w x z) k r = w x r := fun x z r ↦ by
    simp only [hw, Function.update_idem]
  have hp := peano_mixed (f := fun x z ↦ value S (w x z) μ₀ M H)
    (f₁ := fun x z ↦ ins1 S μ₀ M H (w x z) j) (f₂ := fun x z ↦ ins1 S μ₀ M H (w x z) k)
    (f₁₂ := fun x z ↦ ins2 S μ₀ M H (w x z) k j) (a := y j) (b := y k) hδ
    (fun x z hx hz ↦ by
      have hb := hwbox x z hx hz
      obtain ⟨hd1, hd2, -⟩ := hdom _ hb j hj
      have h := value_deriv hμ hH (hWM j hj) hd1 hd2 (hpos _ hb j hj)
      rw [hwj] at h
      simpa only [hupj] using h)
    (fun x z hx hz ↦ by
      have hb := hwbox x z hx hz
      obtain ⟨hd1, hd2, -⟩ := hdom _ hb k hk
      have h := value_deriv hμ hH (hWM k hk) hd1 hd2 (hpos _ hb k hk)
      rw [hwk] at h
      simpa only [hupk] using h)
    (fun x z hx hz ↦ by
      have hb := hwbox x z hx hz
      obtain ⟨hd1, -, hdj⟩ := hdom _ hb j hj
      obtain ⟨hd3, hd4⟩ := hdj k hk hkj.le
      have h := ins1_deriv_le hμ hkj.le hd1 hd3 hd4 (hpos _ hb k hk)
      rw [hwk] at h
      simpa only [hupk] using h)
    (fun ε hε ↦ by
      obtain ⟨η, hη, hc⟩ := hcont k hk j hj hkj.le y hy ε hε
      refine ⟨min η δ, lt_min hη hδ, fun x z hx hz ↦ ?_⟩
      have hb := hwbox x z (hx.trans_le (min_le_right _ _)) (hz.trans_le (min_le_right _ _))
      have hw0 : w (y j) (y k) = y := by
        simp only [hw, Function.update_eq_self]
      rw [hw0] at *
      refine hc _ hb fun i hi ↦ ?_
      by_cases hij : i = j
      · subst hij; rw [hwj]; exact hx.trans_le (min_le_left _ _)
      · by_cases hik : i = k
        · subst hik; rw [hwk]; exact hz.trans_le (min_le_left _ _)
        · simp only [hw, Function.update_of_ne hij, Function.update_of_ne hik, sub_self,
            abs_zero]
          exact hη)
  have hw0 : ∀ x, w x (y k) = Function.update y j x := fun x ↦ by
    simp only [hw]
    rw [show y k = Function.update y j x k from (Function.update_of_ne hjk.symm _ _).symm,
      Function.update_eq_self]
  simp only [hw0, Function.update_eq_self] at hp
  exact hp

/-- A twice-inserted product with its two positions in either order. -/
def ins2s (y : ℕ → ℝ) (j k : ℕ) : ℝ :=
  if j ≤ k then ins2 S μ₀ M H y j k else ins2 S μ₀ M H y k j

/-- Every coordinate derivative of a once-inserted product, inside the box. -/
theorem ins1_deriv (hμ : OnP P μ₀) (hH : BoundedRead H) {base c : ℕ → ℝ} {W : Finset ℕ}
    {ρ : ℝ} (hWM : ∀ i ∈ W, i < M) (hpos : ∀ y, InBox base c W ρ y → ∀ i ∈ W, 0 < y i)
    (hdom : DomBox S M H base c W ρ) (hcont : ContBox S μ₀ M H base c W ρ)
    {y : ℕ → ℝ} (hy : InBox base c W ρ y) {j k : ℕ} (hj : j ∈ W) (hk : k ∈ W) :
    HasDerivAt (fun r ↦ ins1 S μ₀ M H (Function.update y j r) k)
      (ins2s (S := S) (μ₀ := μ₀) (M := M) (H := H) y j k) (y j) := by
  unfold ins2s
  split_ifs with hjk
  · obtain ⟨hd1, -, hdj⟩ := hdom y hy k hk
    obtain ⟨hd3, hd4⟩ := hdj j hj hjk
    exact ins1_deriv_le hμ hjk hd1 hd3 hd4 (hpos y hy j hj)
  · exact ins1_deriv_gt hμ hH hWM hpos hdom hcont hy hj hk (not_le.mp hjk)

theorem InBox.mono {base c : ℕ → ℝ} {W : Finset ℕ} {ρ ρ' : ℝ} {y : ℕ → ℝ}
    (h : InBox base c W ρ y) (hρ : ρ ≤ ρ') : InBox base c W ρ' y :=
  ⟨fun i hi ↦ (h.1 i hi).trans_le hρ, h.2⟩

theorem shift_self {c : ℕ → ℝ} {V : Finset ℕ} {ℓ₀ : ℝ} (hc : ∀ i ∈ V, c i = ℓ₀) :
    shift c V ℓ₀ = c := by
  funext i; simp only [shift]; split_ifs with h
  · exact (hc i h).symm
  · rfl

/-- **The derivative of a once-inserted product along a shared duration.** -/
theorem ins1_shared (hμ : OnP P μ₀) (hH : BoundedRead H) {c : ℕ → ℝ} {W V : Finset ℕ}
    (hVW : V ⊆ W) {ρ : ℝ} (hρ : 0 < ρ) (hWM : ∀ i ∈ W, i < M)
    (hpos : ∀ y, InBox c c W ρ y → ∀ i ∈ W, 0 < y i)
    (hdom : DomBox S M H c c W ρ) (hcont : ContBox S μ₀ M H c c W ρ)
    {ℓ₀ : ℝ} (hc : ∀ i ∈ V, c i = ℓ₀) {k : ℕ} (hk : k ∈ W) :
    HasDerivAt (fun ℓ ↦ ins1 S μ₀ M H (shift c V ℓ) k)
      (∑ j ∈ V, ins2s (S := S) (μ₀ := μ₀) (M := M) (H := H) c j k) ℓ₀ := by
  have hbox : ∀ η, η ≤ ρ → ∀ y, NearShift c V ℓ₀ η y → InBox c c W ρ y := by
    intro η hη y hy
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ hy.2 i (fun h ↦ hi (hVW h))⟩
    by_cases hiV : i ∈ V
    · rw [hc i hiV]; exact (hy.1 i hiV).trans_le hη
    · rw [hy.2 i hiV, sub_self, abs_zero]; exact hρ
  have hc0 : InBox c c W ρ c := ⟨fun i _ ↦ by rw [sub_self, abs_zero]; exact hρ, fun _ _ ↦ rfl⟩
  have h := shared_chain (f := fun y ↦ ins1 S μ₀ M H y k)
    (D := fun j y ↦ ins2s (S := S) (μ₀ := μ₀) (M := M) (H := H) y j k) (t := c) (W := V)
    (ℓ₀ := ℓ₀) hρ
    (fun i hi y hy ↦ ins1_deriv hμ hH hWM hpos hdom hcont (hbox ρ le_rfl y hy) (hVW hi) hk)
    (fun i hi ε hε ↦ by
      rw [shift_self hc]
      have hcl : ∃ η > 0, ∀ y', InBox c c W ρ y' → (∀ l ∈ W, |y' l - c l| < η) →
          |ins2s (S := S) (μ₀ := μ₀) (M := M) (H := H) y' i k -
            ins2s (S := S) (μ₀ := μ₀) (M := M) (H := H) c i k| ≤ ε := by
        unfold ins2s
        split_ifs with hik
        · exact hcont i (hVW hi) k hk hik c hc0 ε hε
        · exact hcont k hk i (hVW hi) (not_le.mp hik).le c hc0 ε hε
      obtain ⟨η, hη, hcl⟩ := hcl
      refine ⟨min η ρ, lt_min hη hρ, fun y hy ↦ hcl y (hbox _ (min_le_right _ _) y hy)
        fun l hl ↦ ?_⟩
      by_cases hlV : l ∈ V
      · rw [hc l hlV]; exact (hy.1 l hlV).trans_le (min_le_left _ _)
      · rw [hy.2 l hlV, sub_self, abs_zero]; exact hη)
  rwa [shift_self hc] at h

end
end MindFormal.A784CutWellPosed.Spacing
