import MindFormal.Run.A784CutWellPosed.Flow
set_option linter.style.header false

/-! The chronological product of complete transitions at a vector of durations, and its
semigroup derivatives.

Position `j` carries the flow `S j` read at duration `t j`. `before S t μ₀ j` is the entering law
carried by the factors before `j`; `between S t j k φ` applies positions `j+1, …, k` to `φ`;
`placed S t μ₀ k φ` places a read `φ` after position `k` and integrates. The product's value is
the read `H` against the law after the last position; it is `φ` placed after any position with
its continuation (`value_eq_placed`), and a read placed after `k` is the same read moved back to
any earlier position (`placed_back`). A read placed after `k`, varied in the duration of a
position `j ≤ k`, has the semigroup derivative: the generator inserted at `j`
(`placed_hasDerivAt`, `placed_hasDerivWithinAt`). With one duration `ℓ` shared by several
positions, the product has derivative the sum over those positions of the product with that
factor's generator inserted, when the continuation functions of the product and of those
inserted products lie in the generator domains (`shared_hasDerivAt`). -/

namespace MindFormal.A784CutWellPosed.Spacing
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology A764RetentionMonotone A775KilledProbe
open scoped NNReal

variable {X : Type*} [MeasurableSpace X] {P : Set X}

/-- The chronological factors at the durations `t`. -/
def kseq (S : ℕ → Flow P) (t : ℕ → ℝ) : ℕ → Kernel X X := fun j ↦ (S j).K (t j).toNNReal

instance kseq_markov (S : ℕ → Flow P) (t : ℕ → ℝ) (j : ℕ) : IsMarkovKernel (kseq S t j) := by
  unfold kseq; infer_instance

/-- The entering law carried by the factors before position `j`. -/
def before (S : ℕ → Flow P) (t : ℕ → ℝ) (μ₀ : Measure X) (j : ℕ) : Measure X :=
  pushUpTo (kseq S t) j μ₀

/-- Positions `j + 1, …, k` applied to a read. -/
def between (S : ℕ → Flow P) (t : ℕ → ℝ) (j k : ℕ) (φ : X → ℝ) : X → ℝ :=
  actUpTo (fun i ↦ kseq S t (j + 1 + i)) (k - j) φ

/-- A read placed after position `k`, integrated against the entering law. -/
def placed (S : ℕ → Flow P) (t : ℕ → ℝ) (μ₀ : Measure X) (k : ℕ) (φ : X → ℝ) : ℝ :=
  ∫ x, act (kseq S t k) φ x ∂(before S t μ₀ k)

/-- The value of the `M`-position product with final read `H`. -/
def value (S : ℕ → Flow P) (t : ℕ → ℝ) (μ₀ : Measure X) (M : ℕ) (H : X → ℝ) : ℝ :=
  ∫ x, H x ∂(before S t μ₀ M)

/-- The continuation after position `j` of the `M`-position product. -/
def cont (S : ℕ → Flow P) (t : ℕ → ℝ) (M : ℕ) (H : X → ℝ) (j : ℕ) : X → ℝ :=
  between S t j (M - 1) H

variable {S : ℕ → Flow P} {μ₀ : Measure X}

theorem before_onP (t : ℕ → ℝ) (hμ : OnP P μ₀) (j : ℕ) : OnP P (before S t μ₀ j) := by
  induction j with
  | zero => exact hμ
  | succ j ih => exact (S j).comp_onP _ ih

theorem boundedRead_between {φ : X → ℝ} (hφ : BoundedRead φ) (t : ℕ → ℝ) (j k : ℕ) :
    BoundedRead (between S t j k φ) :=
  boundedRead_actUpTo hφ _

theorem pushUpTo_add (K : ℕ → Kernel X X) (ν : Measure X) (a n : ℕ) :
    pushUpTo (fun i ↦ K (a + i)) n (pushUpTo K a ν) = pushUpTo K (a + n) ν := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pushUpTo_succ, ih, ← add_assoc, pushUpTo_succ]

theorem before_congr {t t' : ℕ → ℝ} {j : ℕ} (h : ∀ i < j, t i = t' i) :
    before S t μ₀ j = before S t' μ₀ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [before, pushUpTo_succ] at ih ⊢
    rw [ih fun i hi ↦ h i (hi.trans (Nat.lt_succ_self j))]
    simp only [kseq, h j (Nat.lt_succ_self j)]

theorem actUpTo_congr {K K' : ℕ → Kernel X X} {n : ℕ} (h : ∀ i < n, K i = K' i)
    (φ : X → ℝ) : actUpTo K n φ = actUpTo K' n φ := by
  induction n generalizing φ with
  | zero => rfl
  | succ n ih =>
    rw [actUpTo_succ, actUpTo_succ, h n (Nat.lt_succ_self n),
      ih fun i hi ↦ h i (hi.trans (Nat.lt_succ_self n))]

theorem between_congr {t t' : ℕ → ℝ} {j k : ℕ} (h : ∀ i, j < i → i ≤ k → t i = t' i)
    (φ : X → ℝ) : between S t j k φ = between S t' j k φ :=
  actUpTo_congr (fun i hi ↦ by simp only [kseq]; rw [h (j + 1 + i) (by omega) (by omega)]) φ

/-- Moving a placed read back to an earlier position. -/
theorem placed_back (t : ℕ → ℝ) (hμ : OnP P μ₀) {j k : ℕ} (hjk : j ≤ k) {φ : X → ℝ}
    (hφ : BoundedRead φ) :
    placed S t μ₀ k φ = placed S t μ₀ j (between S t j k φ) := by
  have := hμ.1
  have hb := before_onP (S := S) t hμ
  have : IsProbabilityMeasure (before S t μ₀ k) := (hb k).1
  have : IsProbabilityMeasure (before S t μ₀ (j + 1)) := (hb (j + 1)).1
  have : IsProbabilityMeasure (before S t μ₀ j) := (hb j).1
  unfold placed
  rw [← integral_comp_eq hφ, ← integral_comp_eq (boundedRead_between (S := S) hφ t j k)]
  change ∫ x, φ x ∂(before S t μ₀ (k + 1)) = ∫ x, between S t j k φ x ∂(before S t μ₀ (j + 1))
  rw [between, integral_actUpTo _ _ hφ]
  simp only [before]
  rw [pushUpTo_add]
  congr 2
  omega

theorem value_eq_placed (t : ℕ → ℝ) (hμ : OnP P μ₀) {M : ℕ} {H : X → ℝ} (hH : BoundedRead H)
    {j : ℕ} (hj : j < M) : value S t μ₀ M H = placed S t μ₀ j (cont S t M H j) := by
  have hb := before_onP (S := S) t hμ
  have : IsProbabilityMeasure (before S t μ₀ (M - 1)) := (hb _).1
  rw [cont, ← placed_back t hμ (show j ≤ M - 1 by omega) hH, placed,
    ← integral_comp_eq hH, value]
  change _ = ∫ x, H x ∂(before S t μ₀ (M - 1 + 1))
  congr 3
  omega

/-- **A placed read varied at one earlier position.** -/
theorem placed_hasDerivAt (t : ℕ → ℝ) (hμ : OnP P μ₀) {j k : ℕ} (hjk : j ≤ k) {φ : X → ℝ}
    (hφ : BoundedRead φ) (hd : InDom (S j) (between S t j k φ))
    (hd' : InDom (S j) (gen (S j) (between S t j k φ))) (htj : 0 < t j) :
    HasDerivAt (fun r ↦ placed S (Function.update t j r) μ₀ k φ)
      (placed S t μ₀ j (gen (S j) (between S t j k φ))) (t j) := by
  have heq : (fun r ↦ placed S (Function.update t j r) μ₀ k φ) = fun r : ℝ ↦
      ∫ x, act ((S j).K r.toNNReal) (between S t j k φ) x ∂(before S t μ₀ j) := by
    funext r
    rw [placed_back _ hμ hjk hφ, placed,
      before_congr (t' := t) fun i hi ↦ Function.update_of_ne (by omega) _ _,
      between_congr (t' := t) (fun i hi _ ↦ Function.update_of_ne (by omega) _ _)]
    simp only [kseq, Function.update_self]
  rw [heq]
  exact flow_hasDerivAt (S j) hd hd' (before_onP t hμ j) htj

/-- A placed read varied at one earlier position, from the right. -/
theorem placed_hasDerivWithinAt (t : ℕ → ℝ) (hμ : OnP P μ₀) {j k : ℕ} (hjk : j ≤ k)
    {φ : X → ℝ} (hφ : BoundedRead φ) (hd : InDom (S j) (between S t j k φ)) (htj : 0 ≤ t j) :
    HasDerivWithinAt (fun r ↦ placed S (Function.update t j r) μ₀ k φ)
      (placed S t μ₀ j (gen (S j) (between S t j k φ))) (Ici (t j)) (t j) := by
  have heq : (fun r ↦ placed S (Function.update t j r) μ₀ k φ) = fun r : ℝ ↦
      ∫ x, act ((S j).K r.toNNReal) (between S t j k φ) x ∂(before S t μ₀ j) := by
    funext r
    rw [placed_back _ hμ hjk hφ, placed,
      before_congr (t' := t) fun i hi ↦ Function.update_of_ne (by omega) _ _,
      between_congr (t' := t) (fun i hi _ ↦ Function.update_of_ne (by omega) _ _)]
    simp only [kseq, Function.update_self]
  rw [heq]
  exact flow_hasDerivWithinAt (S j) hd (before_onP t hμ j) htj

/-- Telescoping the value over the factors. -/
theorem value_tele (t t' : ℕ → ℝ) (hμ : OnP P μ₀) {M : ℕ} {H : X → ℝ} (hH : BoundedRead H) :
    value S t' μ₀ M H - value S t μ₀ M H = ∑ b ∈ Finset.range M,
      ∫ x, (act (kseq S t' b) (cont S t M H b) x - act (kseq S t b) (cont S t M H b) x)
        ∂(before S t' μ₀ b) := by
  have := hμ.1
  have h := telescope (kseq S t) (kseq S t') μ₀ hH M
  rw [integral_actUpTo _ _ hH, integral_actUpTo _ _ hH] at h
  unfold value before
  rw [h]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hc : actUpTo (fun k ↦ kseq S t (b + 1 + k)) (M - (b + 1)) H = cont S t M H b := by
    rw [cont, between]
    congr 1
    omega
  rw [hc]

/-- Telescoping a law over the factors before a position. -/
theorem law_tele (t t' : ℕ → ℝ) (hμ : OnP P μ₀) {k : ℕ} {ψ : X → ℝ} (hψ : BoundedRead ψ) :
    ∫ x, ψ x ∂(before S t' μ₀ k) - ∫ x, ψ x ∂(before S t μ₀ k) = ∑ j ∈ Finset.range k,
      ∫ x, (act (kseq S t' j) (actUpTo (fun i ↦ kseq S t (j + 1 + i)) (k - (j + 1)) ψ) x -
        act (kseq S t j) (actUpTo (fun i ↦ kseq S t (j + 1 + i)) (k - (j + 1)) ψ) x)
          ∂(before S t' μ₀ j) := by
  have := hμ.1
  have h := telescope (kseq S t) (kseq S t') μ₀ hψ k
  rw [integral_actUpTo _ _ hψ, integral_actUpTo _ _ hψ] at h
  exact h

theorem actUpTo_between (t : ℕ → ℝ) {j k : ℕ} (hjk : j < k) (g : X → ℝ) :
    actUpTo (fun i ↦ kseq S t (j + 1 + i)) (k - (j + 1)) (act (kseq S t k) g) =
      between S t j k g := by
  rw [between, show k - j = (k - (j + 1)) + 1 by omega, actUpTo_succ]
  congr 2
  rw [show j + 1 + (k - (j + 1)) = k by omega]

/-- The durations with every position of `V` set to `ℓ`. -/
def shared (t : ℕ → ℝ) (V : Finset ℕ) (ℓ : ℝ) : ℕ → ℝ := fun j ↦ if j ∈ V then ℓ else t j

theorem hasDerivAt_of_eventually {φ : ℝ → ℝ} {s D : ℝ}
    (h : ∀ c > 0, ∀ᶠ x in 𝓝 s, |φ x - φ s - (x - s) * D| ≤ c * |x - s|) :
    HasDerivAt φ D s := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [h c hc] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  exact hx

theorem eventually_of_bound {s : ℝ} {p : ℝ → Prop}
    (h : ∃ δ > 0, ∀ x, |x - s| < δ → p x) : ∀ᶠ x in 𝓝 s, p x := by
  obtain ⟨δ, hδ, hp⟩ := h
  filter_upwards [Metric.ball_mem_nhds s hδ] with x hx
  exact hp x (by simpa [Metric.mem_ball, Real.dist_eq] using hx)

/-- **The semigroup derivative at a shared duration.** With one duration `ℓ` at every position of
`V`, the product's derivative is the sum over `V` of the product with that factor's generator
inserted (`K(ℓ) G` in place of `K(ℓ)`), when every continuation function, of the product and of
those inserted products, at a position of `V`, lies in that factor's generator domain. -/
theorem shared_hasDerivAt (t : ℕ → ℝ) (hμ : OnP P μ₀) {M : ℕ} {H : X → ℝ}
    (hH : BoundedRead H) {V : Finset ℕ} (hV : ∀ k ∈ V, k < M) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h1 : ∀ k ∈ V, InDom (S k) (cont S (shared t V ℓ) M H k) ∧
      InDom (S k) (gen (S k) (cont S (shared t V ℓ) M H k)))
    (h2 : ∀ k ∈ V, ∀ j ∈ V, j < k →
      InDom (S j) (between S (shared t V ℓ) j k (gen (S k) (cont S (shared t V ℓ) M H k)))) :
    HasDerivAt (fun r ↦ value S (shared t V r) μ₀ M H)
      (∑ k ∈ V, placed S (shared t V ℓ) μ₀ k (gen (S k) (cont S (shared t V ℓ) M H k))) ℓ := by
  set t₀ := shared t V ℓ with ht₀
  set C : ℕ → X → ℝ := fun k ↦ cont S t₀ M H k with hC
  set g : ℕ → X → ℝ := fun k ↦ gen (S k) (C k) with hg
  have hCb : ∀ k, BoundedRead (C k) := fun k ↦ boundedRead_between hH _ _ _
  have hgb : ∀ k ∈ V, BoundedRead (g k) := fun k hk ↦ (h1 k hk).1.gen_spec.1
  set n : ℝ := (V.card : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  refine hasDerivAt_of_eventually fun c hc ↦ ?_
  set c₁ := c / (2 * (n + 1)) with hc₁
  set ε := c / (2 * (n + 1) * (n + 1)) with hε
  have hc₁p : 0 < c₁ := by positivity
  have hεp : 0 < ε := by positivity
  have hA : ∀ k ∈ V, ∀ᶠ x in 𝓝 ℓ, ∀ ν : Measure X, OnP P ν →
      |∫ y, act ((S k).K x.toNNReal) (C k) y ∂ν - ∫ y, act ((S k).K ℓ.toNNReal) (C k) y ∂ν -
        (x - ℓ) * ∫ y, act ((S k).K ℓ.toNNReal) (g k) y ∂ν| ≤ c₁ * |x - ℓ| := fun k hk ↦
    eventually_of_bound (by
      obtain ⟨δ, hδ, hb⟩ := flow_bound (S k) (h1 k hk).1 (h1 k hk).2 hℓ c₁ hc₁p
      exact ⟨δ, hδ, fun x hx ν hν ↦ hb ν hν x hx⟩)
  have hB : ∀ k ∈ V, ∀ j ∈ V, j < k → ∀ᶠ x in 𝓝 ℓ, ∀ ν : Measure X, OnP P ν →
      |∫ y, act ((S j).K x.toNNReal) (between S t₀ j k (g k)) y ∂ν -
        ∫ y, act ((S j).K ℓ.toNNReal) (between S t₀ j k (g k)) y ∂ν| ≤ ε :=
    fun k hk j hj hjk ↦ by
      obtain ⟨δ, hδ, hb⟩ := flow_shift (S j) (h2 k hk j hj hjk) ε hεp
      have hpos : ∀ᶠ x in 𝓝 ℓ, 0 < x := lt_mem_nhds hℓ
      filter_upwards [hpos, eventually_of_bound ⟨δ, hδ, fun x hx ↦ hx⟩] with x hx hxδ ν hν
      exact hb ν hν x ℓ hx.le hℓ.le hxδ
  have hA' := (Filter.eventually_all_finset V).mpr hA
  have hB' : ∀ᶠ x in 𝓝 ℓ, ∀ k ∈ V, ∀ j ∈ V, j < k → ∀ ν : Measure X, OnP P ν →
      |∫ y, act ((S j).K x.toNNReal) (between S t₀ j k (g k)) y ∂ν -
        ∫ y, act ((S j).K ℓ.toNNReal) (between S t₀ j k (g k)) y ∂ν| ≤ ε := by
    refine (Filter.eventually_all_finset V).mpr fun k hk ↦ ?_
    refine (Filter.eventually_all_finset V).mpr fun j hj ↦ ?_
    by_cases hjk : j < k
    · filter_upwards [hB k hk j hj hjk] with x hx _ using hx
    · exact .of_forall fun _ h ↦ absurd h hjk
  have hμ1 := hμ.1
  filter_upwards [hA', hB'] with x hxA hxB
  set tx := shared t V x with htx
  have hkx : ∀ k ∈ V, kseq S tx k = (S k).K x.toNNReal := fun k hk ↦ by
    simp only [kseq, htx, shared, hk, ite_true]
  have hk₀ : ∀ k ∈ V, kseq S t₀ k = (S k).K ℓ.toNNReal := fun k hk ↦ by
    simp only [kseq, ht₀, shared, hk, ite_true]
  have hoff : ∀ k ∉ V, kseq S tx k = kseq S t₀ k := fun k hk ↦ by
    simp only [kseq, htx, ht₀, shared, hk, ite_false]
  have hsub : V ⊆ Finset.range M := fun k hk ↦ Finset.mem_range.mpr (hV k hk)
  -- the value, telescoped over the shared positions
  have htele := value_tele (S := S) t₀ tx hμ hH (M := M)
  rw [← Finset.sum_subset hsub fun b _ hb ↦ by
    rw [hoff b hb]; simp only [sub_self, integral_zero]] at htele
  have hI : ∀ k ∈ V, placed S t₀ μ₀ k (g k) =
      ∫ y, act ((S k).K ℓ.toNNReal) (g k) y ∂(before S t₀ μ₀ k) := fun k hk ↦ by
    rw [placed, hk₀ k hk]
  -- the law entering each shared position, telescoped over the earlier factors
  have hlaw : ∀ k ∈ V, |∫ y, act ((S k).K ℓ.toNNReal) (g k) y ∂(before S tx μ₀ k) -
      ∫ y, act ((S k).K ℓ.toNNReal) (g k) y ∂(before S t₀ μ₀ k)| ≤ n * ε := by
    intro k hk
    have hψ : BoundedRead (act (kseq S t₀ k) (g k)) := (hgb k hk).act
    have h := law_tele (S := S) t₀ tx hμ (k := k) hψ
    rw [← hk₀ k hk, h]
    have hterm : ∀ j ∈ Finset.range k, |∫ y, (act (kseq S tx j)
        (actUpTo (fun i ↦ kseq S t₀ (j + 1 + i)) (k - (j + 1)) (act (kseq S t₀ k) (g k))) y -
        act (kseq S t₀ j)
        (actUpTo (fun i ↦ kseq S t₀ (j + 1 + i)) (k - (j + 1)) (act (kseq S t₀ k) (g k))) y)
          ∂(before S tx μ₀ j)| ≤ if j ∈ V then ε else 0 := by
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      rw [actUpTo_between t₀ hjk]
      have hχ : BoundedRead (between S t₀ j k (g k)) := boundedRead_between (hgb k hk) _ _ _
      have : IsProbabilityMeasure (before S tx μ₀ j) := (before_onP tx hμ j).1
      by_cases hjV : j ∈ V
      · rw [ite_eq_left hjV, integral_sub (hχ.act.integrable _) (hχ.act.integrable _),
          hkx j hjV, hk₀ j hjV]
        exact hxB k hk j hjV hjk _ (before_onP tx hμ j)
      · rw [ite_eq_right hjV, hoff j hjV]
        simp only [sub_self, integral_zero, abs_zero, le_refl]
    calc _ ≤ ∑ j ∈ Finset.range k, |∫ y, (act (kseq S tx j)
          (actUpTo (fun i ↦ kseq S t₀ (j + 1 + i)) (k - (j + 1)) (act (kseq S t₀ k) (g k))) y -
          act (kseq S t₀ j)
          (actUpTo (fun i ↦ kseq S t₀ (j + 1 + i)) (k - (j + 1)) (act (kseq S t₀ k) (g k))) y)
            ∂(before S tx μ₀ j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range k, (if j ∈ V then ε else 0) := Finset.sum_le_sum hterm
      _ = ((Finset.range k).filter (· ∈ V)).card * ε := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ n * ε := by
          have hc : ((Finset.range k).filter (· ∈ V)).card ≤ V.card :=
            Finset.card_le_card fun j hj ↦ (Finset.mem_filter.mp hj).2
          gcongr
          rw [hn]
          exact_mod_cast hc
  -- each shared term
  have hterm : ∀ k ∈ V, |∫ y, (act (kseq S tx k) (C k) y - act (kseq S t₀ k) (C k) y)
      ∂(before S tx μ₀ k) - (x - ℓ) * placed S t₀ μ₀ k (g k)| ≤
      c₁ * |x - ℓ| + |x - ℓ| * (n * ε) := by
    intro k hk
    have : IsProbabilityMeasure (before S tx μ₀ k) := (before_onP tx hμ k).1
    rw [integral_sub ((hCb k).act.integrable _) ((hCb k).act.integrable _), hkx k hk,
      hk₀ k hk, hI k hk]
    have hsplit : ∫ y, act ((S k).K x.toNNReal) (C k) y ∂(before S tx μ₀ k) -
        ∫ y, act ((S k).K ℓ.toNNReal) (C k) y ∂(before S tx μ₀ k) -
        (x - ℓ) * ∫ y, act ((S k).K ℓ.toNNReal) (g k) y ∂(before S t₀ μ₀ k) =
        (∫ y, act ((S k).K x.toNNReal) (C k) y ∂(before S tx μ₀ k) -
          ∫ y, act ((S k).K ℓ.toNNReal) (C k) y ∂(before S tx μ₀ k) -
          (x - ℓ) * ∫ y, act ((S k).K ℓ.toNNReal) (g k) y ∂(before S tx μ₀ k)) +
        (x - ℓ) * (∫ y, act ((S k).K ℓ.toNNReal) (g k) y ∂(before S tx μ₀ k) -
          ∫ y, act ((S k).K ℓ.toNNReal) (g k) y ∂(before S t₀ μ₀ k)) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add (hxA k hk _ (before_onP tx hμ k)) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hlaw k hk) (abs_nonneg _)
  have hval : value S tx μ₀ M H - value S t₀ μ₀ M H - (x - ℓ) *
      ∑ k ∈ V, placed S t₀ μ₀ k (g k) = ∑ k ∈ V,
        (∫ y, (act (kseq S tx k) (C k) y - act (kseq S t₀ k) (C k) y) ∂(before S tx μ₀ k) -
          (x - ℓ) * placed S t₀ μ₀ k (g k)) := by
    rw [htele, Finset.mul_sum, ← Finset.sum_sub_distrib]
  change |value S tx μ₀ M H - value S t₀ μ₀ M H - (x - ℓ) *
      ∑ k ∈ V, placed S t₀ μ₀ k (g k)| ≤ c * |x - ℓ|
  rw [hval]
  calc _ ≤ ∑ k ∈ V, |∫ y, (act (kseq S tx k) (C k) y - act (kseq S t₀ k) (C k) y)
          ∂(before S tx μ₀ k) - (x - ℓ) * placed S t₀ μ₀ k (g k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ V, (c₁ * |x - ℓ| + |x - ℓ| * (n * ε)) := Finset.sum_le_sum hterm
    _ = n * (c₁ + n * ε) * |x - ℓ| := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ c * |x - ℓ| := by
        gcongr
        rw [hc₁, hε]
        have h1 : n * (c / (2 * (n + 1))) ≤ c / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have h2 : n * (n * (c / (2 * (n + 1) * (n + 1)))) ≤ c / 2 := by
          rw [← mul_assoc, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith

end
end MindFormal.A784CutWellPosed.Spacing
