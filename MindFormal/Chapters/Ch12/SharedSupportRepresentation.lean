import MindFormal.Tools.SharedSupportRepresentation.Shares
import MindFormal.Tools.SharedSupportRepresentation.Cycles
import MindFormal.Chapters.Ch12.SharedSupportRepresentation.Native
import MindTag
set_option linter.style.header false

/-! L530: the five full conditional SH5 representation clauses. Each unit is
declared before the comparison battery. Tags are independent-read candidates. -/
namespace MindFormal.SharedSupportRepresentation
noncomputable section
open Filter Topology Set MeasureTheory SimpleGraph
open scoped BigOperators

/-- 15.9.43, SH5. P: any description set C, any family P of specified finite
presentations S, calibrated shares Q and one fixed positive unreported load L.
E: hQ is nonnegativity on presented coordinates, hd is positive deficit on
every complete presentation, hL is positive load. U: none. Common nonnegative
weights are constructed iff the share/deficit ratio agrees wherever the same
description is presented. The complete finite sums determine each deficit;
zero supports are equivalent to zero shares and zeros agree across every
overlap. Unseen descriptions may receive zero. No acquisition, stationarity,
event-frequency calibration or mean-of-noisy-ratios identity is asserted. -/
@[clause "15.9" 43]
theorem sh5_common_support {C P : Type*} {S : P → Finset C} {Q : P → C → ℝ} {L : ℝ}
    (hL : 0 < L) (hQ : ∀ p i, i ∈ S p → 0 ≤ Q p i)
    (hd : ∀ p, 0 < deficit S Q p) :
    ((∃ w, Represented S Q L w) ↔ Invariant S Q) ∧
    (Invariant S Q → ∀ p q i, i ∈ S p → i ∈ S q → (Q p i = 0 ↔ Q q i = 0)) ∧
    (∀ w, Represented S Q L w → ∀ p,
      deficit S Q p = L / (L + ∑ j ∈ S p, w j) ∧
        ∀ i ∈ S p, Q p i / deficit S Q p = w i / L ∧ (Q p i = 0 ↔ w i = 0)) := by
  refine ⟨common_support_iff hL hQ hd, fun h p q i hp hq ↦ consistent_zeros hd h hp hq, ?_⟩
  intro w hw p
  exact ⟨(representation_deficit hL hw p).2, fun _ hi ↦ representation_ratios hL hw hi⟩

/-- 15.9.44, SH5. P: the two common nonnegative supports u,v and any net of
strictly positive unreported loads L. E: hs is positive displayed total and
hr is convergence of relative load, not absolute load. U: none. The shares
converge exactly to u/(u+v), with their exact slack loss and uniform relative
load bound at every instance. The u=0 corner is identically zero; v=0 has
limit one. Every load remains positive. This asserts no native sigma=0 mind
and no claim about ratios of expectations or arbitrary noisy mean reports. -/
@[clause "15.9" 44]
theorem sh5_binary_corner {A : Type*} {f : Filter A} {L : A → ℝ} {u v : ℝ}
    (hL : ∀ a, 0 < L a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 < u + v)
    (hr : Tendsto (fun a ↦ relativeLoad (L a) u v) f (𝓝 0)) :
    Tendsto (fun a ↦ binaryShare (L a) u v) f (𝓝 (binaryRatio u v)) ∧
    (∀ a, binaryRatio u v - binaryShare (L a) u v =
        binaryRatio u v * relativeLoad (L a) u v / (1 + relativeLoad (L a) u v) ∧
      |binaryShare (L a) u v - binaryRatio u v| ≤ relativeLoad (L a) u v) ∧
    (u = 0 → (∀ a, binaryShare (L a) u v = 0) ∧ binaryRatio u v = 0) ∧
    (v = 0 → binaryRatio u v = 1 ∧ Tendsto (fun a ↦ binaryShare (L a) u v) f (𝓝 1)) := by
  have ht := binary_limit (fun _ ↦ hs) hr (tendsto_const_nhds (x := binaryRatio u v))
  refine ⟨ht, fun a ↦ ?_, ?_, ?_⟩
  · have h := binary_loss (hL a).le hu hv hs
    exact ⟨h.1, h.2.1⟩
  · intro h
    constructor
    · intro a
      simp [binaryShare, h]
    · simp [binaryRatio, h]
  · intro h
    have he : binaryRatio u v = 1 := by
      simp [binaryRatio, h, (by simpa [h] using hs : 0 < u).ne']
    exact ⟨he, he ▸ ht⟩

/-- 15.9.45, SH5. P: any finite comparison domain V, its undirected graph G
of available distinct comparisons, and binary probabilities p. E: hp says
each compared probability is strictly between zero and one. U: none. Positive
weights represent all comparisons iff reciprocal odds and unit product hold
on every finite closed comparison walk. Necessity telescopes all products;
sufficiency chooses a component root and routes, including spanning-tree
routes, and proves every alternative route agrees. No unproved finite cycle
test substitutes for all cycles. Components may be disconnected and isolated.
Weights have exactly one positive scale per connected component; rescaling
those components preserves odds. Every nonempty finite domain can be
normalized, and on a connected domain normalization is unique. No comparison
outside G, zero-support odds, semantic support inequality or frequency
calibration is inferred. -/
@[clause "15.9" 45]
theorem sh5_binary_cycles {V : Type*} [Fintype V] {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : ∀ a b, G.Adj a b → 0 < p a b ∧ p a b < 1) :
    ((∃ w, BinaryWeights G p w) ↔ CycleLaw G (fun a b ↦ p a b / (1 - p a b))) ∧
    (CycleLaw G (fun a b ↦ p a b / (1 - p a b)) →
      PositiveWeights G (fun a b ↦ p a b / (1 - p a b))
        (fun v ↦ componentWeight (fun a b ↦ p a b / (1 - p a b)) (G.connectedComponentMk v) v) ∧
      (∀ a b (r s : G.Walk a b),
        walkProduct (fun a b ↦ p a b / (1 - p a b)) r =
          walkProduct (fun a b ↦ p a b / (1 - p a b)) s) ∧
      ∀ c : G.ConnectedComponent,
        componentWeight (fun a b ↦ p a b / (1 - p a b)) c c.out = 1) ∧
    (∀ w z, BinaryWeights G p w → BinaryWeights G p z →
      ∀ a b, G.Reachable a b → z a / w a = z b / w b) ∧
    (∀ w, BinaryWeights G p w →
      (∀ k : G.ConnectedComponent → ℝ, (∀ c, 0 < k c) →
        BinaryWeights G p (fun v ↦ k (G.connectedComponentMk v) * w v)) ∧
      (Nonempty V → BinaryWeights G p (fun v ↦ w v / ∑ j, w j) ∧
        (∑ v, w v / ∑ j, w j) = 1)) ∧
    (G.Preconnected → ∀ w z, BinaryWeights G p w → BinaryWeights G p z →
      (∑ v, w v) = 1 → (∑ v, z v) = 1 → w = z) := by
  let odds := fun a b ↦ p a b / (1 - p a b)
  have hpos : ∀ a b, G.Adj a b → 0 < odds a b := by
    intro a b hab
    exact div_pos (hp a b hab).1 (by linarith [(hp a b hab).2])
  have heq := fun w ↦ binary_weights_equiv (w := w) (fun a b hab ↦ (hp a b hab).2)
  refine ⟨binary_weights_iff hp, ?_, ?_, ?_, ?_⟩
  · intro hc
    refine ⟨?_, fun _ _ r s ↦ path_independent hpos hc r s, root_normalized hc⟩
    refine ⟨fun v ↦ componentWeight_pos hpos _ v, ?_⟩
    intro a b hab
    have he := ConnectedComponent.connectedComponentMk_eq_of_adj hab
    change odds a b = componentWeight odds (G.connectedComponentMk a) a /
      componentWeight odds (G.connectedComponentMk b) b
    rw [← he]
    exact componentWeight_edge hpos hc _ rfl he.symm hab
  · intro w z hw hz a b hab
    exact component_scale ((heq w).mp hw) ((heq z).mp hz) hab
  · intro w hw
    have hw' := (heq w).mp hw
    constructor
    · intro k hk
      exact (heq _).mpr (rescale_weights hw' k hk)
    · intro hV
      have : Nonempty V := hV
      have hn := normalize_weights hw'
      exact ⟨(heq _).mpr hn.2.1, hn.2.2⟩
  · intro hG w z hw hz hsw hsz
    by_cases hV : Nonempty V
    · have : Nonempty V := hV
      exact normalized_unique hG ((heq w).mp hw) ((heq z).mp hz) hsw hsz
    · have : IsEmpty V := not_nonempty_iff.mp hV
      exact funext fun v ↦ isEmptyElim v

/-- 15.9.46, SH5. P: the common-support presentation model, fixed threshold g,
one fixed positive read unit chi and the given settled activities J. E: hL
and hw give the complete positive-load support representation; hsettled is
the declared clipped Equation-I activity convention, not equality to a share.
U: none. Active settled reads reconstruct Q=g+chi*J and its support/deficit
ratio. Zero/clipped readings give Q≤g, and strictly positive reads are
equivalent to Q>g. The positive deficits and unknown-load nonidentification
are explicit: doubling all supports and load preserves every share while
changing the load. Absolute weights require a known load; this is not an
identification from arbitrary noisy activities or their means. -/
@[clause "15.9" 46]
theorem sh5_settled_share {C P : Type*} {S : P → Finset C} {Q J : P → C → ℝ}
    {L χ g : ℝ} {w : C → ℝ} (hL : 0 < L) (hχ : 0 < χ)
    (hw : Represented S Q L w)
    (hsettled : ∀ p i, i ∈ S p → J p i = shareRead χ g (Q p i)) :
    (∀ p i, i ∈ S p →
      (J p i = 0 ↔ Q p i ≤ g) ∧ (0 < J p i ↔ g < Q p i) ∧
      (g ≤ Q p i → Q p i = g + χ * J p i ∧
        (g + χ * J p i) / deficit S Q p = w i / L)) ∧
    (∀ p, 0 < deficit S Q p) ∧
    (∀ a : ℝ, 0 < a → Represented S Q (a * L) (fun i ↦ a * w i)) ∧
    (∃ L' w', 0 < L' ∧ L' ≠ L ∧ Represented S Q L' w') := by
  refine ⟨?_, ?_, fun _ ha ↦ rescale_representation hw ha, unknown_load hL hw⟩
  · intro p i hi
    rw [hsettled p i hi]
    have hb := read_branches (Q := Q p i) (g := g) hχ
    refine ⟨hb.1, hb.2.1, fun ha ↦ ⟨hb.2.2 ha, ?_⟩⟩
    rw [← hb.2.2 ha]
    exact (representation_ratios hL hw hi).1
  · intro p
    obtain ⟨hp, hd⟩ := representation_deficit hL hw p
    rw [hd]
    exact div_pos hL hp

/-- 15.9.62, SH5. P: B is a battery of given original physical histories and
complete settled support comparisons; chi is fixed before the battery.
E: hchi is its positive unit. The instance has positive floor and threshold,
nonnegative supports and positive displayed total at each comparison. U: none.
The two bounds pay threshold, relative unreported load and the actual own-run
read error as three separate terms. Its max retains clipping. Along any
filter and every actual sample, vanishing threshold/slack/own-read error and
convergent displayed proportions imply convergence of the fixed-unit read
to p/chi and of the explicitly inverted calibrated share to p. On active
reference branches the calibrated-share discrepancy is exactly the actual
read error. A priced error certificate on the original measurable noise event
transfers with its unchanged probability. No finite-driver restriction,
zero-floor instance, invented report map, averaged-ratio identity, frequency
calibration or packed/unpacked semantic inequality enters this conditional
limit. A fixed positive threshold or a nonvanishing noise bill remains in
the bound until separately removed. -/
@[clause "15.9" 62]
theorem sh5_priced_limit {A Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    (B : Battery A Ω N n T Λ J) {χ : ℝ} (hχ : 0 < χ) :
    (∀ a ω, |B.actual a ω / χ - B.ratio a / χ| ≤
      ((B.mind a).activity.g + B.slack a + B.error a ω) / χ ∧
      |B.calibrated χ a ω - B.ratio a| ≤
        (B.mind a).activity.g + B.slack a + B.error a ω ∧
      ((B.mind a).activity.g ≤ B.support a B.first /
        pool (B.mind a).activity.σ (B.support a) →
        |B.calibrated χ a ω - B.support a B.first /
          pool (B.mind a).activity.σ (B.support a)| = B.error a ω)) ∧
    (∀ (f : Filter A) (p : ℝ) (ω : Ω),
      Tendsto (fun a ↦ (B.mind a).activity.g) f (𝓝 0) →
      Tendsto B.slack f (𝓝 0) → Tendsto (fun a ↦ B.error a ω) f (𝓝 0) →
      Tendsto B.ratio f (𝓝 p) → Tendsto (fun a ↦ B.actual a ω / χ) f (𝓝 (p / χ)) ∧
        Tendsto (fun a ↦ B.calibrated χ a ω) f (𝓝 p)) ∧
    (∀ (μ : Measure Ω) (good : Set Ω) (a : A) (ε d : ℝ), MeasurableSet good →
      1 - ε ≤ μ.real good → (∀ ω ∈ good, B.error a ω ≤ d) →
      ∃ event : Set Ω, MeasurableSet event ∧ 1 - ε ≤ μ.real event ∧
        ∀ ω ∈ event, |B.actual a ω / χ - B.ratio a / χ| ≤
          ((B.mind a).activity.g + B.slack a + d) / χ) := by
  exact ⟨fun a ω ↦ ⟨B.error_bound hχ a ω, B.calibrated_bound hχ a ω,
      B.calibrated_active hχ a ω⟩,
    fun _ _ ω ht hr he hp ↦ ⟨B.limit ω ht hr he hp, B.calibrated_limit hχ ω ht hr he hp⟩,
    fun μ good a _ _ hm hmass he ↦ B.priced_event μ good hχ a hm hmass he⟩

end
end MindFormal.SharedSupportRepresentation
