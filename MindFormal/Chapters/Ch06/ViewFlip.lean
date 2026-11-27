import MindFormal.Chapters.Ch06.SearchBarrier
set_option linter.style.header false

namespace MindFormal
noncomputable section

/-- SF1's strictly rounded count, with N+1 denoting an unavailable launch.
The negative-boundary branch implements max(0,1+floor R). -/
def criticalCount (N : ℕ) (R : ℝ) : ℕ :=
  min (N + 1) (if R < 0 then 0 else Nat.floor R + 1)

/-- SF1 SF2: for natural launch size m no greater than N and arbitrary
real boundary R, the strictly rounded capped count is at most m exactly when
R<m. This proves the strict rounding, zero and unavailable conventions;
identification with a basin-escape count still requires SF4's separation. -/
theorem critical_count_iff {N m : ℕ} {R : ℝ} (hm : m ≤ N) :
    criticalCount N R ≤ m ↔ R < (m : ℝ) := by
  unfold criticalCount
  rw [min_le_iff, or_iff_right (by omega : ¬N + 1 ≤ m)]
  by_cases hr : R < 0
  · simp [hr, hr.trans_le (Nat.cast_nonneg m)]
  · simp only [hr, ite_false, Nat.add_one_le_iff]
    exact Nat.floor_lt (le_of_not_gt hr)

/-- SF1 SF2: for nonnegative real N and m, positive external load H, link W
and need, nonnegative cue support I, and N(g+need)<1, the symmetric clipped
target at total sparse activity m*need exceeds need exactly when m exceeds
the printed real recruitment boundary. The offset g is otherwise arbitrary.
This proves the target test, not the separate sparse-launch basin condition. -/
theorem symmetric_recruitment_test {N m H I W g need : ℝ}
    (hN : 0 ≤ N) (hm : 0 ≤ m) (hH : 0 < H) (hI : 0 ≤ I)
    (hW : 0 < W) (hn : 0 < need) (hq : N * (g + need) < 1) :
    need < max ((I + W * m * need) / (H + N * (I + W * m * need)) - g) 0 ↔
      ((g + need) * H / (1 - N * (g + need)) - I) / (W * need) < m := by
  have hu : 0 ≤ I + W * m * need := by positivity
  have hd : 0 < H + N * (I + W * m * need) := by positivity
  have hq' : 0 < 1 - N * (g + need) := sub_pos.mpr hq
  rw [lt_max_iff, or_iff_left (not_lt.mpr hn.le), lt_sub_iff_add_lt,
    lt_div_iff₀ hd, div_lt_iff₀ (mul_pos hW hn), sub_lt_iff_lt_add,
    div_lt_iff₀ hq']
  constructor <;> intro h <;> nlinarith

/-- SF1 SF3: for arbitrary real N,H,I,W,g and mean activity x, multiplying
the unclipped symmetric drift by its denominator gives exactly the negative
quadratic with the printed coefficients. No signs or nonzero denominator
are needed for this polynomial identity. Root existence, stability and the
clipped branch's phase-line convergence are separate from this algebra. -/
theorem symmetric_drift_polynomial (N H I W g x : ℝ) :
    (I + N * W * x) - (g + x) * (H + N * (I + N * W * x)) =
      -(N ^ 2 * W * x ^ 2 + (H + N * I - N * W * (1 - N * g)) * x + g * H - (1 - N * g) * I) := by
  ring

/-- SF1 SF5: at any real time, positive ν, off<low≤start, an actual
reference activity a no greater than the held-off-target curve, and time
strictly after its logarithmic decay clock imply a<low. This proves a
conditional pull-back deadline; the invariant low-region target certificate
and convergence to zero are not supplied by this scalar implication. -/
theorem pullback_deadline {ν off start low t a : ℝ} (hν : 0 < ν)
    (ho : off < low) (hs : low ≤ start)
    (ha : a ≤ referenceActivity ν off start t)
    (ht : Real.log ((start - off) / (low - off)) / ν < t) : a < low := by
  exact ha.trans_lt ((strict_decay_clock hν ho hs).mpr ht)

/-- SF1 SF6: for positive ν and start<need<target, an activity a bounded
below by the held-target curve at the printed passage time is at least need.
This proves the conditional recruitment deadline. The full trajectory's
lower target and native continuation must establish the supplied lower bound. -/
theorem recruitment_deadline {ν target start need a : ℝ} (hν : 0 < ν)
    (hs : start < need) (hn : need < target)
    (ha : referenceActivity ν target start (passageTime ν target start need) ≤ a) : need ≤ a := by
  rwa [referenceActivity_at_passage hν hs hn] at ha

/-- The scalar binomial tail in SF1 SF11; identifying it as a probability
requires the independent, matched comparison events stated in the source. -/
def quorumTail (N m : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ (Finset.range (N + 1)).filter (fun k ↦ m ≤ k),
    (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)

/-- SF1 SF11: for natural N,m and a scalar p in [0,1], the printed binomial
tail is nonnegative. This is the finite polynomial's algebra, not the equality
of the tail with a simultaneous-quorum probability or the Gaussian grid limit. -/
theorem quorum_tail_nonneg (N m : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ quorumTail N m p := by
  unfold quorumTail
  exact Finset.sum_nonneg fun k _ ↦ by positivity

/-- SF1 SF11: for p in [0,1] and natural m≤n, requiring n rather than m
successes cannot increase the binomial tail for fixed N. This proves the
count monotonicity of the shorter bound function; it does not identify it
with the exact simultaneous Gaussian quorum function SF9. -/
theorem quorum_tail_count_antitone (N : ℕ) {m n : ℕ} {p : ℝ}
    (hmn : m ≤ n) (hp : 0 ≤ p) (hp1 : p ≤ 1) : quorumTail N n p ≤ quorumTail N m p := by
  unfold quorumTail
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    simp only [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, hmn.trans hk.2⟩
  · intro k _ _
    positivity

/-- SF1 SF9-SF10: on a finite content type, if x
is at most y for every content at every time through nonnegative horizon H,
any time in [0,H] with at least m x-coordinates at need also has at least m
y-coordinates there. The explicit H≥0 premise fixes the time domain. This
is the path-event inclusion behind comparison, without any measure or noise
independence assumption; stochastic path comparison must supply the order. -/
theorem quorum_path_order {I : Type*} [Fintype I]
    (x y : I → ℝ → ℝ) {H need : ℝ} {m : ℕ} (_hH : 0 ≤ H)
    (hxy : ∀ i t, t ∈ Set.Icc 0 H → x i t ≤ y i t) :
    (∃ t ∈ Set.Icc 0 H, m ≤ (Finset.univ.filter (fun i ↦ need ≤ x i t)).card) →
    ∃ t ∈ Set.Icc 0 H, m ≤ (Finset.univ.filter (fun i ↦ need ≤ y i t)).card := by
  intro ⟨t, ht, hm⟩
  refine ⟨t, ht, hm.trans (Finset.card_le_card ?_)⟩
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans (hxy i t ht)

end
end MindFormal
