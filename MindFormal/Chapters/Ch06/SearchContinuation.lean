import MindFormal.Chapters.Ch06.SearchWrites
set_option linter.style.header false

namespace MindFormal
noncomputable section

/-- SW1 SW6, SB1 SB4, SI1 SI8: for nonnegative useful input J, positive
rest load L and positive needed activity, the clipped target exceeds need
exactly when its signed reserve is positive. Offset g is arbitrary. This
proves the instantaneous algebra, including zero input, not native access. -/
theorem signed_reserve_target {J L g need : ℝ} (hJ : 0 ≤ J) (hL : 0 < L)
    (hn : 0 < need) :
    need < max (J / (J + L) - g) 0 ↔ 0 < (1 - (g + need)) * J - (g + need) * L := by
  rw [lt_max_iff, or_iff_left (not_lt.mpr hn.le), lt_sub_iff_add_lt,
    lt_div_iff₀ (add_pos_of_nonneg_of_pos hJ hL)]
  constructor <;> intro h <;> nlinarith

/-- SW1 SW4: for H nonnegative and positive constant rate, a differentiable
full writer W'=F-μW on [0,H] is below the constant-forcing reference when
F is at most forcing, μ at least rate, W is nonnegative throughout and its
start is at most initial. No sign on forcing or initial is required. This
is the upper scalar envelope; coefficient certification and noise are external. -/
theorem writer_upper_envelope {H rate forcing initial : ℝ} (hH : 0 ≤ H)
    (hr : 0 < rate) (W F μ : ℝ → ℝ)
    (hW : ∀ t ∈ Set.Icc 0 H, HasDerivAt W (F t - μ t * W t) t)
    (hF : ∀ t ∈ Set.Icc 0 H, F t ≤ forcing)
    (hμ : ∀ t ∈ Set.Icc 0 H, rate ≤ μ t)
    (hn : ∀ t ∈ Set.Icc 0 H, 0 ≤ W t) (h0 : W 0 ≤ initial) :
    W H ≤ referenceActivity rate (forcing / rate) initial H := by
  let y := referenceActivity rate (forcing / rate) initial
  have hy : ∀ t, HasDerivAt y (forcing - rate * y t) t := by
    intro t
    convert referenceActivity_solves rate (forcing / rate) initial t using 1
    dsimp [y]
    field_simp
  have hc := derivative_upper hH
    (fun t ht ↦ (((hasDerivAt_id t).const_mul rate).exp).mul (hW t ht))
    (fun t _ ↦ (((hasDerivAt_id t).const_mul rate).exp).mul (hy t))
    (fun t ht ↦ by
      dsimp only [id_eq]
      have hd := mul_nonneg (sub_nonneg.mpr (hμ t ht)) (hn t ht)
      have hd' : F t + (rate - μ t) * W t ≤ forcing := by linarith [hF t ht]
      nlinarith [mul_le_mul_of_nonneg_left hd' (Real.exp_pos (rate * t)).le])
    (by simpa [y, referenceActivity] using h0)
  exact (mul_le_mul_iff_right₀ (Real.exp_pos (rate * H))).mp (by simpa [mul_comm] using hc)

/-- SW1 SW8, SI1 SI9: on [0,H] with H nonnegative, a differentiable reserve
whose derivative lies between -high and -low, with both rates positive,
positive entering reserve and H at least reserve(0)/low, has a zero in that
interval and every supplied zero obeys the displayed bracket. This proves
existence and brackets for one cue, not the finite-family last-zero construction. -/
theorem reserve_zero_exists {H low high : ℝ} (hH : 0 ≤ H) (hl : 0 < low) (hu : 0 < high)
    (reserve rate : ℝ → ℝ)
    (hd : ∀ t ∈ Set.Icc 0 H, HasDerivAt reserve (rate t) t)
    (hb : ∀ t ∈ Set.Icc 0 H, -high ≤ rate t ∧ rate t ≤ -low)
    (h0 : 0 < reserve 0) (hlong : reserve 0 / low ≤ H) :
    ∃ t ∈ Set.Icc 0 H, reserve t = 0 ∧ reserve 0 / high ≤ t ∧ t ≤ reserve 0 / low := by
  have he := reserve_loss_envelope hH reserve rate hd hb
  have hend : reserve H ≤ 0 := by
    have hh := (div_le_iff₀ hl).mp hlong
    nlinarith [he.2]
  have hc : ContinuousOn reserve (Set.Icc 0 H) :=
    fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' hH hc ⟨hend, h0.le⟩
  refine ⟨t, ht, hz, ?_⟩
  exact reserve_zero_bracket ht.1 hl hu reserve rate
    (fun s hs ↦ hd s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs ↦ hb s ⟨hs.1, hs.2.trans ht.2⟩) hz

/-- SW1 SW8, SI1 SI9: on an arbitrary closed interval [0,H], a reserve
differentiable at every point with strictly negative derivative there is
strictly decreasing. This proves uniqueness and sign order of a supplied
zero; the earlier existence theorem separately requires a long enough
nonnegative horizon and positive entering reserve. -/
theorem reserve_strict_decrease {H : ℝ} (reserve rate : ℝ → ℝ)
    (hd : ∀ t ∈ Set.Icc 0 H, HasDerivAt reserve (rate t) t)
    (hr : ∀ t ∈ Set.Icc 0 H, rate t < 0) : StrictAntiOn reserve (Set.Icc 0 H) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 H)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
  intro t ht
  have hi := interior_subset ht
  rw [(hd t hi).deriv]
  exact hr t hi

/-- SW1 SW8, SI1 SI9: on a finite nonempty cue set s, for arbitrary
initial reserves and strictly positive constant loss rates for its members,
at nonnegative time t some reserve is positive exactly before the maximum
of the positive-part initial-reserve/rate clocks. This proves the exact
finite-family loss time in the constant-rate reference, including initially
nonpositive cues. Variable rates and changing cue availability need envelopes. -/
theorem constant_family_loss {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (initial rate : I → ℝ) {t : ℝ} (ht : 0 ≤ t) (hr : ∀ i ∈ s, 0 < rate i) :
    (∃ i ∈ s, 0 < initial i - rate i * t) ↔
      t < s.sup' hs (fun i ↦ max (initial i) 0 / rate i) := by
  rw [Finset.lt_sup'_iff]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  rw [lt_div_iff₀ (hr i hi), lt_max_iff,
    or_iff_left (not_lt.mpr (mul_nonneg ht (hr i hi).le))]
  constructor <;> intro h <;> nlinarith

/-- SW1 SW10: for a needed share q in [0,1], supplied lower/upper bounds
on useful input and rest load bound the signed reserve by the corresponding
crossed endpoints. All six input bounds are at one time and may be signed.
This proves the envelope algebra, not the source's first-return infimum. -/
theorem signed_reserve_envelope {q J L jlo jhi llo lhi : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hj : jlo ≤ J ∧ J ≤ jhi)
    (hl : llo ≤ L ∧ L ≤ lhi) :
    (1 - q) * jlo - q * lhi ≤ (1 - q) * J - q * L ∧
    (1 - q) * J - q * L ≤ (1 - q) * jhi - q * llo := by
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hj.1),
    mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hj.2),
    mul_nonneg hq (sub_nonneg.mpr hl.1), mul_nonneg hq (sub_nonneg.mpr hl.2)]

/-- SW1 SW14: any real probability value p between supplied bounds lo and
hi is within half their width of their midpoint. These two inequalities are
the only hypotheses. This proves the error arithmetic; the Brownian passage
bounds themselves are not constructed here. -/
theorem passage_midpoint_error {p lo hi : ℝ} (hl : lo ≤ p) (hu : p ≤ hi) :
    |p - (lo + hi) / 2| ≤ (hi - lo) / 2 := by
  rw [abs_le]
  constructor <;> linarith

/-- SW1 SW14: if lo ≤ p ≤ hi, the error fraction ε is nonnegative and
half the width is at most ε times lo, the midpoint error is at most ε times p.
This is the sufficient relative-error certificate conditional on both passage
bounds; it needs no independence premise and does not establish those bounds. -/
theorem passage_midpoint_relative {p lo hi ε : ℝ} (hl : lo ≤ p) (hu : p ≤ hi)
    (he : 0 ≤ ε) (hw : (hi - lo) / 2 ≤ ε * lo) :
    |p - (lo + hi) / 2| ≤ ε * p := by
  exact (passage_midpoint_error hl hu).trans (hw.trans (mul_le_mul_of_nonneg_left hl he))

end
end MindFormal
