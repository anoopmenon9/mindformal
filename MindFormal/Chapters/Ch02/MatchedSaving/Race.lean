import MindFormal.Equations.FirstCrossing
import MindFormal.Equations.NativeRaceCertificate
import MindFormal.Equations.TargetCompletion
import MindFormal.Chapters.Ch02.MatchedSaving.Pool
set_option linter.style.header false

namespace MindFormal.MatchedSaving
noncomputable section
open Set

/-- M3: N's strict finite-horizon hit implies its finite reachable branch. -/
theorem reachable_of_deadline {nu target need H : ℝ} (ha : 0 < target)
    (hit : need < referenceActivity nu target 0 H) : need < target := by
  have he := mul_pos ha (Real.exp_pos (-nu * H))
  dsimp [referenceActivity] at hit
  nlinarith

/-- M3: a strict ratio gives the earlier logarithmic G hit, including
the proof that G is reachable; no first-response conclusion is a premise. -/
theorem earlier_passage {nu aG aN hG hN H : ℝ} (hnu : 0 < nu)
    (haG : 0 < aG) (haN : 0 < aN) (hhG : 0 < hG) (hhN : 0 < hN)
    (horizon : hN < referenceActivity nu aN 0 H)
    (ratio : hG / hN < aG / aN) :
    hG < aG ∧ 0 < passageTime nu aG 0 hG ∧
      passageTime nu aG 0 hG < passageTime nu aN 0 hN ∧
      passageTime nu aN 0 hN ≤ H := by
  have hNreachable := reachable_of_deadline haN horizon
  have cross := (div_lt_div_iff₀ hhN haN).mp ratio
  have hGreached : hG < aG := by nlinarith [mul_pos haG (sub_pos.mpr hNreachable)]
  have fractions : hG / aG < hN / aN :=
    (div_lt_div_iff₀ haG haN).mpr (by nlinarith)
  have times : passageTime nu aG 0 hG < passageTime nu aN 0 hN := by
    rw [lt_iff_not_ge, passageTime_le_iff_fraction hnu hhN hNreachable hhG hGreached]
    simpa [climbFraction] using not_le.mpr fractions
  exact ⟨hGreached, passageTime_pos hnu hhG hGreached, times,
    (qualification_iff hnu hhN hNreachable).mp horizon.le⟩

/-- M3: the first-hit ordering is exactly the headroom-ratio test.
An unreachable G is included in the reverse direction. -/
theorem strict_race_iff {nu aG aN hG hN H : ℝ} (hnu : 0 < nu)
    (haG : 0 < aG) (haN : 0 < aN) (hhG : 0 < hG) (hhN : 0 < hN)
    (horizon : hN < referenceActivity nu aN 0 H) :
    (∃ t ∈ Icc (0 : ℝ) H,
      hG ≤ referenceActivity nu aG 0 t ∧ referenceActivity nu aN 0 t < hN) ↔
      hG / hN < aG / aN := by
  constructor
  · rintro ⟨t, _, hG, hN⟩
    rw [div_lt_div_iff₀ hhN haN]
    dsimp [referenceActivity] at hG hN
    nlinarith [mul_le_mul_of_nonneg_right hG haN.le,
      mul_lt_mul_of_pos_left hN haG]
  · intro ratio
    obtain ⟨hGreached, ht0, htN, htH⟩ := earlier_passage hnu haG haN hhG hhN horizon ratio
    refine ⟨passageTime nu aG 0 hG, ⟨ht0.le, htN.le.trans htH⟩,
      (referenceActivity_at_passage hnu hhG hGreached).ge, ?_⟩
    exact lt_of_not_ge fun h ↦ (not_le_of_gt htN)
      ((qualification_iff hnu hhN (reachable_of_deadline haN horizon)).mp h)

/-- M3 applied to V's actual first-event definition for the held comparison.
The score/headroom calibration and all competing-output exclusions concern
the reference coefficients. No event or winning label is supplied. -/
theorem native_strict_race {N : ℕ} {nu aG aN hG hN H bar : ℝ}
    {score : ℝ → Fin N → ℝ} (go stay : Fin N)
    (hnu : 0 < nu) (haG : 0 < aG) (haN : 0 < aN)
    (hhG : 0 < hG) (hhN : 0 < hN)
    (horizon : hN < referenceActivity nu aN 0 H)
    (readG : ∀ t ∈ Icc (0 : ℝ) H,
      bar ≤ score t go ↔ hG ≤ referenceActivity nu aG 0 t)
    (readN : ∀ t ∈ Icc (0 : ℝ) H,
      bar ≤ score t stay ↔ hN ≤ referenceActivity nu aN 0 t)
    (rivals : ∀ t ∈ Icc (0 : ℝ) H, ∀ j, j ≠ go → j ≠ stay → score t j < bar)
    (search : NativeSearch (fun t j ↦ score t j - bar) score 0 H)
    (ratio : hG / hN < aG / aN) :
    ∃ t ∈ Icc (0 : ℝ) H, search.event = some (t, go) := by
  obtain ⟨hGreached, ht0, htN, htH⟩ := earlier_passage hnu haG haN hhG hhN horizon ratio
  let U := passageTime nu aG 0 hG
  have hU : U ≤ H := htN.le.trans htH
  have hno : ∀ t ∈ Icc (0 : ℝ) U, score t stay < bar := by
    intro t ht
    apply lt_of_not_ge
    intro hq
    have h := (readN t ⟨ht.1, ht.2.trans hU⟩).mp hq
    have hp := (qualification_iff hnu hhN (reachable_of_deadline haN horizon)).mp h
    exact (not_le_of_gt htN) (hp.trans ht.2)
  obtain ⟨t, ht, he⟩ := native_first_certificate search go ht0.le hU
    (fun t ht hneg _ ↦ (not_lt_of_ge ht hneg).elim)
    (sub_nonneg.mpr ((readG U ⟨ht0.le, hU⟩).mpr
      (referenceActivity_at_passage hnu hhG hGreached).ge)) (by
        intro t ht j hj hq
        have hneg : score t j < bar := by
          by_cases hs : j = stay
          · simpa [hs] using hno t ht
          · exact rivals t ⟨ht.1, ht.2.trans hU⟩ j hj hs
        exact False.elim ((not_le_of_gt hneg) (sub_nonneg.mp hq)))
  exact ⟨t, ⟨ht.1, ht.2.trans hU⟩, he⟩

/-- M9's strip radius is exactly the allowance needed to separate the
raised G barrier from the lowered N barrier. -/
theorem inner_yes_ratio {hG hN eG eN R : ℝ} (hn : 0 < hN)
    (he : eN < hN) :
    hG / hN < R - (eG + R * eN) / hN ↔
      (hG + eG) / (hN - eN) < R := by
  rw [div_lt_iff₀ (sub_pos.mpr he), lt_sub_iff_add_lt, ← add_div,
    div_lt_iff₀ hn]
  constructor <;> intro h <;> nlinarith

/-- The other side of the same strip lowers G and raises N. -/
theorem inner_no_ratio {hG hN eG eN R : ℝ} (hn : 0 < hN)
    (he : 0 < hN + eN) :
    R + (eG + R * eN) / hN < hG / hN ↔
      R < (hG - eG) / (hN + eN) := by
  have hid : R + (eG + R * eN) / hN = (R * hN + eG + R * eN) / hN := by
    field_simp
    ring
  rw [hid, div_lt_div_iff₀ hn hn, lt_div_iff₀ he]
  constructor <;> intro h <;> nlinarith

/-- M9: separated activity-unit barriers force the original search's first
event. These guard implications are a pathwise helper, and must be derived
from primitive read/box estimates before any clause can use this result. -/
theorem native_barrier_first {N : ℕ} {nu aW aJ hW hJ H : ℝ}
    {guard score : ℝ → Fin N → ℝ} (w j : Fin N)
    (hnu : 0 < nu) (haW : 0 < aW) (haJ : 0 < aJ) (hhW : 0 < hW)
    (horizon : hW < referenceActivity nu aW 0 H)
    (separated : hW / aW < hJ / aJ)
    (search : NativeSearch guard score 0 H)
    (upper : ∀ t ∈ Icc (0 : ℝ) H,
      hW ≤ referenceActivity nu aW 0 t → 0 ≤ guard t w)
    (lower : ∀ t ∈ Icc (0 : ℝ) H,
      referenceActivity nu aJ 0 t < hJ → guard t j < 0)
    (rivals : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, i ≠ w → i ≠ j → guard t i < 0) :
    ∃ t ∈ Icc (0 : ℝ) H, search.event = some (t, w) := by
  have hr := reachable_of_deadline haW horizon
  let U := passageTime nu aW 0 hW
  have hu0 : 0 < U := passageTime_pos hnu hhW hr
  have huH : U ≤ H := (qualification_iff hnu hhW hr).mp horizon.le
  have hex : referenceActivity nu aW 0 U = hW :=
    referenceActivity_at_passage hnu hhW hr
  have atU : referenceActivity nu aJ 0 U < hJ := by
    have hc := (div_lt_div_iff₀ haW haJ).mp separated
    dsimp [referenceActivity] at hex ⊢
    nlinarith
  have quiet : ∀ t ∈ Icc (0 : ℝ) U, guard t j < 0 := by
    intro t ht
    apply lower t ⟨ht.1, ht.2.trans huH⟩
    exact (referenceActivity_strictMono hnu haJ).monotone ht.2 |>.trans_lt atU
  obtain ⟨t, ht, he⟩ := native_first_certificate search w hu0.le huH
    (fun t ht hn _ ↦ (not_lt_of_ge ht hn).elim)
    (upper U ⟨hu0.le, huH⟩ hex.ge) (by
      intro t ht i hi hq
      have hneg : guard t i < 0 := by
        by_cases he : i = j
        · simpa [he] using quiet t ht
        · exact rivals t ⟨ht.1, ht.2.trans huH⟩ i hi he
      exact ((not_le_of_gt hneg) hq).elim)
  exact ⟨t, ⟨ht.1, ht.2.trans huH⟩, he⟩

/-- Reply by H includes the whole strip: one raised N hit and exclusion of
all other outputs suffice; a binary winner is derived, not assumed. -/
theorem native_binary_reply {N : ℕ} {guard score : ℝ → Fin N → ℝ} {H : ℝ}
    (go stay : Fin N) (search : NativeSearch guard score 0 H) (hH : 0 ≤ H)
    (qualifies : 0 ≤ guard H stay)
    (rivals : ∀ t ∈ Icc (0 : ℝ) H, ∀ j, j ≠ go → j ≠ stay → guard t j < 0) :
    ∃ t ∈ Icc (0 : ℝ) H, search.event = some (t, go) ∨
      search.event = some (t, stay) := by
  cases he : search.event with
  | none => exact ((not_lt_of_ge qualifies) (search.deferred he H ⟨hH, le_rfl⟩ stay)).elim
  | some p =>
    obtain ⟨ht0, htH, hq⟩ := search.attained p.1 p.2 he
    refine ⟨p.1, ⟨ht0, htH⟩, ?_⟩
    by_cases hg : p.2 = go
    · exact Or.inl (congrArg some (Prod.ext rfl hg))
    · have hn : p.2 = stay := by
        by_contra hn
        exact (not_le_of_gt (rivals p.1 ⟨ht0, htH⟩ p.2 hg hn)) hq
      exact Or.inr (congrArg some (Prod.ext rfl hn))

/-- M3: away from a tie the reference native first act is exactly the
headroom-ratio test, including the unreachable-G case. -/
theorem native_off_tie {N : ℕ} {nu aG aN hG hN H bar : ℝ}
    {score : ℝ → Fin N → ℝ} (go stay : Fin N) (distinct : go ≠ stay)
    (hnu : 0 < nu) (haG : 0 < aG) (haN : 0 < aN)
    (hhG : 0 < hG) (hhN : 0 < hN)
    (horizon : hN < referenceActivity nu aN 0 H)
    (readG : ∀ t ∈ Icc (0 : ℝ) H,
      bar ≤ score t go ↔ hG ≤ referenceActivity nu aG 0 t)
    (readN : ∀ t ∈ Icc (0 : ℝ) H,
      bar ≤ score t stay ↔ hN ≤ referenceActivity nu aN 0 t)
    (rivals : ∀ t ∈ Icc (0 : ℝ) H, ∀ j, j ≠ go → j ≠ stay → score t j < bar)
    (search : NativeSearch (fun t j ↦ score t j - bar) score 0 H)
    (noTie : hG / hN ≠ aG / aN) :
    (∃ t ∈ Icc (0 : ℝ) H, search.event = some (t, go)) ↔ hG / hN < aG / aN := by
  constructor
  · rintro ⟨t, ht, he⟩
    by_contra hnot
    have hratio : aG / aN < hG / hN := lt_of_le_of_ne (le_of_not_gt hnot) noTie.symm
    have cross := (div_lt_div_iff₀ haN hhN).mp hratio
    have sep : hN / aN < hG / aG := (div_lt_div_iff₀ haN haG).mpr (by nlinarith)
    obtain ⟨s, _, hs⟩ := native_barrier_first stay go hnu haN haG hhN horizon sep search
      (fun t ht hq ↦ sub_nonneg.mpr ((readN t ht).mpr hq))
      (fun t ht hn ↦ sub_neg.mpr (lt_of_not_ge fun hq ↦
        (not_le_of_gt hn) ((readG t ht).mp hq)))
      (fun t ht i hi hn ↦ sub_neg.mpr (rivals t ht i hn hi))
    have hp := Option.some.inj (he.symm.trans hs)
    exact distinct (congrArg Prod.snd hp)
  · exact native_strict_race go stay hnu haG haN hhG hhN horizon readG readN rivals search

/-- V's equality convention at a simultaneous first hit: equal threshold
scores are resolved by the fixed Fin order. This is not an external argmax. -/
theorem first_tie_priority {N : ℕ} {score : ℝ → Fin N → ℝ} {H U bar : ℝ}
    (go stay : Fin N) (priority : go ≤ stay)
    (search : NativeSearch (fun t i ↦ score t i - bar) score 0 H)
    (hU : U ∈ Icc (0 : ℝ) H)
    (before : ∀ t ∈ Ico (0 : ℝ) U, ∀ i, score t i < bar)
    (atG : score U go = bar) (atN : score U stay = bar)
    (rivals : ∀ i, i ≠ go → i ≠ stay → score U i < bar) :
    search.event = some (U, go) := by
  cases he : search.event with
  | none =>
    have hn := search.deferred he U hU go
    rw [atG, sub_self] at hn
    exact (lt_irrefl 0 hn).elim
  | some p =>
    obtain ⟨ht0, htH, hq⟩ := search.attained p.1 p.2 he
    have htime : p.1 = U := by
      apply le_antisymm
      · by_contra hn
        have hn' := search.earliest p.1 p.2 he U hU.1 (lt_of_not_ge hn) go
        rw [atG, sub_self] at hn'
        exact lt_irrefl 0 hn'
      · by_contra hn
        exact (not_le_of_gt (before p.1 ⟨ht0, lt_of_not_ge hn⟩ p.2)) (sub_nonneg.mp hq)
    have hlabel : p.2 = go := by
      by_cases hg : p.2 = go
      · exact hg
      have hn : p.2 = stay := by
        by_contra hn
        exact (not_le_of_gt (rivals p.2 hg hn)) (by simpa [htime] using sub_nonneg.mp hq)
      have hp := search.priority p.1 p.2 he go
        (by rw [htime, atG, sub_self]) (by rw [htime, hn, atG, atN])
      exact le_antisymm hp (by simpa [hn] using priority)
    exact congrArg some (Prod.ext htime hlabel)

/-- M3's equality case is a simultaneous first qualification, with both
continuous scores exactly at the bar. The original V priority picks the
smaller label, including general monotone calibrated reads. -/
theorem native_tie {N : ℕ} {nu aG aN hG hN H bar : ℝ}
    {score : ℝ → Fin N → ℝ} (go stay : Fin N)
    (hnu : 0 < nu) (haG : 0 < aG) (haN : 0 < aN)
    (hhN : 0 < hN)
    (horizon : hN < referenceActivity nu aN 0 H)
    (readG : ∀ t ∈ Icc (0 : ℝ) H,
      bar ≤ score t go ↔ hG ≤ referenceActivity nu aG 0 t)
    (readN : ∀ t ∈ Icc (0 : ℝ) H,
      bar ≤ score t stay ↔ hN ≤ referenceActivity nu aN 0 t)
    (rivals : ∀ t ∈ Icc (0 : ℝ) H, ∀ j, j ≠ go → j ≠ stay → score t j < bar)
    (search : NativeSearch (fun t j ↦ score t j - bar) score 0 H)
    (tie : hG / hN = aG / aN) :
    search.event = some (passageTime nu aN 0 hN, min go stay) := by
  let U := passageTime nu aN 0 hN
  have hn := reachable_of_deadline haN horizon
  have hu0 : 0 < U := passageTime_pos hnu hhN hn
  have huH : U ≤ H := (qualification_iff hnu hhN hn).mp horizon.le
  have atN : referenceActivity nu aN 0 U = hN := referenceActivity_at_passage hnu hhN hn
  have cross := (div_eq_div_iff hhN.ne' haN.ne').mp tie
  have atG : referenceActivity nu aG 0 U = hG := by
    dsimp [referenceActivity] at atN ⊢
    nlinarith
  have before : ∀ t ∈ Ico (0 : ℝ) U, ∀ i, score t i < bar := by
    intro t ht i
    have htH : t ∈ Icc (0 : ℝ) H := ⟨ht.1, ht.2.le.trans huH⟩
    by_cases hg : i = go
    · subst i
      have hn : referenceActivity nu aG 0 t < hG :=
        (referenceActivity_strictMono hnu haG ht.2).trans_eq atG
      exact lt_of_not_ge fun hq ↦ (not_le_of_gt hn) ((readG t htH).mp hq)
    · by_cases hj : i = stay
      · subst i
        have hn : referenceActivity nu aN 0 t < hN :=
          (referenceActivity_strictMono hnu haN ht.2).trans_eq atN
        exact lt_of_not_ge fun hq ↦ (not_le_of_gt hn) ((readN t htH).mp hq)
      · exact rivals t htH i hg hj
  have atbar (i : Fin N) (hi : bar ≤ score U i) : score U i = bar := by
    have hclosed : IsClosed {t ∈ Icc (0 : ℝ) H | score t i - bar ≤ 0} :=
      isClosed_Icc.isClosed_le (search.continuous_guard i) continuousOn_const
    have hmem : U ∈ closure (Ico (0 : ℝ) U) := by
      rw [closure_Ico hu0.ne]
      exact ⟨hu0.le, le_rfl⟩
    have hsub : Ico (0 : ℝ) U ⊆ {t ∈ Icc (0 : ℝ) H | score t i - bar ≤ 0} := by
      intro t ht
      exact ⟨⟨ht.1, ht.2.le.trans huH⟩, sub_nonpos.mpr (before t ht i).le⟩
    have hb := hclosed.closure_subset_iff.mpr hsub hmem
    linarith [hb.2]
  have ag := atbar go ((readG U ⟨hu0.le, huH⟩).mpr atG.ge)
  have an := atbar stay ((readN U ⟨hu0.le, huH⟩).mpr atN.ge)
  rcases le_total go stay with hp | hp
  · rw [min_eq_left hp]
    exact first_tie_priority go stay hp search ⟨hu0.le, huH⟩ before ag an
      (rivals U ⟨hu0.le, huH⟩)
  · rw [min_eq_right hp]
    exact first_tie_priority stay go hp search ⟨hu0.le, huH⟩ before an ag
      (fun i hi hj ↦ rivals U ⟨hu0.le, huH⟩ i hj hi)

end
end MindFormal.MatchedSaving
