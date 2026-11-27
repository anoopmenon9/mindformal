import MindFormal.Run.ReferenceConvolution
import MindFormal.Run.WritingVariation
import MindFormal.Chapters.Ch04.Reports
import MindFormal.Chapters.Ch05.Availability
import MindFormal.Chapters.Ch05.ConsistentReports
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
The definitions, lemmas and general forms (`…_general`, for any case of noise) that
chapter 5's clause theorems in `Chapters/Ch05` use. Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- For any case of noise. At the constant case this theorem is
`result_05_10_clause_2`. -/
theorem result_05_10_clause_2_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {A B w b r base k₁ k₂ P Q : ℝ}
    (hw : 0 ≤ w) (hr : 0 ≤ r) (hb : 0 < b) (hk : 0 ≤ k₁) (hkk : k₁ < k₂)
    (hP : b < P) (hQ : b < Q)
    (hactive : 0 < overlapAssociate A B (experiment.data.data.activity.g) w b Q)
    (hPeq : P = base + r * w * overlapItems A B (experiment.data.data.activity.g) P +
      b * k₁ * overlapAssociate A B (experiment.data.data.activity.g) w b P)
    (hQeq : Q = base + r * w * overlapItems A B (experiment.data.data.activity.g) Q +
      b * k₂ * overlapAssociate A B (experiment.data.data.activity.g) w b Q)
    (hAdriven : 0 < A / P - experiment.data.data.activity.g)
    (hBdriven : 0 < B / P - experiment.data.data.activity.g) :
    (A / Q - experiment.data.data.activity.g < A / P - experiment.data.data.activity.g ∧
      max (A / Q - experiment.data.data.activity.g) 0 <
        max (A / P - experiment.data.data.activity.g) 0) ∧
    (B / Q - experiment.data.data.activity.g < B / P - experiment.data.data.activity.g ∧
      max (B / Q - experiment.data.data.activity.g) 0 <
        max (B / P - experiment.data.data.activity.g) 0) := by
  set g := experiment.data.data.activity.g with hg
  have hg0 : 0 < g := experiment.data.data.activity.g_pos
  have hP0 : 0 < P := hb.trans hP
  have hA : 0 < A := by
    have h1 : g < A / P := by linarith
    have h2 := (lt_div_iff₀ hP0).mp h1
    nlinarith
  have hB : 0 < B := by
    have h1 : g < B / P := by linarith
    have h2 := (lt_div_iff₀ hP0).mp h1
    nlinarith
  have hPQ : P < Q := overlap_pool_increases (by linarith) hg0.le hw hr hb hk hkk hP hQ
    hactive hPeq hQeq
  have key (I : ℝ) (hI : 0 < I) (hdriven : 0 < I / P - g) :
      I / Q - g < I / P - g ∧ max (I / Q - g) 0 < max (I / P - g) 0 := by
    have hlt := overlap_item_decreases (g := g) hI hP0 hPQ
    refine ⟨hlt, ?_⟩
    rw [max_eq_left hdriven.le]
    exact max_lt hlt hdriven
  exact ⟨key A hA hAdriven, key B hB hBdriven⟩

/-- For any case of noise. At the constant case this theorem is
`result_05_15_clause_2`. -/
theorem result_05_15_clause_2_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {Δ start need : ℝ} (hΔ : 0 < Δ) (hstart : 0 ≤ start) (hfail : start < need)
    (M : ℕ) (hwait : need ≤ initialWait (experiment.data.data.activity.ν) Δ 0 start M) :
    M = 0 := by
  by_contra hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hM
  have hν := experiment.data.data.activity.ν_pos
  have hexp : Real.exp (-(experiment.data.data.activity.ν) * ((M : ℝ) - 1) * Δ) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ (experiment.data.data.activity.ν) * ((M : ℝ) - 1) * Δ :=
      mul_nonneg (mul_nonneg hν.le (by linarith)) hΔ.le
    linarith
  simp only [initialWait, sub_zero, zero_add] at hwait
  nlinarith [mul_le_mul_of_nonneg_left hexp hstart]

/-- 05.18: the summed item activity on the active branch, V/P-n*g, for summed
residue input V over n tested items, gate g and full pool P. -/
def overlapSum (V m g P : ℝ) : ℝ := V / P - m * g

/-- 05.18: a common associate's active equilibrium (wS-gP)/(P-b), with cue
weight w and self-gain b, at full pool P. -/
def overlapShared (V m g w b P : ℝ) : ℝ := (w * overlapSum V m g P - g * P) / (P - b)

/-- 05.18 (18.2)--(18.3): with nonnegative summed input V, gate g, cue weight w
and associate count r, positive self-gain b, overlaps 0<=k₁<k₂, both pools
above b and a strictly positive common-associate expression at the second
pool, the two displayed full-pool identities force a strictly larger pool. -/
theorem overlapSum_pool_increases {V m g w b r base k₁ k₂ P Q : ℝ}
    (hV : 0 ≤ V) (hg : 0 ≤ g) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (hb : 0 < b) (hk : 0 ≤ k₁) (hkk : k₁ < k₂) (hQ : b < Q)
    (hactive : 0 < overlapShared V m g w b Q)
    (hPeq : P = base + V + r * w * overlapSum V m g P + b * k₁ * overlapShared V m g w b P)
    (hQeq : Q = base + V + r * w * overlapSum V m g Q + b * k₂ * overlapShared V m g w b Q) :
    P < Q := by
  by_contra h
  have hQP : Q ≤ P := le_of_not_gt h
  have hQ0 : 0 < Q := hb.trans hQ
  have hS : overlapSum V m g P ≤ overlapSum V m g Q := by
    unfold overlapSum
    exact sub_le_sub_right (div_le_div_of_nonneg_left hV hQ0 hQP) _
  have hbase : r * w * overlapSum V m g P ≤ r * w * overlapSum V m g Q :=
    mul_le_mul_of_nonneg_left hS (mul_nonneg hr hw)
  have hpartQ : b * k₁ * overlapShared V m g w b Q < b * k₂ * overlapShared V m g w b Q :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hkk hb) hactive
  by_cases hactiveP : 0 ≤ overlapShared V m g w b P
  · have hden : 0 < Q - b := sub_pos.mpr hQ
    have hdenP : 0 < P - b := by linarith
    have hn : 0 ≤ w * overlapSum V m g P - g * P := by
      have hh := (le_div_iff₀ hdenP).1 hactiveP
      simpa only [zero_mul] using hh
    have hnum : w * overlapSum V m g P - g * P ≤ w * overlapSum V m g Q - g * Q := by
      nlinarith [mul_le_mul_of_nonneg_left hS hw, mul_le_mul_of_nonneg_left hQP hg]
    have hAssoc : overlapShared V m g w b P ≤ overlapShared V m g w b Q := by
      unfold overlapShared
      exact div_le_div₀ (hn.trans hnum) hnum hden (by linarith)
    have hpart : b * k₁ * overlapShared V m g w b P ≤ b * k₁ * overlapShared V m g w b Q :=
      mul_le_mul_of_nonneg_left hAssoc (mul_nonneg hb.le hk)
    linarith
  · have hpart : b * k₁ * overlapShared V m g w b P ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb.le hk) (le_of_not_ge hactiveP)
    have hpos : 0 < b * k₂ * overlapShared V m g w b Q :=
      mul_pos (mul_pos hb (lt_of_le_of_lt hk hkk)) hactive
    linarith

/-- 05.18 (18.7): balanced uniform probes of the tested set give the reference
accuracy one half plus one half of the fraction of tested items whose activity
A_i/P-g clears its learned cutoff, at full pool P and gate g. -/
def probeAccuracy {ι : Type*} (tested : Finset ι) (A need : ι → ℝ) (g P : ℝ) : ℝ :=
  1/2 + ((tested.filter (fun i ↦ need i ≤ A i / P - g)).card : ℝ) / (2 * tested.card)

/-- 05.18 (18.7): with nonnegative item inputs and 0<P<=Q, the reference probe
accuracy at the larger pool is no greater. Every summand is a threshold count
that can only lose items as the pool grows. -/
theorem probeAccuracy_antitone {ι : Type*} (tested : Finset ι) (A need : ι → ℝ) {g P Q : ℝ}
    (hA : ∀ i ∈ tested, 0 ≤ A i) (hP : 0 < P) (hPQ : P ≤ Q) :
    probeAccuracy tested A need g Q ≤ probeAccuracy tested A need g P := by
  unfold probeAccuracy
  have hc := probe_count_pool_antitone tested A need (g := g) hP hPQ hA
  have hd : (0 : ℝ) ≤ 2 * tested.card := by positivity
  gcongr

/-- For any case of noise. At the constant case this theorem is
`result_05_18_clause_1`. -/
theorem result_05_18_clause_1_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {ι : Type*} (first second : Finset ι) (A need : ι → ℝ) {base r w Pa P0 : ℝ}
    (hpos : ∀ i ∈ second, 0 < A i) (hne : second.Nonempty)
    (hgate : ∀ i ∈ second, experiment.data.data.activity.g < A i / Pa)
    (hrw : 0 ≤ r * w) (hPa : 0 < Pa) (hP0 : 0 < P0)
    (hfirst : ∀ i ∈ first, 0 ≤ A i)
    (hPa_eq : Pa = base + (∑ i ∈ first, A i) + r * w *
      overlapSum (∑ i ∈ first, A i) first.card (experiment.data.data.activity.g) Pa)
    (hP0_eq : P0 = base + ((∑ i ∈ first, A i) + ∑ i ∈ second, A i) + r * w *
      overlapSum ((∑ i ∈ first, A i) + ∑ i ∈ second, A i) (first.card + second.card)
        (experiment.data.data.activity.g) P0) :
    Pa < P0 ∧
    (∀ i ∈ first, 0 < A i → A i / P0 - experiment.data.data.activity.g <
      A i / Pa - experiment.data.data.activity.g) ∧
    probeAccuracy first A need (experiment.data.data.activity.g) P0 ≤
      probeAccuracy first A need (experiment.data.data.activity.g) Pa := by
  set g := experiment.data.data.activity.g with hg
  set VT := ∑ i ∈ first, A i with hVT
  set VD := ∑ i ∈ second, A i with hVD
  have hVT0 : 0 ≤ VT := Finset.sum_nonneg hfirst
  have hgateSum : (second.card : ℝ) * g < VD / Pa := by
    have h1 : ∑ i ∈ second, g < ∑ i ∈ second, A i / Pa := Finset.sum_lt_sum_of_nonempty hne hgate
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div] at h1
    exact h1
  have hVD0 : 0 < VD := Finset.sum_pos hpos hne
  have hlt : Pa < P0 := by
    by_contra h
    have hle : P0 ≤ Pa := le_of_not_gt h
    have hdiv : (VT + VD) / Pa ≤ (VT + VD) / P0 :=
      div_le_div_of_nonneg_left (by linarith) hP0 hle
    have hmono : r * w * overlapSum (VT + VD) (first.card + second.card) g Pa ≤
        r * w * overlapSum (VT + VD) (first.card + second.card) g P0 := by
      apply mul_le_mul_of_nonneg_left _ hrw
      unfold overlapSum
      linarith
    have hsplit : r * w * overlapSum (VT + VD) (first.card + second.card) g Pa =
        r * w * overlapSum VT first.card g Pa + r * w * (VD / Pa - second.card * g) := by
      unfold overlapSum
      rw [add_div]
      ring
    have hext : 0 ≤ r * w * (VD / Pa - second.card * g) :=
      mul_nonneg hrw (by linarith)
    linarith
  refine ⟨hlt, fun i _ hi ↦ overlap_item_decreases hi hPa hlt, ?_⟩
  exact probeAccuracy_antitone first A need hfirst hPa hlt.le

/-- For any case of noise. At the constant case this theorem is
`result_05_18_clause_2`. -/
theorem result_05_18_clause_2_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {ι : Type*} (items : Finset ι) (A : ι → ℝ) {w b r base k₁ k₂ P Q : ℝ}
    (hA : ∀ i ∈ items, 0 ≤ A i) (hw : 0 ≤ w) (hr : 0 ≤ r) (hb : 0 < b) (hk : 0 ≤ k₁)
    (hkk : k₁ < k₂) (hP : b < P) (hQ : b < Q)
    (hactive : 0 < overlapShared (∑ i ∈ items, A i) items.card
      (experiment.data.data.activity.g) w b Q)
    (hPeq : P = base + (∑ i ∈ items, A i) + r * w * overlapSum (∑ i ∈ items, A i) items.card
      (experiment.data.data.activity.g) P + b * k₁ * overlapShared (∑ i ∈ items, A i)
        items.card (experiment.data.data.activity.g) w b P)
    (hQeq : Q = base + (∑ i ∈ items, A i) + r * w * overlapSum (∑ i ∈ items, A i) items.card
      (experiment.data.data.activity.g) Q + b * k₂ * overlapShared (∑ i ∈ items, A i)
        items.card (experiment.data.data.activity.g) w b Q) :
    P < Q ∧ ∀ i ∈ items, 0 < A i → A i / Q - experiment.data.data.activity.g <
      A i / P - experiment.data.data.activity.g := by
  have hPQ : P < Q := overlapSum_pool_increases (Finset.sum_nonneg hA)
    experiment.data.data.activity.g_pos.le hw hr hb hk hkk hQ hactive hPeq hQeq
  exact ⟨hPQ, fun i _ hi ↦ overlap_item_decreases hi (hb.trans hP) hPQ⟩

/-- For any case of noise. At the constant case this theorem is
`result_05_18_clause_3`. -/
theorem result_05_18_clause_3_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {ι : Type*} (items tested : Finset ι) (A need : ι → ℝ) {w b r base k₁ k₂ P Q : ℝ}
    (hA : ∀ i ∈ items, 0 ≤ A i) (htested : tested ⊆ items) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (hb : 0 < b) (hk : 0 ≤ k₁) (hkk : k₁ < k₂) (hP : b < P) (hQ : b < Q)
    (hactive : 0 < overlapShared (∑ i ∈ items, A i) items.card
      (experiment.data.data.activity.g) w b Q)
    (hPeq : P = base + (∑ i ∈ items, A i) + r * w * overlapSum (∑ i ∈ items, A i) items.card
      (experiment.data.data.activity.g) P + b * k₁ * overlapShared (∑ i ∈ items, A i)
        items.card (experiment.data.data.activity.g) w b P)
    (hQeq : Q = base + (∑ i ∈ items, A i) + r * w * overlapSum (∑ i ∈ items, A i) items.card
      (experiment.data.data.activity.g) Q + b * k₂ * overlapShared (∑ i ∈ items, A i)
        items.card (experiment.data.data.activity.g) w b Q) :
    probeAccuracy tested A need (experiment.data.data.activity.g) Q ≤
      probeAccuracy tested A need (experiment.data.data.activity.g) P := by
  have hPQ := (result_05_18_clause_2_general experiment items A hA hw hr hb hk hkk hP hQ hactive
    hPeq hQeq).1
  exact probeAccuracy_antitone tested A need (fun i hi ↦ hA i (htested hi)) (hb.trans hP)
    hPQ.le

/-- For any case of noise. At the constant case this theorem is
`result_05_25_clause_3`. -/
theorem result_05_25_clause_3_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {C : Type*} [Fintype C] (presence activity : C → ℝ) (receiver input m c : ℝ) (b : C)
    (hm : 0 < m)
    (hd : 0 < experiment.data.data.β * receiver +
      (1 - experiment.data.data.β) * ∑ j, presence j * activity j)
    (hc : 0 < c) :
    let β := experiment.data.data.β
    let forcing := (1 - β) * input + β * receiver
    let decay := β * receiver + (1 - β) * ∑ j, presence j * activity j
    let row := fun t j ↦ presence j * referenceActivity (m * decay) (forcing / decay) 0 t
    let limit := presence b * forcing / decay
    (∀ i t, HasDerivAt (fun s ↦ row s i)
      (m * writerFactor β (presence i) receiver (input - ∑ j, row t j * activity j)
        (row t i)) t) ∧
    row 0 b = 0 ∧
    (c < limit → (row ((1 / (m * decay)) * Real.log (limit / (limit - c))) b = c ∧
      (∀ t, 0 ≤ t → t < (1 / (m * decay)) * Real.log (limit / (limit - c)) → row t b < c) ∧
      (∀ t, (1 / (m * decay)) * Real.log (limit / (limit - c)) < t → c < row t b))) ∧
    (limit ≤ c → ∀ t, 0 ≤ t → row t b < c) := by
  intro β forcing decay row limit
  have hmd : 0 < m * decay := mul_pos hm hd
  have hrow (t : ℝ) : row t b = limit * (1 - Real.exp (-(m * decay) * t)) := by
    simp only [row, limit, referenceActivity]
    field_simp
    ring
  refine ⟨fun i t ↦ full_row_solution presence activity β receiver input m hd.ne' i t, ?_, ?_, ?_⟩
  · rw [hrow]
    simp
  · intro hlim
    have hl0 : 0 < limit := hc.trans hlim
    have hgap : 0 < limit - c := sub_pos.mpr hlim
    set tc := (1 / (m * decay)) * Real.log (limit / (limit - c)) with htc
    have hexp_tc : Real.exp (-(m * decay) * tc) = (limit - c) / limit := by
      have h1 : -(m * decay) * tc = -Real.log (limit / (limit - c)) := by
        rw [htc, neg_mul, ← mul_assoc, mul_one_div_cancel hmd.ne', one_mul]
      rw [h1, Real.exp_neg, Real.exp_log (div_pos hl0 hgap), inv_div]
    have hmono (t : ℝ) : row t b < c ↔ t < tc := by
      rw [hrow]
      have hiff : limit * (1 - Real.exp (-(m * decay) * t)) < c ↔
          Real.exp (-(m * decay) * tc) < Real.exp (-(m * decay) * t) := by
        rw [hexp_tc]
        constructor
        · intro h
          rw [div_lt_iff₀ hl0]
          nlinarith
        · intro h
          rw [div_lt_iff₀ hl0] at h
          nlinarith
      rw [hiff, Real.exp_lt_exp]
      constructor
      · intro h
        nlinarith
      · intro h
        nlinarith
    refine ⟨?_, fun t _ ht ↦ (hmono t).mpr ht, ?_⟩
    · rw [hrow, hexp_tc]
      field_simp
      ring
    · intro t ht
      have hnot : ¬ row t b < c := fun h ↦ (lt_asymm ((hmono t).mp h) ht)
      have hne : row t b ≠ c := by
        intro he
        rw [hrow] at he
        have h1 : Real.exp (-(m * decay) * t) = (limit - c) / limit := by
          rw [eq_div_iff hl0.ne']
          linarith
        rw [← hexp_tc] at h1
        have h2 := Real.exp_injective h1
        have : t = tc := by
          have hne0 : -(m * decay) ≠ 0 := by linarith
          exact mul_left_cancel₀ hne0 h2
        linarith
      exact lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm hne)
  · intro hlim t ht
    rw [hrow]
    have he : 0 < Real.exp (-(m * decay) * t) := Real.exp_pos _
    have he1 : Real.exp (-(m * decay) * t) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      nlinarith
    by_cases hl : 0 < limit
    · nlinarith
    · nlinarith

/-- 05.14 (14.6): the number of row selections, at times d+l+jΔ for
j<r, whose fading reference activity x0·exp(-ν t) is still at least the
report cutoff a. -/
def timelySelections (r : ℕ) (x0 a ν d ℓ Δ : ℝ) : ℕ :=
  ((Finset.range r).filter (fun j : ℕ ↦ a ≤ x0 * Real.exp (-ν * (d + ℓ + (j : ℝ) * Δ)))).card

/-- 05.14 (14.6): with positive start, cutoff and rate, a fading reference
activity x0·exp(-ν t) is at least the cutoff exactly when t is at most the
expiration time L=ν⁻¹log(x0/a). -/
theorem fading_available_iff {x0 a ν t : ℝ} (hx : 0 < x0) (ha : 0 < a) (hν : 0 < ν) :
    a ≤ x0 * Real.exp (-ν * t) ↔ t ≤ Real.log (x0 / a) / ν := by
  rw [le_div_iff₀ hν, ← div_le_iff₀' hx, ← Real.log_le_log_iff (div_pos ha hx)
    (Real.exp_pos _), Real.log_exp, Real.log_div ha.ne' hx.ne', Real.log_div hx.ne' ha.ne']
  constructor <;> intro h <;> linarith

/-- 05.14 (14.6): with positive spacing, the capped periodic count equals the
printed integer form min(r, max(0, 1+⌊(L-first)/Δ⌋)), including endpoint
equality. -/
theorem capped_count_floor (r : ℕ) {first Δ L : ℝ} (hΔ : 0 < Δ) :
    ((min r (periodicReportCount first Δ L) : ℕ) : ℤ) =
      min (r : ℤ) (max 0 (1 + ⌊(L - first) / Δ⌋)) := by
  unfold periodicReportCount
  split_ifs with h
  · have h0 : 0 ≤ (L - first) / Δ := div_nonneg (sub_nonneg.mpr h) hΔ.le
    have hf : (0 : ℤ) ≤ ⌊(L - first) / Δ⌋ := Int.floor_nonneg.mpr h0
    rw [max_eq_right (by linarith), Nat.cast_min, Nat.cast_add, Nat.cast_one,
      Int.natCast_floor_eq_floor h0, add_comm]
  · have hneg : (L - first) / Δ < 0 := div_neg_of_neg_of_pos (by linarith) hΔ
    have hf : ⌊(L - first) / Δ⌋ < 0 := Int.floor_lt.mpr (by exact_mod_cast hneg)
    rw [max_eq_left (by linarith)]
    simp

/-- 05.14: for any finite type size r and function f on positions, summing
f at the image of a fixed index over all permutations gives (r-1)! times the
sum of f, written as r·sum = r!·sum: each position is equally often selected. -/
theorem perm_sum_apply_mul {r : ℕ} (f : Fin r → ℝ) (j : Fin r) :
    (r : ℝ) * ∑ σ : Equiv.Perm (Fin r), f (σ j) = (r.factorial : ℝ) * ∑ q, f q := by
  have hindep (j' : Fin r) : ∑ σ : Equiv.Perm (Fin r), f (σ j) =
      ∑ σ : Equiv.Perm (Fin r), f (σ j') := by
    apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap j j'))
    intro σ
    simp [Equiv.Perm.mul_apply]
  have hall : ∑ j' : Fin r, ∑ σ : Equiv.Perm (Fin r), f (σ j') =
      ∑ σ : Equiv.Perm (Fin r), ∑ q, f q := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    exact Equiv.sum_comp σ f
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin r))).card = r.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  calc (r : ℝ) * ∑ σ : Equiv.Perm (Fin r), f (σ j)
      = ∑ _j' : Fin r, ∑ σ : Equiv.Perm (Fin r), f (σ j) := by simp
    _ = ∑ j' : Fin r, ∑ σ : Equiv.Perm (Fin r), f (σ j') :=
        Finset.sum_congr rfl (fun j' _ ↦ hindep j')
    _ = ∑ _σ : Equiv.Perm (Fin r), ∑ q, f q := hall
    _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]

/-- 05.14 (14.6): the positions of row ρ available to the cued row report
under selection order σ: protected positions of that row, plus the first J
selected positions outside the protected set, as a real count. -/
def rowAvailable {R r : ℕ} (S : Finset (Fin R × Fin r)) (J : ℕ) (ρ : Fin R)
    (σ : Equiv.Perm (Fin r)) : ℝ :=
  (∑ q, if (ρ, q) ∈ S then (1 : ℝ) else 0) +
    ∑ j : Fin r, if j.val < J ∧ (ρ, σ j) ∉ S then (1 : ℝ) else 0

/-- 05.14 (14.6), lab mapping: a cued-row reference score, multiplied by the
number of rows R: available positions score one, every other position of the
row earns the matched guessing accuracy c0. -/
def rowReferenceScore {R r : ℕ} (S : Finset (Fin R × Fin r)) (J : ℕ) (c0 : ℝ) (ρ : Fin R)
    (σ : Equiv.Perm (Fin r)) : ℝ :=
  (R : ℝ) * (rowAvailable S J ρ σ + c0 * ((r : ℝ) - rowAvailable S J ρ σ))

/-- 05.14 (14.6): averaging the cued-row reference score over the R rows and the r! selection
orders, for any number J≤r of timely selections, gives N c0+(1-c0)[k+(N-k)J/r], with N=Rr and k
the size of the protected set S. -/
theorem row_average_identity {R r : ℕ} (hR : 0 < R) (hr : 0 < r) (S : Finset (Fin R × Fin r))
    (Jd : ℕ) (hJr : Jd ≤ r) (c0 : ℝ) :
    (∑ ρ : Fin R, ∑ σ : Equiv.Perm (Fin r), rowReferenceScore S Jd c0 ρ σ) /
      ((R : ℝ) * r.factorial) =
      ((R : ℝ) * r) * c0 + (1 - c0) * (S.card + ((R : ℝ) * r - S.card) * (Jd : ℝ) / r) := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hfact : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  set rowCount : Fin R → ℝ := fun ρ ↦ ∑ q, if (ρ, q) ∈ S then (1 : ℝ) else 0 with hrc
  have hsumrow : ∑ ρ, rowCount ρ = S.card := by
    simp only [hrc]
    rw [← Fintype.sum_prod_type' (fun ρ q ↦ if (ρ, q) ∈ S then (1 : ℝ) else 0)]
    simp
  have hcomp (ρ : Fin R) : ∑ q : Fin r, (if (ρ, q) ∉ S then (1 : ℝ) else 0) =
      r - rowCount ρ := by
    simp only [hrc]
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    simp only [ite_not]
    have : ∀ q : Fin r, ((if (ρ, q) ∈ S then (0 : ℝ) else 1) +
        if (ρ, q) ∈ S then 1 else 0) = 1 := by
      intro q
      split_ifs <;> norm_num
    simp [this]
  have hJcard : ∑ j : Fin r, (if j.val < Jd then (1 : ℝ) else 0) = Jd := by
    rw [Finset.sum_boole]
    simp only [Nat.cast_inj]
    have := @Fin.card_filter_val_lt r Jd
    rw [this, min_eq_right hJr]
  have hsel (ρ : Fin R) : (r : ℝ) * ∑ σ : Equiv.Perm (Fin r),
      (∑ j : Fin r, if j.val < Jd ∧ (ρ, σ j) ∉ S then (1 : ℝ) else 0) =
      (r.factorial : ℝ) * (Jd * (r - rowCount ρ)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hj (j : Fin r) : (r : ℝ) * ∑ σ : Equiv.Perm (Fin r),
        (if j.val < Jd ∧ (ρ, σ j) ∉ S then (1 : ℝ) else 0) =
        (r.factorial : ℝ) * ((if j.val < Jd then (1 : ℝ) else 0) * (r - rowCount ρ)) := by
      by_cases hjJ : j.val < Jd
      · simp only [hjJ, true_and, ite_true, one_mul]
        rw [perm_sum_apply_mul (fun q ↦ if (ρ, q) ∉ S then (1 : ℝ) else 0) j, hcomp]
      · simp [hjJ]
    rw [Finset.sum_congr rfl (fun j _ ↦ hj j), ← Finset.mul_sum, ← Finset.sum_mul, hJcard]
  set X : ℝ := (r.factorial : ℝ) * (c0 * r) + (1 - c0) * (r.factorial * Jd) with hX
  set Y : ℝ := (1 - c0) * (r.factorial : ℝ) * (1 - Jd / r) with hY
  have hscore (ρ : Fin R) : ∑ σ : Equiv.Perm (Fin r), rowReferenceScore S Jd c0 ρ σ =
      (R : ℝ) * (X + Y * rowCount ρ) := by
    have hsplit : ∀ σ : Equiv.Perm (Fin r), rowReferenceScore S Jd c0 ρ σ =
        (R : ℝ) * (c0 * r + (1 - c0) * (rowCount ρ +
          ∑ j : Fin r, if j.val < Jd ∧ (ρ, σ j) ∉ S then (1 : ℝ) else 0)) := by
      intro σ
      simp only [rowReferenceScore, rowAvailable, hrc]
      ring
    rw [Finset.sum_congr rfl (fun σ _ ↦ hsplit σ), ← Finset.mul_sum]
    congr 1
    have hcardp : ((Finset.univ : Finset (Equiv.Perm (Fin r))).card : ℝ) = r.factorial := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hlin : ∑ σ : Equiv.Perm (Fin r), (c0 * r + (1 - c0) * (rowCount ρ +
        ∑ j : Fin r, if j.val < Jd ∧ (ρ, σ j) ∉ S then (1 : ℝ) else 0)) =
        (r.factorial : ℝ) * (c0 * r + (1 - c0) * rowCount ρ) + (1 - c0) *
          ∑ σ : Equiv.Perm (Fin r), ∑ j : Fin r,
            if j.val < Jd ∧ (ρ, σ j) ∉ S then (1 : ℝ) else 0 := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
      rw [hcardp]
      ring
    rw [hlin]
    have h1 := hsel ρ
    have hr0 : (r : ℝ) ≠ 0 := hrpos.ne'
    have hsig : ∑ σ : Equiv.Perm (Fin r), ∑ j : Fin r,
        (if j.val < Jd ∧ (ρ, σ j) ∉ S then (1 : ℝ) else 0) =
        (r.factorial : ℝ) * (Jd * (r - rowCount ρ)) / r := by
      rw [eq_div_iff hr0, mul_comm]
      exact h1
    rw [hsig, hX, hY]
    field_simp
    ring
  rw [Finset.sum_congr rfl (fun ρ _ ↦ hscore ρ), ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, hsumrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hX, hY]
  have hr0 : (r : ℝ) ≠ 0 := hrpos.ne'
  field_simp
  ring

/-- For any case of noise. At the constant case this theorem is
`result_05_14_clause_2`. -/
theorem result_05_14_clause_2_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {R r : ℕ} (hR : 0 < R) (hr : 0 < r) (S : Finset (Fin R × Fin r))
    {x0 a d ℓ Δ c0 : ℝ} (hx0 : 0 < x0) (ha : 0 < a) (hΔ : 0 < Δ) :
    ((timelySelections r x0 a (experiment.data.data.activity.ν) d ℓ Δ : ℕ) : ℤ) =
      min (r : ℤ) (max 0 (1 + ⌊(Real.log (x0 / a) / experiment.data.data.activity.ν - d - ℓ) /
        Δ⌋)) ∧
    (∑ ρ : Fin R, ∑ σ : Equiv.Perm (Fin r), rowReferenceScore S
        (timelySelections r x0 a (experiment.data.data.activity.ν) d ℓ Δ) c0 ρ σ) /
      ((R : ℝ) * r.factorial) =
      ((R : ℝ) * r) * c0 + (1 - c0) * (S.card + ((R : ℝ) * r - S.card) *
        (timelySelections r x0 a (experiment.data.data.activity.ν) d ℓ Δ : ℝ) / r) ∧
    (S.card : ℝ) + c0 * ((R : ℝ) * r - S.card) = ((R : ℝ) * r) * c0 + (1 - c0) * S.card := by
  set ν := experiment.data.data.activity.ν with hνdef
  have hν : 0 < ν := experiment.data.data.activity.ν_pos
  set L := Real.log (x0 / a) / ν with hL
  have hfilter : (Finset.range r).filter (fun j : ℕ ↦ a ≤ x0 * Real.exp (-ν * (d + ℓ +
      (j : ℝ) * Δ))) = (Finset.range r).filter (fun j : ℕ ↦ (d + ℓ) + (j : ℝ) * Δ ≤ L) := by
    apply Finset.filter_congr
    intro j _
    rw [fading_available_iff hx0 ha hν]
  have hcount : timelySelections r x0 a ν d ℓ Δ = min r (periodicReportCount (d + ℓ) Δ L) := by
    unfold timelySelections
    rw [hfilter, timely_selection_count r (d + ℓ) Δ L hΔ]
  set Jd := timelySelections r x0 a ν d ℓ Δ with hJd
  have hJr : Jd ≤ r := by rw [hcount]; exact min_le_left _ _
  refine ⟨?_, ?_, by ring⟩
  · rw [hcount, capped_count_floor r hΔ]
    congr 3
    ring_nf
  · exact row_average_identity hR hr S Jd hJr c0

/-- For any case of noise. At the constant case this theorem is
`result_05_14_clause_1`. -/
theorem result_05_14_clause_1_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {R r k : ℕ} (hr : 0 < r) (hk : k < R * r) {x0 a ℓ Δ c0 : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (hΔ : 0 < Δ) (hc0 : c0 < 1) :
    let ν := experiment.data.data.activity.ν
    let L := Real.log (x0 / a) / ν
    let advantage := fun d : ℝ ↦ (((R : ℝ) * r) * c0 + (1 - c0) * ((k : ℝ) +
      ((R : ℝ) * r - k) * (timelySelections r x0 a ν d ℓ Δ : ℝ) / r)) -
        (((R : ℝ) * r) * c0 + (1 - c0) * k)
    (∀ d d', d ≤ d' → advantage d' ≤ advantage d) ∧
    (∀ d, d + ℓ + ((r : ℝ) - 1) * Δ ≤ L → timelySelections r x0 a ν d ℓ Δ = r ∧
      advantage d = (1 - c0) * ((R : ℝ) * r - k) ∧ 0 < advantage d) ∧
    (∀ d, L < d + ℓ → timelySelections r x0 a ν d ℓ Δ = 0 ∧ advantage d = 0) := by
  intro ν L advantage
  have hν : 0 < ν := experiment.data.data.activity.ν_pos
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hkN : (k : ℝ) < (R : ℝ) * r := by exact_mod_cast hk
  have hadv (d : ℝ) : advantage d =
      (1 - c0) * ((R : ℝ) * r - k) * (timelySelections r x0 a ν d ℓ Δ : ℝ) / r := by
    simp only [advantage]
    ring
  have hcoef : 0 ≤ (1 - c0) * ((R : ℝ) * r - k) / r :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hrpos.le
  have hmono (d d' : ℝ) (hdd : d ≤ d') :
      timelySelections r x0 a ν d' ℓ Δ ≤ timelySelections r x0 a ν d ℓ Δ := by
    unfold timelySelections
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter] at hj ⊢
    refine ⟨hj.1, le_trans hj.2 ?_⟩
    apply mul_le_mul_of_nonneg_left _ hx0.le
    apply Real.exp_le_exp.mpr
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro d d' hdd
    rw [hadv, hadv]
    have h := hmono d d' hdd
    have h' : (timelySelections r x0 a ν d' ℓ Δ : ℝ) ≤ timelySelections r x0 a ν d ℓ Δ := by
      exact_mod_cast h
    have e1 : (1 - c0) * ((R : ℝ) * r - k) * (timelySelections r x0 a ν d' ℓ Δ : ℝ) / r =
        (1 - c0) * ((R : ℝ) * r - k) / r * (timelySelections r x0 a ν d' ℓ Δ : ℝ) := by ring
    have e2 : (1 - c0) * ((R : ℝ) * r - k) * (timelySelections r x0 a ν d ℓ Δ : ℝ) / r =
        (1 - c0) * ((R : ℝ) * r - k) / r * (timelySelections r x0 a ν d ℓ Δ : ℝ) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h' hcoef
  · intro d hearly
    have hall : timelySelections r x0 a ν d ℓ Δ = r := by
      unfold timelySelections
      rw [Finset.filter_true_of_mem, Finset.card_range]
      intro j hj
      rw [fading_available_iff hx0 ha hν]
      have hj' : (j : ℝ) ≤ (r : ℝ) - 1 := by
        have := Finset.mem_range.mp hj
        have : (j : ℝ) + 1 ≤ r := by exact_mod_cast this
        linarith
      have := mul_le_mul_of_nonneg_right hj' hΔ.le
      linarith
    refine ⟨hall, ?_, ?_⟩
    · rw [hadv, hall]
      field_simp
    · rw [hadv, hall]
      apply div_pos _ hrpos
      exact mul_pos (mul_pos (by linarith) (by linarith)) hrpos
  · intro d hlate
    have hnone : timelySelections r x0 a ν d ℓ Δ = 0 := by
      unfold timelySelections
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      rw [fading_available_iff hx0 ha hν]
      have : 0 ≤ (j : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg _) hΔ.le
      intro h
      change d + ℓ + (j : ℝ) * Δ ≤ L at h
      linarith
    exact ⟨hnone, by rw [hadv, hnone]; simp⟩

/-- For any case of noise. At the constant case this theorem is
`result_05_21_clause_1`. -/
theorem result_05_21_clause_1_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) :
    let d := experiment.data.toPhysicalNoiseData.data
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i j : Fin N),
      assembledDrift d u q s (.inl (i, j)) =
        d.gain (fun a b ↦ |assembledResidual d u s a b|) *
          writerFactor d.β (d.presence (mindTrace s j)) (mindActivity s i)
            (d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l)
            (mindRelation s i j)) ∧
    (∀ δL δH : T → Fin n → ℝ, 0 ≤ δL → δL ≤ δH → 0 < d.gain δL ∧ d.gain δL ≤ d.gain δH) ∧
    (∀ mL mH F : ℝ, 0 < mL → mL < mH →
      ((0 < mH * F ↔ 0 < F) ∧ (mH * F < 0 ↔ F < 0) ∧ (0 < mL * F ↔ 0 < F) ∧
        (mL * F < 0 ↔ F < 0)) ∧
      mH * F - mL * F = (mH - mL) * F ∧ (F ≠ 0 ↔ |mL * F| < |mH * F|)) ∧
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i j : Fin N),
      0 < d.presence (mindTrace s j) → 0 < mindActivity s i →
      d.presence (mindTrace s j) < mindRelation s i j →
      d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l ≤ 0 →
      assembledDrift d u q s (.inl (i, j)) < 0) ∧
    (∀ i a b : Fin N, a ≠ b → ∃ s s' : MindState (Fin N) n T Λ,
      PhysicalMindState s ∧ PhysicalMindState s' ∧
      assembledDrift d 0 0 s (.inl (i, a)) < assembledDrift d 0 0 s (.inl (i, b)) ∧
      assembledDrift d 0 0 s' (.inl (i, b)) < assembledDrift d 0 0 s' (.inl (i, a))) := by
  intro d
  have A := experiment.admission
  have hgain : ∀ z, 0 ≤ z → 0 < d.gain z := A.gain_positive
  have hβ0 : 0 < d.β := A.binding_positive
  have hβ1 : d.β < 1 := A.binding_lt_one
  have hfac (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i j : Fin N) :
      assembledDrift d u q s (.inl (i, j)) =
        d.gain (fun a b ↦ |assembledResidual d u s a b|) *
          writerFactor d.β (d.presence (mindTrace s j)) (mindActivity s i)
            (d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l)
            (mindRelation s i j) := by
    simp only [assembledDrift, writerFactor, Sum.elim_inl]
    ring
  have hgpos (u : Fin N → ℝ) (s : MindState (Fin N) n T Λ) :
      0 < d.gain (fun a b ↦ |assembledResidual d u s a b|) :=
    hgain _ (fun a b ↦ abs_nonneg _)
  refine ⟨hfac, ?_, ?_, ?_, ?_⟩
  · intro δL δH h0 hle
    exact ⟨hgain δL h0, A.gain_monotone h0 (h0.trans hle) hle⟩
  · intro mL mH F hL hLH
    have hH : 0 < mH := hL.trans hLH
    refine ⟨⟨(writer_gain_sign hH).1, (writer_gain_sign hH).2.1, (writer_gain_sign hL).1,
      (writer_gain_sign hL).2.1⟩, by ring, ?_⟩
    rw [abs_mul, abs_mul, abs_of_pos hL, abs_of_pos hH]
    constructor
    · intro hF
      exact mul_lt_mul_of_pos_right hLH (abs_pos.mpr hF)
    · intro h hF
      rw [hF, abs_zero, mul_zero, mul_zero] at h
      exact lt_irrefl _ h
  · intro u q s i j hc hx hW hE
    rw [hfac]
    apply mul_neg_of_pos_of_neg (hgpos u s)
    unfold writerFactor
    have h1 : (1 - d.β) * d.presence (mindTrace s j) *
        (d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hc.le) hE
    have h2 : d.β * mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hβ0 hx) (by linarith)
    linarith
  · intro i a b hab
    have hc0 : d.presence (0 : Λ → ℝ) = 0 := A.presence_zero
    let mk : Fin N → MindState (Fin N) n T Λ := fun c ↦ fun x ↦ match x with
      | .inl (p, q) => if p = i ∧ q = c then 1 else 0
      | .inr (.inl p) => if p = i then 1 else 0
      | .inr (.inr _) => 0
    have hphys (c : Fin N) : PhysicalMindState (mk c) := by
      constructor
      · intro p
        simp only [mindActivity, mk]
        split_ifs <;> norm_num
      · intro p l
        simp [mindTrace, mk]
    have htr (c j : Fin N) : mindTrace (mk c) j = 0 := by
      funext l
      simp [mindTrace, mk]
    have hdrift (c j : Fin N) : assembledDrift d 0 0 (mk c) (.inl (i, j)) =
        d.gain (fun a b ↦ |assembledResidual d 0 (mk c) a b|) *
          (d.β * (0 - if j = c then 1 else 0)) := by
      rw [hfac]
      congr 1
      simp only [writerFactor, htr, hc0, mindActivity, mindRelation, mk]
      simp only [ite_true, mul_one, zero_mul, mul_zero, zero_add]
      by_cases hj : j = c <;> simp [hj]
    refine ⟨mk a, mk b, hphys a, hphys b, ?_, ?_⟩
    · rw [hdrift, hdrift]
      simp only [ite_true, hab.symm, ite_false]
      have := hgpos 0 (mk a)
      nlinarith
    · rw [hdrift, hdrift]
      simp only [ite_true, hab, ite_false]
      have := hgpos 0 (mk b)
      nlinarith

/-- 05.17 (17.2): with positive floor σ, gate g<1 and nonnegative transformed
inputs J, the sufficient zero-target condition (1-g)J_w<=g(σ+Σ_{l≠w}J_l) makes
content w's normalized target exactly zero, however large its own input. -/
theorem zero_target_of_load {σ g : ℝ} (hσ : 0 < σ) (J : Fin N → ℝ) (hJ : ∀ l, 0 ≤ J l)
    (w : Fin N) (hload : (1 - g) * J w ≤ g * (σ + ∑ l ∈ Finset.univ.erase w, J l)) :
    normalizedTarget σ g J w = 0 := by
  unfold normalizedTarget pool
  apply max_eq_right
  have hsum : ∑ l, J l = J w + ∑ l ∈ Finset.univ.erase w, J l :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ w)).symm
  have hrest : 0 ≤ ∑ l ∈ Finset.univ.erase w, J l := Finset.sum_nonneg (fun l _ ↦ hJ l)
  have hpool : 0 < σ + ∑ l, J l := by rw [hsum]; linarith [hJ w]
  rw [sub_nonpos, div_le_iff₀ hpool, hsum]
  linarith

/-- For any case of noise. At the constant case this theorem is
`result_05_17_clause_2`. -/
theorem result_05_17_clause_2_general (C : NoiseLearning Ω N n T Λ J 𝒩) (z : Ω) (w : Fin N)
    {L j : ℕ} (hj : 1 ≤ j ∧ j ≤ L) {sp Te D h tw cutoff : ℝ} (hsp : 0 ≤ sp) (hTe : 0 ≤ Te)
    (hD : 0 ≤ D) (hh : 0 ≤ h) (hH : ((L : ℝ) - 1) * sp + Te + D + h ≤ C.horizon)
    (hstart : (C.reference z).start.val (.inr (.inl w)) = 0)
    (hencode : ∀ s ∈ Ioc (((j : ℝ) - 1) * sp) (((j : ℝ) - 1) * sp + Te),
      (C.reference z).target w s = tw)
    (hbefore : ∀ s ∈ Ioc 0 (((j : ℝ) - 1) * sp),
      (1 - C.experiment.data.data.activity.g) * assembledInputs
        C.experiment.data.toPhysicalNoiseData.data ((C.reference z).input s)
        ((C.reference z).mode s) ((C.reference z).path.IccExtend C.horizon.coe_nonneg s) w ≤
      C.experiment.data.data.activity.g * (C.experiment.data.data.activity.σ +
        ∑ l ∈ Finset.univ.erase w, assembledInputs C.experiment.data.toPhysicalNoiseData.data
          ((C.reference z).input s) ((C.reference z).mode s)
          ((C.reference z).path.IccExtend C.horizon.coe_nonneg s) l))
    (hafter : ∀ s ∈ Ioc (((j : ℝ) - 1) * sp + Te) (((L : ℝ) - 1) * sp + Te + D + h),
      (1 - C.experiment.data.data.activity.g) * assembledInputs
        C.experiment.data.toPhysicalNoiseData.data ((C.reference z).input s)
        ((C.reference z).mode s) ((C.reference z).path.IccExtend C.horizon.coe_nonneg s) w ≤
      C.experiment.data.data.activity.g * (C.experiment.data.data.activity.σ +
        ∑ l ∈ Finset.univ.erase w, assembledInputs C.experiment.data.toPhysicalNoiseData.data
          ((C.reference z).input s) ((C.reference z).mode s)
          ((C.reference z).path.IccExtend C.horizon.coe_nonneg s) l)) :
    (C.reference z).path.IccExtend C.horizon.coe_nonneg (((L : ℝ) - 1) * sp + Te + D + h)
        (.inr (.inl w)) =
      tw * (1 - Real.exp (-C.experiment.data.data.activity.ν * Te)) *
        Real.exp (-C.experiment.data.data.activity.ν * (((L : ℝ) - j) * sp + D + h)) ∧
    ((if cutoff ≤ (C.reference z).path.IccExtend C.horizon.coe_nonneg
        (((L : ℝ) - 1) * sp + Te + D + h) (.inr (.inl w)) then (1 : ℝ) else 0) =
      if cutoff ≤ tw * (1 - Real.exp (-C.experiment.data.data.activity.ν * Te)) *
        Real.exp (-C.experiment.data.data.activity.ν * (((L : ℝ) - j) * sp + D + h))
      then 1 else 0) := by
  set R := C.reference z with hR
  set ν := C.experiment.data.data.activity.ν with hνdef
  have hHn := C.horizon.coe_nonneg
  have hνeq : C.experiment.data.toPhysicalNoiseData.data.activity.ν = ν := rfl
  set o : ℝ := ((j : ℝ) - 1) * sp with ho_def
  set τ : ℝ := ((L : ℝ) - 1) * sp + Te + D + h with hτ_def
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
  have hjL : (j : ℝ) ≤ L := by exact_mod_cast hj.2
  have ho0 : 0 ≤ o := mul_nonneg (by linarith) hsp
  have hoτ : o + Te ≤ τ := by
    have : o ≤ ((L : ℝ) - 1) * sp := mul_le_mul_of_nonneg_right (by linarith) hsp
    simp only [ho_def, hτ_def]
    linarith
  have hzero (s : ℝ) (hJ : (1 - C.experiment.data.data.activity.g) * assembledInputs
      C.experiment.data.toPhysicalNoiseData.data
      (R.input s) (R.mode s) (R.path.IccExtend hHn s) w ≤
      C.experiment.data.data.activity.g * (C.experiment.data.data.activity.σ +
        ∑ l ∈ Finset.univ.erase w, assembledInputs C.experiment.data.toPhysicalNoiseData.data
          (R.input s) (R.mode s) (R.path.IccExtend hHn s) l)) : R.target w s = 0 :=
    zero_target_of_load C.experiment.data.data.activity.σ_pos _
      (fun l ↦ C.experiment.data.toPhysicalNoiseData.data.transform.nonneg _) w hJ
  have h0 : R.path.IccExtend hHn 0 (.inr (.inl w)) = 0 := by
    rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem hHn _ ⟨le_rfl, hHn⟩,
      learningReference_initial R]
    exact hstart
  have hxo : R.path.IccExtend hHn o (.inr (.inl w)) = 0 := by
    have hoH : o ≤ C.horizon := by linarith
    rw [learningReference_activity_const R w le_rfl ho0 hoH (c := 0)
      (fun s hs ↦ hzero s (hbefore s hs)), h0]
    simp [referenceActivity]
  have hxe : R.path.IccExtend hHn (o + Te) (.inr (.inl w)) =
      tw * (1 - Real.exp (-ν * Te)) := by
    rw [learningReference_activity_const R w ho0 (by linarith) (hoτ.trans hH) (c := tw) hencode,
      hxo]
    simp only [referenceActivity, add_sub_cancel_left, hνeq]
    ring
  have hxτ : R.path.IccExtend hHn τ (.inr (.inl w)) =
      tw * (1 - Real.exp (-ν * Te)) * Real.exp (-ν * (((L : ℝ) - j) * sp + D + h)) := by
    rw [learningReference_activity_const R w (by linarith) hoτ hH (c := 0)
      (fun s hs ↦ hzero s (hafter s hs)), hxe]
    simp only [referenceActivity, zero_add, sub_zero, hνeq]
    congr 2
    simp only [ho_def, hτ_def]
    ring
  exact ⟨hxτ, by rw [hxτ]⟩

/-- 05.15 (15.1)–(15.3): the balanced change-detection formula 1/2 + min(n,K)/(2n) never increases
with the set size n, and strictly decreases from a to a larger b when 0 < K < b. -/
theorem changeAccuracy_order (K a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    1/2 + (min b K : ℝ)/(2*b) ≤ 1/2 + (min a K : ℝ)/(2*a) ∧
      (0 < K → K < b → a < b → 1/2 + (min b K : ℝ)/(2*b) < 1/2 + (min a K : ℝ)/(2*a)) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have key : (min b K : ℝ) / (2 * b) ≤ (min a K : ℝ) / (2 * a) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rcases le_total K a with hKa | hKa
    · have h1 : (min b K : ℝ) = K := by
        rw [show (min b K : ℝ) = ((min b K : ℕ) : ℝ) by push_cast; rfl,
          min_eq_right (hKa.trans hab)]
      have h2 : (min a K : ℝ) = K := by
        rw [show (min a K : ℝ) = ((min a K : ℕ) : ℝ) by push_cast; rfl, min_eq_right hKa]
      rw [h1, h2]
      have : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      nlinarith
    · have h2 : (min a K : ℝ) = a := by
        rw [show (min a K : ℝ) = ((min a K : ℕ) : ℝ) by push_cast; rfl, min_eq_left hKa]
      rw [h2]
      have h3 : (min b K : ℝ) ≤ b := by
        rw [show (min b K : ℝ) = ((min b K : ℕ) : ℝ) by push_cast; rfl]
        exact_mod_cast min_le_left b K
      nlinarith
  refine ⟨by linarith, ?_⟩
  intro hK hKb hlt
  have habR' : (a : ℝ) < b := by exact_mod_cast hlt
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have strict : (min b K : ℝ) / (2 * b) < (min a K : ℝ) / (2 * a) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : (min b K : ℝ) = K := by
      rw [show (min b K : ℝ) = ((min b K : ℕ) : ℝ) by push_cast; rfl,
        min_eq_right hKb.le]
    rw [h1]
    rcases le_total K a with hKa | hKa
    · have h2 : (min a K : ℝ) = K := by
        rw [show (min a K : ℝ) = ((min a K : ℕ) : ℝ) by push_cast; rfl, min_eq_right hKa]
      rw [h2]
      nlinarith
    · have h2 : (min a K : ℝ) = a := by
        rw [show (min a K : ℝ) = ((min a K : ℕ) : ℝ) by push_cast; rfl, min_eq_left hKa]
      rw [h2]
      have : (K : ℝ) < b := by exact_mod_cast hKb
      nlinarith
  linarith

/-- For any case of noise. At the constant case this theorem is
`result_05_15_clause_5`. -/
theorem result_05_15_clause_5_general (small large : NoiseLearning Ω N n T Λ J 𝒩)
    (Psmall : ReportPlan small.run 1) (Plarge : ReportPlan large.run 1)
    (answerS answerL : Ω → Fin N) (sn sl : ℕ) (ν rho spacing att encoded need : ℝ)
    (balancedMaintenanceProbeCalibration : Psmall.Margins ∧ Plarge.Margins)
    (uniformChangedLocationLaw :
      small.run.data.μ.real {z | Psmall.label z 0 = .inl (answerS z)} =
        1/2+(min sn (zeroFloorCount ν rho spacing att encoded (need+small.run.control.error)) :
          ℝ)/(2*sn) ∧
      large.run.data.μ.real {z | Plarge.label z 0 = .inl (answerL z)} =
        1/2+(min sl (zeroFloorCount ν rho spacing att encoded (need+large.run.control.error)) :
          ℝ)/(2*sl))
    (hdecrement : small.run.control.failure + large.run.control.failure <
      (1/2+(min sn (zeroFloorCount ν rho spacing att encoded (need+small.run.control.error)) :
        ℝ)/(2*sn)) -
      (1/2+(min sl (zeroFloorCount ν rho spacing att encoded (need+large.run.control.error)) :
        ℝ)/(2*sl))) :
    (∀ K a b : ℕ, 0 < a → a ≤ b →
      1/2 + (min b K : ℝ)/(2*b) ≤ 1/2 + (min a K : ℝ)/(2*a) ∧
      (0 < K → K < b → a < b → 1/2 + (min b K : ℝ)/(2*b) < 1/2 + (min a K : ℝ)/(2*a))) ∧
    large.run.data.μ.real {z | Plarge.observed z 0 = .inl (answerL z)} <
      small.run.data.μ.real {z | Psmall.observed z 0 = .inl (answerS z)} := by
  refine ⟨fun K a b ha hab ↦ changeAccuracy_order K a b ha hab, ?_⟩
  · have hs := live_05_15 small.run Psmall answerS sn ν rho spacing att encoded need
      balancedMaintenanceProbeCalibration.1 uniformChangedLocationLaw.1
    have hl := live_05_15 large.run Plarge answerL sl ν rho spacing att encoded need
      balancedMaintenanceProbeCalibration.2 uniformChangedLocationLaw.2
    have h1 := (abs_le.mp hs).1
    have h2 := (abs_le.mp hl).2
    linarith

/-- For any case of noise. At the constant case this theorem is
`result_05_16_clause_6`. -/
theorem result_05_16_clause_6_general (master novice : NoiseLearning Ω N n T Λ J 𝒩) {m m' p : ℕ}
    (PM : ReportPlan master.run m) (PN : ReportPlan novice.run m')
    (pieceM pieceN : Fin p → Fin N)
    (codingM : Function.Injective pieceM) (codingN : Function.Injective pieceN)
    (unionM unionN : Ω → ℝ)
    (actualUIM : Integrable (PM.read (fun _ v ↦ placedCount pieceM v)) master.run.data.μ)
    (referenceUIM : Integrable unionM master.run.data.μ)
    (actualUIN : Integrable (PN.read (fun _ v ↦ placedCount pieceN v)) novice.run.data.μ)
    (referenceUIN : Integrable unionN novice.run.data.μ)
    (configurationDecoderMaintenanceCalibration : PM.Margins ∧ PN.Margins)
    (decodedUnionIdentification : (∀ z, placedCount pieceM (PM.label z) = unionM z) ∧
      ∀ z, placedCount pieceN (PN.label z) = unionN z) :
    (∀ z, PM.read (fun _ v ↦ placedCount pieceM v) z =
      (((Finset.univ.filter (fun q ↦ reported (PM.observed z) (pieceM q))).image pieceM).card :
        ℝ)) ∧
    |(∫ z, PM.read (fun _ v ↦ placedCount pieceM v) z ∂master.run.data.μ) -
      (∫ z, unionM z ∂master.run.data.μ)| ≤ (p : ℝ) * master.run.control.failure ∧
    (∫ z, unionM z ∂master.run.data.μ) - (∫ z, unionN z ∂novice.run.data.μ) -
        (p : ℝ) * (master.run.control.failure + novice.run.control.failure) ≤
      (∫ z, PM.read (fun _ v ↦ placedCount pieceM v) z ∂master.run.data.μ) -
        (∫ z, PN.read (fun _ v ↦ placedCount pieceN v) z ∂novice.run.data.μ) := by
  have hM := live_05_16_mean master.run PM pieceM codingM unionM
    configurationDecoderMaintenanceCalibration.1 decodedUnionIdentification.1 actualUIM
    referenceUIM
  have hN := live_05_16_mean novice.run PN pieceN codingN unionN
    configurationDecoderMaintenanceCalibration.2 decodedUnionIdentification.2 actualUIN
    referenceUIN
  refine ⟨fun z ↦ ?_, hM, ?_⟩
  · change placedCount pieceM (PM.observed z) = _
    rw [Finset.card_image_of_injective _ codingM]
    simp [placedCount]
  · have h1 := (abs_le.mp hM).1
    have h2 := (abs_le.mp hN).2
    linarith

/-- For any case of noise. At the constant case this theorem is
`result_05_17_clause_1`. -/
theorem result_05_17_clause_1_general (early late : NoiseLearning Ω N n T Λ J 𝒩) {m m' : ℕ}
    (Pe : ReportPlan early.run m) (Pl : ReportPlan late.run m') (w : Fin N)
    (durableE durableL : Set Ω) {b ν target encoding waitE waitL need : ℝ}
    (hb1 : b ≤ 1) (hν : 0 < ν) (hwait : waitE ≤ waitL)
    (countingWordRecallCalibration : Pe.Margins ∧ Pl.Margins)
    (durableLaw : early.run.data.μ.real durableE = b ∧ late.run.data.μ.real durableL = b)
    (durableTransientReference :
      (∀ z, reported (Pe.label z) w ↔ z ∈ durableE ∨
        need ≤ target*(1-Real.exp (-ν*encoding))*Real.exp (-ν*waitE)) ∧
      (∀ z, reported (Pl.label z) w ↔ z ∈ durableL ∨
        need ≤ target*(1-Real.exp (-ν*encoding))*Real.exp (-ν*waitL))) :
    let F := fun wait : ℝ ↦
      if need ≤ target*(1-Real.exp (-ν*encoding))*Real.exp (-ν*wait) then (1 : ℝ) else 0
    let pE := early.run.data.μ.real {z | reported (Pe.observed z) w}
    let pL := late.run.data.μ.real {z | reported (Pl.observed z) w}
    (0 ≤ target*(1-Real.exp (-ν*encoding)) → F waitL ≤ F waitE ∧
      b + (1-b) * F waitL ≤ b + (1-b) * F waitE) ∧
    (F waitE = 1 → F waitL = 0 → (b + (1-b) * F waitE) - (b + (1-b) * F waitL) = 1 - b) ∧
    |pE - (b + (1-b) * F waitE)| ≤ early.run.control.failure ∧
    |pL - (b + (1-b) * F waitL)| ≤ late.run.control.failure ∧
    (F waitE = 1 → F waitL = 0 → early.run.control.failure + late.run.control.failure < 1 - b →
      pL < pE) ∧
    (F waitL = 0 → |pL - b| ≤ late.run.control.failure) := by
  intro F pE pL
  have hE := live_05_17 early.run Pe w durableE b ν target encoding waitE need
    countingWordRecallCalibration.1 durableLaw.1 durableTransientReference.1
  have hL := live_05_17 late.run Pl w durableL b ν target encoding waitL need
    countingWordRecallCalibration.2 durableLaw.2 durableTransientReference.2
  refine ⟨?_, ?_, hE, hL, ?_, ?_⟩
  · intro hA
    have hFle : F waitL ≤ F waitE := by
      simp only [F]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso
        apply h2
        refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hA)
        exact Real.exp_le_exp.mpr (by nlinarith)
      · norm_num
      · exact le_rfl
    exact ⟨hFle, by nlinarith⟩
  · intro h1 h2
    rw [h1, h2]
    ring
  · intro h1 h2 hbud
    have a1 := (abs_le.mp (show |pE - (b + (1-b) * F waitE)| ≤ early.run.control.failure
      from hE)).1
    have a2 := (abs_le.mp (show |pL - (b + (1-b) * F waitL)| ≤ late.run.control.failure
      from hL)).2
    rw [h1] at a1
    rw [h2] at a2
    linarith
  · intro h2
    have := (show |pL - (b + (1-b) * F waitL)| ≤ late.run.control.failure from hL)
    rw [h2, mul_zero, add_zero] at this
    exact this

/-- For any case of noise. At the constant case this theorem is
`result_05_18_clause_5`. -/
theorem result_05_18_clause_5_general (lower higher : NoiseLearning Ω N n T Λ J 𝒩)
    (PL : ReportPlan lower.run 1) (PH : ReportPlan higher.run 1) (answerL answerH : Ω → Fin N)
    (tested : Finset (Fin N)) (input need : Fin N → ℝ) (poolL poolH gate : ℝ)
    (stableOverlapProbeCalibration : PL.Margins ∧ PH.Margins)
    (balancedProbeReferenceLaw :
      lower.run.data.μ.real {z | PL.label z 0 = .inl (answerL z)} =
        1/2+((tested.filter (fun i ↦ need i ≤ input i/poolL-gate)).card : ℝ)/(2*tested.card) ∧
      higher.run.data.μ.real {z | PH.label z 0 = .inl (answerH z)} =
        1/2+((tested.filter (fun i ↦ need i ≤ input i/poolH-gate)).card : ℝ)/(2*tested.card))
    (hloss : lower.run.control.failure + higher.run.control.failure <
      (1/2+((tested.filter (fun i ↦ need i ≤ input i/poolL-gate)).card : ℝ)/(2*tested.card)) -
      (1/2+((tested.filter (fun i ↦ need i ≤ input i/poolH-gate)).card : ℝ)/(2*tested.card))) :
    higher.run.data.μ.real {z | PH.observed z 0 = .inl (answerH z)} <
      lower.run.data.μ.real {z | PL.observed z 0 = .inl (answerL z)} := by
  have hl := live_05_18 lower.run PL answerL tested input need poolL gate
    stableOverlapProbeCalibration.1 balancedProbeReferenceLaw.1
  have hh := live_05_18 higher.run PH answerH tested input need poolH gate
    stableOverlapProbeCalibration.2 balancedProbeReferenceLaw.2
  have h1 := (abs_le.mp hl).1
  have h2 := (abs_le.mp hh).2
  linarith

/-- For any case of noise. At the constant case this theorem is
`result_05_23_clause_1`. -/
theorem result_05_23_clause_1_general (early late : NoiseLearning Ω N n T Λ J 𝒩) {d : ℕ}
    (Pa : Fin d → ReportPlan early.run 1) (Pb : Fin d → ReportPlan late.run 1)
    (originalA originalB : Fin d → Fin N) (Ka Kb : Fin d → Ω → ℝ)
    {w0 gamma Da Db width density BC : ℝ} (F : ℝ → ℝ) (hBC : (d : ℝ) ≤ BC)
    (hw0 : 0 ≤ w0) (hγ : 0 ≤ gamma) (hdelay : Da ≤ Db) (hF : Monotone F)
    (UIa : ∀ j, Integrable
      ({z | (Pa j).observed z 0 = .inl (originalA j)}.indicator (fun _ ↦ (1 : ℝ)))
        early.run.data.μ)
    (UIb : ∀ j, Integrable
      ({z | (Pb j).observed z 0 = .inl (originalB j)}.indicator (fun _ ↦ (1 : ℝ)))
        late.run.data.μ)
    (replacementLaw : (∀ j, Measurable (Ka j) ∧
        early.run.data.μ.real {z | Ka j z ≤ w0*Real.exp (-gamma*Da)} =
          F (w0*Real.exp (-gamma*Da))) ∧
      ∀ j, Measurable (Kb j) ∧ late.run.data.μ.real {z | Kb j z ≤ w0*Real.exp (-gamma*Db)} =
        F (w0*Real.exp (-gamma*Db)))
    (replacementDensityBandCalibration : (∀ j,
        early.run.data.μ.real {z | |Ka j z-w0*Real.exp (-gamma*Da)| ≤ width} ≤
          2*density*width) ∧
      ∀ j, late.run.data.μ.real {z | |Kb j z-w0*Real.exp (-gamma*Db)| ≤ width} ≤
        2*density*width)
    (replacementReadCalibration : (∀ j z, z ∈ early.run.good →
        ¬(|Ka j z-w0*Real.exp (-gamma*Da)| ≤ width) → (Pa j).MarginsAt z) ∧
      ∀ j z, z ∈ late.run.good →
        ¬(|Kb j z-w0*Real.exp (-gamma*Db)| ≤ width) → (Pb j).MarginsAt z)
    (referenceCutoff : (∀ j z, (Pa j).label z 0 = .inl (originalA j) ↔
        Ka j z ≤ w0*Real.exp (-gamma*Da)) ∧
      ∀ j z, (Pb j).label z 0 = .inl (originalB j) ↔ Kb j z ≤ w0*Real.exp (-gamma*Db)) :
    (d : ℝ) * F (w0*Real.exp (-gamma*Db)) ≤ (d : ℝ) * F (w0*Real.exp (-gamma*Da)) ∧
    |(∫ z, nativeDetailCount early.run Pa originalA z ∂early.run.data.μ) -
      (d : ℝ) * F (w0*Real.exp (-gamma*Da))| ≤
        2*(d : ℝ)*density*width + BC*early.run.control.failure ∧
    |(∫ z, nativeDetailCount late.run Pb originalB z ∂late.run.data.μ) -
      (d : ℝ) * F (w0*Real.exp (-gamma*Db))| ≤
        2*(d : ℝ)*density*width + BC*late.run.control.failure ∧
    ((2*(d : ℝ)*density*width + BC*early.run.control.failure) +
        (2*(d : ℝ)*density*width + BC*late.run.control.failure) <
      (d : ℝ) * (F (w0*Real.exp (-gamma*Da)) - F (w0*Real.exp (-gamma*Db))) →
      (∫ z, nativeDetailCount late.run Pb originalB z ∂late.run.data.μ) <
        (∫ z, nativeDetailCount early.run Pa originalA z ∂early.run.data.μ)) := by
  have ha := live_05_23_mean early.run Pa originalA Ka w0 gamma Da width density BC F hBC
    replacementLaw.1 replacementDensityBandCalibration.1 replacementReadCalibration.1
    referenceCutoff.1 UIa
  have hb := live_05_23_mean late.run Pb originalB Kb w0 gamma Db width density BC F hBC
    replacementLaw.2 replacementDensityBandCalibration.2 replacementReadCalibration.2
    referenceCutoff.2 UIb
  have hcurve : F (w0*Real.exp (-gamma*Db)) ≤ F (w0*Real.exp (-gamma*Da)) := by
    apply hF
    apply mul_le_mul_of_nonneg_left _ hw0
    exact Real.exp_le_exp.mpr (by nlinarith)
  refine ⟨mul_le_mul_of_nonneg_left hcurve (Nat.cast_nonneg _), ha, hb, ?_⟩
  intro hgap
  have h1 := (abs_le.mp ha).1
  have h2 := (abs_le.mp hb).2
  nlinarith

/-- For any case of noise. At the constant case this theorem is
`result_05_23_clause_4`. -/
theorem result_05_23_clause_4_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    (high low : ReportPlan C.run 2) (rating : Ω → (Fin 2 → Fin N ⊕ Unit) → ℝ)
    {bH bL : ℝ} (hgap : bL < bH) (ratingScale : ∀ z v, rating z v ∈ Icc 1 7)
    (highUI : Integrable (high.read rating) C.run.data.μ)
    (lowUI : Integrable (low.read rating) C.run.data.μ)
    (hprob : C.run.control.failure < (bH - bL) / (6 + (bH - bL)))
    (confidenceAllRivalsBinCalibration : high.Margins ∧ low.Margins)
    (referenceBinSeparation : ∀ z ∈ C.run.good,
      bH-bL ≤ high.predicted rating z-low.predicted rating z) :
    (bH-bL)*(1-C.run.control.failure)-6*C.run.control.failure ≤
      (∫ z, high.read rating z ∂C.run.data.μ)-(∫ z, low.read rating z ∂C.run.data.μ) ∧
    0 < (bH-bL)*(1-C.run.control.failure)-6*C.run.control.failure := by
  refine ⟨live_05_23_confidence_mean C.run high low rating hgap.le
    confidenceAllRivalsBinCalibration referenceBinSeparation ratingScale highUI lowUI, ?_⟩
  have hpos : 0 < 6 + (bH - bL) := by linarith
  have h := (lt_div_iff₀ hpos).mp hprob
  nlinarith

/-- For any case of noise. At the constant case this theorem is
`result_05_23_clause_5`. -/
theorem result_05_23_clause_5_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    (high : ReportPlan C.run 2) (rating : Ω → (Fin 2 → Fin N ⊕ Unit) → ℝ) {bH : ℝ}
    (ratingScale : ∀ z v, rating z v ∈ Icc 1 7) (hbH : bH ∈ Icc (1 : ℝ) 7)
    (highUI : Integrable (high.read rating) C.run.data.μ)
    (confidenceAllRivalsBinCalibration : high.Margins)
    (unchangedHighCategory : ∀ z ∈ C.run.good, high.predicted rating z = bH) :
    |(∫ z, high.read rating z ∂C.run.data.μ) - bH| ≤ 6 * C.run.control.failure := by
  have hspec := learningRun_good_spec C.run
  have hon (z : Ω) (hz : z ∈ C.run.good) : high.read rating z = bH := by
    change rating z (high.observed z) = bH
    rw [reportPlan_plan_agreement C.run high confidenceAllRivalsBinCalibration z hz]
    exact unchangedHighCategory z hz
  have hint1 : Integrable (fun z ↦ high.read rating z - bH) C.run.data.μ :=
    highUI.sub (integrable_const bH)
  have hint2 : Integrable (fun z ↦ bH - high.read rating z) C.run.data.μ :=
    (integrable_const bH).sub highUI
  have l1 := bounded_read_gap C.run.data.μ C.run.good hspec.1 _ hint1 (gap := 0) le_rfl
    (by norm_num : (0 : ℝ) ≤ 6) hspec.2.2 (fun z hz ↦ by rw [hon z hz]; simp) (fun z _ ↦ by
      have := (ratingScale z (high.observed z)).1
      change -6 ≤ rating z (high.observed z) - bH
      linarith [hbH.2])
  have l2 := bounded_read_gap C.run.data.μ C.run.good hspec.1 _ hint2 (gap := 0) le_rfl
    (by norm_num : (0 : ℝ) ≤ 6) hspec.2.2 (fun z hz ↦ by rw [hon z hz]; simp) (fun z _ ↦ by
      have := (ratingScale z (high.observed z)).2
      change -6 ≤ bH - rating z (high.observed z)
      linarith [hbH.1])
  rw [integral_sub highUI (integrable_const bH)] at l1
  rw [integral_sub (integrable_const bH) highUI] at l2
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at l1 l2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For any case of noise. At the constant case this theorem is
`result_05_21_clause_2`. -/
theorem result_05_21_clause_2_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) (z : Ω)
    (i j : Fin N) {t0 h pm pp a wp Es mm bW : ℝ} (h0 : 0 ≤ t0) (hh : 0 ≤ h)
    (hpres : ∀ s ∈ Icc t0 (t0 + h),
      pm ≤ actualPresence (experiment.data.toPhysicalNoiseData.globalData z) j s ∧
        actualPresence (experiment.data.toPhysicalNoiseData.globalData z) j s ≤ pp)
    (hact : ∀ s ∈ Icc t0 (t0 + h),
      a ≤ mindActivity ((experiment.data.toPhysicalNoiseData.globalData z).state s) i)
    (hlink : ∀ s ∈ Icc t0 (t0 + h),
      mindRelation ((experiment.data.toPhysicalNoiseData.globalData z).state s) i j ≤ wp)
    (herr : ∀ s ∈ Icc t0 (t0 + h),
      -Es ≤ actualError (experiment.data.toPhysicalNoiseData.globalData z) i s)
    (hgain : ∀ s ∈ Icc t0 (t0 + h),
      mm ≤ actualGain (experiment.data.toPhysicalNoiseData.globalData z) s)
    (hnoise : |(experiment.data.toPhysicalNoiseData.globalData z).driver (t0 + h).toNNReal
        (.inl (i, j)) -
      (experiment.data.toPhysicalNoiseData.globalData z).driver t0.toNNReal (.inl (i, j))| ≤ bW)
    (ha : 0 ≤ a) (hwp : wp < pm) (hEs : 0 ≤ Es) (hmm : 0 ≤ mm)
    (hd : 0 ≤ experiment.data.data.β * a * (pm - wp) - (1 - experiment.data.data.β) * pp * Es) :
    mm * (experiment.data.data.β * a * (pm - wp) - (1 - experiment.data.data.β) * pp * Es) * h -
        bW ≤
      mindRelation ((experiment.data.toPhysicalNoiseData.globalData z).state (t0 + h)) i j -
        mindRelation ((experiment.data.toPhysicalNoiseData.globalData z).state t0) i j := by
  set G := experiment.data.toPhysicalNoiseData.globalData z with hG
  have hβ0 : 0 < G.data.β := experiment.admission.binding_positive
  have hβ1 : G.data.β < 1 := experiment.admission.binding_lt_one
  have hβeq : G.data.β = experiment.data.data.β := rfl
  set dplus := experiment.data.data.β * a * (pm - wp) - (1 - experiment.data.data.β) * pp * Es
  have hpresnn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ actualPresence G j s := by
    apply experiment.admission.presence_nonnegative
    intro l
    exact ((physicalGlobal_coordinate_fields G).2 s hs).2 j l
  have hdrift (s : ℝ) (hs : s ∈ Icc t0 (t0 + h)) :
      mm * dplus ≤ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) := by
    rw [actual_writer_drift]
    apply writer_drift_lower hmm (hgain s hs) hd
    unfold writerFactor
    have hs0 : 0 ≤ s := h0.trans hs.1
    have hc := hpres s hs
    have hx := hact s hs
    have hw := hlink s hs
    have he := herr s hs
    have hcn := hpresnn s hs0
    rw [hβeq]
    have e1 : -(pp * Es) ≤ actualPresence G j s * actualError G i s := by
      nlinarith
    have e2 : a * (pm - wp) ≤ mindActivity (G.state s) i *
        (actualPresence G j s - mindRelation (G.state s) i j) := by
      nlinarith
    have hb1 : 0 ≤ 1 - experiment.data.data.β := by rw [← hβeq]; linarith
    have hb0 : 0 ≤ experiment.data.data.β := by rw [← hβeq]; linarith
    nlinarith [mul_le_mul_of_nonneg_left e1 hb1, mul_le_mul_of_nonneg_left e2 hb0]
  have hinc := physicalGlobal_increment G (.inl (i, j)) rfl h0 (by linarith : t0 ≤ t0 + h)
  have hint : mm * dplus * h ≤ ∫ s in t0..(t0 + h),
      assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) := by
    have := intervalIntegral.integral_mono_on (by linarith : t0 ≤ t0 + h)
      (intervalIntegrable_const (c := mm * dplus))
      (physicalGlobal_drift_coordinate_integrable G (.inl (i, j)) h0 (by linarith)) hdrift
    rw [intervalIntegral.integral_const, smul_eq_mul, show t0 + h - t0 = h by ring] at this
    linarith
  have hn := (abs_le.mp hnoise).1
  change mindRelation (G.state (t0 + h)) i j - mindRelation (G.state t0) i j ≥ _
  change G.state (t0 + h) (.inl (i, j)) - G.state t0 (.inl (i, j)) ≥ _
  rw [hinc]
  linarith

/-- For any case of noise. At the constant case this theorem is
`result_05_21_clause_5`. -/
theorem result_05_21_clause_5_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) (z : Ω)
    (i j : Fin N) {t1 h a δ mm bW : ℝ} (h1 : 0 ≤ t1) (hh : 0 ≤ h)
    (hact : ∀ s ∈ Icc t1 (t1 + h),
      a ≤ mindActivity ((experiment.data.toPhysicalNoiseData.globalData z).state s) i)
    (hgap : ∀ s ∈ Icc t1 (t1 + h),
      actualPresence (experiment.data.toPhysicalNoiseData.globalData z) j s + δ ≤
        mindRelation ((experiment.data.toPhysicalNoiseData.globalData z).state s) i j)
    (herr : ∀ s ∈ Icc t1 (t1 + h),
      actualError (experiment.data.toPhysicalNoiseData.globalData z) i s ≤ 0)
    (hgain : ∀ s ∈ Icc t1 (t1 + h),
      mm ≤ actualGain (experiment.data.toPhysicalNoiseData.globalData z) s)
    (hnoise : |(experiment.data.toPhysicalNoiseData.globalData z).driver (t1 + h).toNNReal
        (.inl (i, j)) -
      (experiment.data.toPhysicalNoiseData.globalData z).driver t1.toNNReal (.inl (i, j))| ≤ bW)
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hmm : 0 ≤ mm) :
    mindRelation ((experiment.data.toPhysicalNoiseData.globalData z).state (t1 + h)) i j -
        mindRelation ((experiment.data.toPhysicalNoiseData.globalData z).state t1) i j ≤
      -(mm * (experiment.data.data.β * a * δ) * h) + bW ∧
    (∀ {pm pp wp Es : ℝ},
      (∀ s ∈ Icc t1 (t1 + h),
        pm ≤ actualPresence (experiment.data.toPhysicalNoiseData.globalData z) j s ∧
          actualPresence (experiment.data.toPhysicalNoiseData.globalData z) j s ≤ pp) →
      (∀ s ∈ Icc t1 (t1 + h),
        mindRelation ((experiment.data.toPhysicalNoiseData.globalData z).state s) i j ≤ wp) →
      (∀ s ∈ Icc t1 (t1 + h),
        -Es ≤ actualError (experiment.data.toPhysicalNoiseData.globalData z) i s) →
      wp < pm → 0 ≤ Es →
      0 ≤ experiment.data.data.β * a * (pm - wp) - (1 - experiment.data.data.β) * pp * Es →
      mm * (experiment.data.data.β * a * (pm - wp) - (1 - experiment.data.data.β) * pp * Es) *
          h - bW ≤
        mindRelation ((experiment.data.toPhysicalNoiseData.globalData z).state (t1 + h)) i j -
          mindRelation ((experiment.data.toPhysicalNoiseData.globalData z).state t1) i j) := by
  set G := experiment.data.toPhysicalNoiseData.globalData z with hG
  have hβ0 : 0 < G.data.β := experiment.admission.binding_positive
  have hβ1 : G.data.β < 1 := experiment.admission.binding_lt_one
  have hβeq : G.data.β = experiment.data.data.β := rfl
  refine ⟨?_, fun hpres hlink herr' hwp hEs hd ↦ result_05_21_clause_2_general experiment z i j h1
      hh
    hpres hact hlink herr' hgain hnoise ha hwp hEs hmm hd⟩
  have hpresnn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ actualPresence G j s := by
    apply experiment.admission.presence_nonnegative
    intro l
    exact ((physicalGlobal_coordinate_fields G).2 s hs).2 j l
  have hdrift (s : ℝ) (hs : s ∈ Icc t1 (t1 + h)) :
      assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) ≤
        -(mm * (experiment.data.data.β * a * δ)) := by
    rw [actual_writer_drift]
    have hs0 : 0 ≤ s := h1.trans hs.1
    have hcn := hpresnn s hs0
    have hx := hact s hs
    have hw := hgap s hs
    have he := herr s hs
    have hb1 : 0 ≤ 1 - experiment.data.data.β := by rw [← hβeq]; linarith
    have hb0 : 0 ≤ experiment.data.data.β := by rw [← hβeq]; linarith
    have hF : writerFactor G.data.β (actualPresence G j s) (mindActivity (G.state s) i)
        (actualError G i s) (mindRelation (G.state s) i j) ≤
        -(experiment.data.data.β * a * δ) := by
      unfold writerFactor
      rw [hβeq]
      have e1 : (1 - experiment.data.data.β) * actualPresence G j s * actualError G i s ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb1 hcn) he
      have e2 : mindActivity (G.state s) i *
          (actualPresence G j s - mindRelation (G.state s) i j) ≤ a * (-δ) := by
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left e2 hb0]
    have hFnp : writerFactor G.data.β (actualPresence G j s) (mindActivity (G.state s) i)
        (actualError G i s) (mindRelation (G.state s) i j) ≤ 0 := by
      have : 0 ≤ experiment.data.data.β * a * δ := mul_nonneg (mul_nonneg hb0 ha) hδ
      linarith
    have hg := hgain s hs
    nlinarith [mul_le_mul_of_nonpos_right hg hFnp, mul_le_mul_of_nonneg_left hF hmm]
  have hinc := physicalGlobal_increment G (.inl (i, j)) rfl h1 (by linarith : t1 ≤ t1 + h)
  have hint : (∫ s in t1..(t1 + h),
      assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j))) ≤
        -(mm * (experiment.data.data.β * a * δ)) * h := by
    have := intervalIntegral.integral_mono_on (by linarith : t1 ≤ t1 + h)
      (physicalGlobal_drift_coordinate_integrable G (.inl (i, j)) h1 (by linarith))
      (intervalIntegrable_const (c := -(mm * (experiment.data.data.β * a * δ)))) hdrift
    rw [intervalIntegral.integral_const, smul_eq_mul, show t1 + h - t1 = h by ring] at this
    linarith
  have hn := (abs_le.mp hnoise).2
  change G.state (t1 + h) (.inl (i, j)) - G.state t1 (.inl (i, j)) ≤ _
  rw [hinc]
  linarith

/-- 05.21 (21.4): for a positive rate λ, the integral of 1-exp(-λ(s-t0)) over
[t0,t0+h] is h-(1-exp(-λh))/λ, and it is at most λh²/2. -/
theorem trace_rise_integral {lr t0 h : ℝ} (hl : 0 < lr) (hh : 0 ≤ h) :
    (∫ s in t0..(t0 + h), (1 - Real.exp (-lr * (s - t0)))) = h - (1 - Real.exp (-lr * h)) / lr ∧
    h - (1 - Real.exp (-lr * h)) / lr ≤ lr * h ^ 2 / 2 := by
  have hd (x : ℝ) : HasDerivAt (fun s ↦ s + Real.exp (-lr * (s - t0)) / lr)
      (1 - Real.exp (-lr * (x - t0))) x := by
    have h1 : HasDerivAt (fun s ↦ -lr * (s - t0)) (-lr) x := by
      simpa using ((hasDerivAt_id x).sub_const t0).const_mul (-lr)
    have h3 : HasDerivAt (fun s ↦ s + Real.exp (-lr * (s - t0)) / lr)
        (1 + Real.exp (-lr * (x - t0)) * (-lr) / lr) x :=
      (hasDerivAt_id' x).add (h1.exp.div_const lr)
    convert h3 using 1
    field_simp
    ring
  have hint : (∫ s in t0..(t0 + h), (1 - Real.exp (-lr * (s - t0)))) =
      h - (1 - Real.exp (-lr * h)) / lr := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
      ((continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.sub continuous_const)))).intervalIntegrable _ _)]
    simp only [sub_self, mul_zero, Real.exp_zero, add_sub_cancel_left]
    field_simp
    ring
  refine ⟨hint, ?_⟩
  rw [← hint]
  have hle : (∫ s in t0..(t0 + h), (1 - Real.exp (-lr * (s - t0)))) ≤
      ∫ s in t0..(t0 + h), lr * (s - t0) := by
    apply intervalIntegral.integral_mono_on (by linarith)
      ((continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.sub continuous_const)))).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)
    intro s _
    change 1 - Real.exp (-lr * (s - t0)) ≤ lr * (s - t0)
    have := Real.add_one_le_exp (-lr * (s - t0))
    linarith
  have hval : (∫ s in t0..(t0 + h), lr * (s - t0)) = lr * h ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun x ↦ x) t0, integral_id]
    simp only [add_sub_cancel_left, sub_self]
    ring
  linarith

/-- For any case of noise. At the constant case this theorem is
`result_05_21_clause_3`. -/
theorem result_05_21_clause_3_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) (z : Ω)
    (i dnew : Fin N) {t0 h Xd Q Lc mp bW : ℝ} (h0 : 0 ≤ t0) (hh : 0 ≤ h)
    (htrace0 : ∀ l, mindTrace ((experiment.data.toPhysicalNoiseData.globalData z).state t0)
      dnew l = 0)
    (hx : ∀ s ∈ Icc t0 (t0 + h),
      mindActivity ((experiment.data.toPhysicalNoiseData.globalData z).state s) dnew ≤ Xd)
    (hW0 : mindRelation ((experiment.data.toPhysicalNoiseData.globalData z).state t0) i
      dnew = 0)
    (hQ : ∀ s ∈ Icc t0 (t0 + h), |(1 - experiment.data.data.β) *
      (actualError (experiment.data.toPhysicalNoiseData.globalData z) i s +
        mindRelation ((experiment.data.toPhysicalNoiseData.globalData z).state s) i dnew *
          mindActivity ((experiment.data.toPhysicalNoiseData.globalData z).state s) dnew) +
      experiment.data.data.β *
        mindActivity ((experiment.data.toPhysicalNoiseData.globalData z).state s) i| ≤ Q)
    (hgain : ∀ s ∈ Icc t0 (t0 + h),
      actualGain (experiment.data.toPhysicalNoiseData.globalData z) s ≤ mp)
    (hLc : ∀ r : Λ → ℝ, (∀ l, 0 ≤ r l ∧ r l ≤ Xd) →
      experiment.data.data.presence r ≤ Lc * ∑ l, r l)
    (hnoise : ∀ s ∈ Icc t0 (t0 + h),
      |(experiment.data.toPhysicalNoiseData.globalData z).driver s.toNNReal (.inl (i, dnew)) -
        (experiment.data.toPhysicalNoiseData.globalData z).driver t0.toNNReal
          (.inl (i, dnew))| ≤ bW)
    (hXd : 0 ≤ Xd) (hQ0 : 0 ≤ Q) (hLc0 : 0 ≤ Lc) (hmp : 0 ≤ mp) :
    |mindRelation ((experiment.data.toPhysicalNoiseData.globalData z).state (t0 + h)) i dnew| ≤
        mp * Q * Lc * Xd * (∑ l, (h - (1 - Real.exp (-experiment.data.data.rate l * h)) /
          experiment.data.data.rate l)) + 2 * bW ∧
    mp * Q * Lc * Xd * (∑ l, (h - (1 - Real.exp (-experiment.data.data.rate l * h)) /
        experiment.data.data.rate l)) ≤
      mp * Q * Lc * Xd * (h ^ 2 / 2 * ∑ l, experiment.data.data.rate l) := by
  set G := experiment.data.toPhysicalNoiseData.globalData z with hG
  have hβ0 : 0 < experiment.data.data.β := experiment.admission.binding_positive
  have hβ1 : experiment.data.data.β < 1 := experiment.admission.binding_lt_one
  have hβeq : G.data.β = experiment.data.data.β := rfl
  have hrate (l : Λ) : 0 < experiment.data.data.rate l := experiment.admission.rate_positive l
  have hrateeq (l : Λ) : G.data.rate l = experiment.data.data.rate l := rfl
  set t1 := t0 + h with ht1
  have h01 : t0 ≤ t1 := by linarith
  -- trace and presence bounds
  have htr (s : ℝ) (hs : s ∈ Icc t0 t1) (l : Λ) :
      0 ≤ mindTrace (G.state s) dnew l ∧
        mindTrace (G.state s) dnew l ≤ Xd * (1 - Real.exp (-experiment.data.data.rate l *
          (s - t0))) := by
    refine ⟨((physicalGlobal_coordinate_fields G).2 s (h0.trans hs.1)).2 dnew l, ?_⟩
    have := actual_trace_upper G dnew l h0 hs.1 (htrace0 l)
      (fun u hu ↦ hx u ⟨hu.1, hu.2.trans hs.2⟩)
    rwa [hrateeq] at this
  have hexp_le (l : Λ) (s : ℝ) (hs : s ∈ Icc t0 t1) :
      0 ≤ 1 - Real.exp (-experiment.data.data.rate l * (s - t0)) ∧
        1 - Real.exp (-experiment.data.data.rate l * (s - t0)) ≤ 1 := by
    constructor
    · have : Real.exp (-experiment.data.data.rate l * (s - t0)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hrate l, hs.1])
      linarith
    · linarith [Real.exp_pos (-experiment.data.data.rate l * (s - t0))]
  set B : ℝ → ℝ := fun s ↦ mp * Q * (Lc * Xd * ∑ l, (1 - Real.exp
    (-experiment.data.data.rate l * (s - t0)))) with hB
  have hBc : Continuous B := by
    apply continuous_const.mul (continuous_const.mul _)
    exact continuous_finsetSum _ (fun l _ ↦ continuous_const.sub (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))))
  have hB0 (s : ℝ) (hs : s ∈ Icc t0 t1) : 0 ≤ B s :=
    mul_nonneg (mul_nonneg hmp hQ0) (mul_nonneg (mul_nonneg hLc0 hXd)
      (Finset.sum_nonneg (fun l _ ↦ (hexp_le l s hs).1)))
  have hpres (s : ℝ) (hs : s ∈ Icc t0 t1) :
      0 ≤ actualPresence G dnew s ∧ actualPresence G dnew s ≤
        Lc * Xd * ∑ l, (1 - Real.exp (-experiment.data.data.rate l * (s - t0))) := by
    constructor
    · apply experiment.admission.presence_nonnegative
      intro l
      exact (htr s hs l).1
    · have hrange : ∀ l, 0 ≤ mindTrace (G.state s) dnew l ∧ mindTrace (G.state s) dnew l ≤ Xd :=
        fun l ↦ ⟨(htr s hs l).1, (htr s hs l).2.trans (by nlinarith [(hexp_le l s hs).2])⟩
      have h1 := hLc _ hrange
      have h2 : ∑ l, mindTrace (G.state s) dnew l ≤
          ∑ l, Xd * (1 - Real.exp (-experiment.data.data.rate l * (s - t0))) :=
        Finset.sum_le_sum (fun l _ ↦ (htr s hs l).2)
      rw [← Finset.mul_sum] at h2
      calc actualPresence G dnew s ≤ Lc * ∑ l, mindTrace (G.state s) dnew l := h1
        _ ≤ Lc * (Xd * ∑ l, (1 - Real.exp (-experiment.data.data.rate l * (s - t0)))) :=
          mul_le_mul_of_nonneg_left h2 hLc0
        _ = _ := by ring
  -- pointwise drift bounds
  have hgnn (s : ℝ) : 0 ≤ actualGain G s :=
    (experiment.admission.gain_positive _ (fun a b ↦ abs_nonneg _)).le
  have hdecomp (s : ℝ) : writerFactor G.data.β (actualPresence G dnew s)
      (mindActivity (G.state s) i) (actualError G i s) (mindRelation (G.state s) i dnew) =
      actualPresence G dnew s * ((1 - experiment.data.data.β) * (actualError G i s +
        mindRelation (G.state s) i dnew * mindActivity (G.state s) dnew) +
          experiment.data.data.β * mindActivity (G.state s) i) -
      mindRelation (G.state s) i dnew * ((1 - experiment.data.data.β) * actualPresence G dnew s *
        mindActivity (G.state s) dnew + experiment.data.data.β * mindActivity (G.state s) i) := by
    simp only [writerFactor, hβeq]
    ring
  have hloss (s : ℝ) (hs : s ∈ Icc t0 t1) : 0 ≤ (1 - experiment.data.data.β) *
      actualPresence G dnew s * mindActivity (G.state s) dnew +
        experiment.data.data.β * mindActivity (G.state s) i := by
    have hxs := (physicalGlobal_coordinate_fields G).2 s (h0.trans hs.1)
    exact add_nonneg (mul_nonneg (mul_nonneg (by linarith) (hpres s hs).1) (hxs.1 dnew))
      (mul_nonneg hβ0.le (hxs.1 i))
  have hup (s : ℝ) (hs : s ∈ Icc t0 t1) (hw : 0 < mindRelation (G.state s) i dnew) :
      assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, dnew)) ≤ B s := by
    rw [actual_writer_drift, hdecomp]
    have hq := abs_le.mp (hQ s hs)
    have hc := hpres s hs
    have hl := hloss s hs
    have hF : actualPresence G dnew s * ((1 - experiment.data.data.β) * (actualError G i s +
        mindRelation (G.state s) i dnew * mindActivity (G.state s) dnew) +
          experiment.data.data.β * mindActivity (G.state s) i) -
        mindRelation (G.state s) i dnew * ((1 - experiment.data.data.β) * actualPresence G dnew s *
          mindActivity (G.state s) dnew + experiment.data.data.β * mindActivity (G.state s) i) ≤
        actualPresence G dnew s * Q := by
      nlinarith [mul_le_mul_of_nonneg_left hq.2 hc.1, mul_nonneg hw.le hl]
    have hg := hgain s hs
    have hgn := hgnn s
    calc _ ≤ actualGain G s * (actualPresence G dnew s * Q) :=
          mul_le_mul_of_nonneg_left hF hgn
      _ ≤ mp * (actualPresence G dnew s * Q) :=
          mul_le_mul_of_nonneg_right hg (mul_nonneg hc.1 hQ0)
      _ ≤ B s := by
          simp only [hB]
          nlinarith [mul_le_mul_of_nonneg_left hc.2 (mul_nonneg hmp hQ0)]
  have hlow (s : ℝ) (hs : s ∈ Icc t0 t1) (hw : mindRelation (G.state s) i dnew < 0) :
      -B s ≤ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, dnew)) := by
    rw [actual_writer_drift, hdecomp]
    have hq := abs_le.mp (hQ s hs)
    have hc := hpres s hs
    have hl := hloss s hs
    have hF : -(actualPresence G dnew s * Q) ≤ actualPresence G dnew s *
        ((1 - experiment.data.data.β) * (actualError G i s +
        mindRelation (G.state s) i dnew * mindActivity (G.state s) dnew) +
          experiment.data.data.β * mindActivity (G.state s) i) -
        mindRelation (G.state s) i dnew * ((1 - experiment.data.data.β) * actualPresence G dnew s *
          mindActivity (G.state s) dnew + experiment.data.data.β * mindActivity (G.state s) i) := by
      nlinarith [mul_le_mul_of_nonneg_left hq.1 hc.1, mul_nonneg (neg_nonneg.mpr hw.le) hl]
    have hg := hgain s hs
    have hgn := hgnn s
    have hcq : 0 ≤ actualPresence G dnew s * Q := mul_nonneg hc.1 hQ0
    calc -B s ≤ -(mp * (actualPresence G dnew s * Q)) := by
          simp only [hB]
          nlinarith [mul_le_mul_of_nonneg_left hc.2 (mul_nonneg hmp hQ0)]
      _ ≤ -(actualGain G s * (actualPresence G dnew s * Q)) := by
          nlinarith [mul_le_mul_of_nonneg_right hg hcq]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hF hgn]
  -- barrier
  have hDint := physicalGlobal_drift_coordinate_integrable G (.inl (i, dnew)) h0 h01
  have hwc : ContinuousOn (fun s ↦ mindRelation (G.state s) i dnew) (Icc t0 t1) :=
    ((continuous_apply _).comp G.state.continuous).continuousOn
  set M : ℝ → ℝ := fun s ↦ G.driver s.toNNReal (.inl (i, dnew)) -
    G.driver t0.toNNReal (.inl (i, dnew)) with hM
  have hinc (a : ℝ) (ha : a ∈ Icc t0 t1) :
      mindRelation (G.state t1) i dnew - mindRelation (G.state a) i dnew =
        (∫ s in a..t1, assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
          (.inl (i, dnew))) + (M t1 - M a) := by
    have := physicalGlobal_increment G (.inl (i, dnew)) rfl (h0.trans ha.1) ha.2
    change G.state t1 (.inl (i, dnew)) - G.state a (.inl (i, dnew)) = _
    rw [this]
    simp only [hM]
    ring
  have hupper := barrier_upper h01 (fun s ↦ mindRelation (G.state s) i dnew)
    (fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, dnew))) B M
    hwc hDint (hBc.intervalIntegrable _ _) hB0 (fun s hs ↦ hnoise s hs) hinc
    (fun s hs hw ↦ hup s hs hw) (by rw [hW0])
  have hlower := barrier_upper h01 (fun s ↦ -mindRelation (G.state s) i dnew)
    (fun s ↦ -assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, dnew))) B
    (fun s ↦ -M s) hwc.neg hDint.neg (hBc.intervalIntegrable _ _) hB0
    (fun s hs ↦ by rw [abs_neg]; exact hnoise s hs)
    (fun a ha ↦ by rw [intervalIntegral.integral_neg]; linarith [hinc a ha])
    (fun s hs hw ↦ by have := hlow s hs (by linarith); linarith) (by rw [hW0]; simp)
  -- the integral of B
  have hBint : (∫ s in t0..t1, B s) = mp * Q * Lc * Xd *
      (∑ l, (h - (1 - Real.exp (-experiment.data.data.rate l * h)) /
        experiment.data.data.rate l)) := by
    simp only [hB]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum
        (f := fun l x ↦ 1 - Real.exp (-experiment.data.data.rate l * (x - t0)))
        (fun l _ ↦ (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul
          (continuous_id.sub continuous_const)))).intervalIntegrable _ _)]
    rw [Finset.sum_congr rfl (fun l _ ↦ (trace_rise_integral (t0 := t0) (hrate l) hh).1)]
    ring
  refine ⟨?_, ?_⟩
  · rw [← hBint]
    exact abs_le.mpr ⟨by linarith, hupper⟩
  · have hsum : (∑ l, (h - (1 - Real.exp (-experiment.data.data.rate l * h)) /
        experiment.data.data.rate l)) ≤ h ^ 2 / 2 * ∑ l, experiment.data.data.rate l := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro l _
      have := (trace_rise_integral (t0 := t0) (hrate l) hh).2
      linarith
    exact mul_le_mul_of_nonneg_left hsum (mul_nonneg (mul_nonneg (mul_nonneg hmp hQ0) hLc0) hXd)

/-- For any case of noise. At the constant case this theorem is
`result_05_21_clause_3_order`. -/
theorem result_05_21_clause_3_order_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) (z : Ω)
    (i j dnew : Fin N) {t0 h pm pp a wp Es mm bWj Xd Q Lc mp bW : ℝ} (h0 : 0 ≤ t0) (hh : 0 ≤ h)
    (hpres : ∀ s ∈ Icc t0 (t0 + h),
      pm ≤ actualPresence (experiment.data.toPhysicalNoiseData.globalData z) j s ∧
        actualPresence (experiment.data.toPhysicalNoiseData.globalData z) j s ≤ pp)
    (hact : ∀ s ∈ Icc t0 (t0 + h),
      a ≤ mindActivity ((experiment.data.toPhysicalNoiseData.globalData z).state s) i)
    (hlink : ∀ s ∈ Icc t0 (t0 + h),
      mindRelation ((experiment.data.toPhysicalNoiseData.globalData z).state s) i j ≤ wp)
    (herr : ∀ s ∈ Icc t0 (t0 + h),
      -Es ≤ actualError (experiment.data.toPhysicalNoiseData.globalData z) i s)
    (hgain : ∀ s ∈ Icc t0 (t0 + h),
      mm ≤ actualGain (experiment.data.toPhysicalNoiseData.globalData z) s)
    (hnoiseJ : |(experiment.data.toPhysicalNoiseData.globalData z).driver (t0 + h).toNNReal
        (.inl (i, j)) -
      (experiment.data.toPhysicalNoiseData.globalData z).driver t0.toNNReal (.inl (i, j))| ≤
        bWj)
    (ha : 0 ≤ a) (hwp : wp < pm) (hEs : 0 ≤ Es) (hmm : 0 ≤ mm)
    (hd : 0 ≤ experiment.data.data.β * a * (pm - wp) - (1 - experiment.data.data.β) * pp * Es)
    (htrace0 : ∀ l, mindTrace ((experiment.data.toPhysicalNoiseData.globalData z).state t0)
      dnew l = 0)
    (hx : ∀ s ∈ Icc t0 (t0 + h),
      mindActivity ((experiment.data.toPhysicalNoiseData.globalData z).state s) dnew ≤ Xd)
    (hW0 : mindRelation ((experiment.data.toPhysicalNoiseData.globalData z).state t0) i
      dnew = 0)
    (hQ : ∀ s ∈ Icc t0 (t0 + h), |(1 - experiment.data.data.β) *
      (actualError (experiment.data.toPhysicalNoiseData.globalData z) i s +
        mindRelation ((experiment.data.toPhysicalNoiseData.globalData z).state s) i dnew *
          mindActivity ((experiment.data.toPhysicalNoiseData.globalData z).state s) dnew) +
      experiment.data.data.β *
        mindActivity ((experiment.data.toPhysicalNoiseData.globalData z).state s) i| ≤ Q)
    (hgainUp : ∀ s ∈ Icc t0 (t0 + h),
      actualGain (experiment.data.toPhysicalNoiseData.globalData z) s ≤ mp)
    (hLc : ∀ r : Λ → ℝ, (∀ l, 0 ≤ r l ∧ r l ≤ Xd) →
      experiment.data.data.presence r ≤ Lc * ∑ l, r l)
    (hnoiseD : ∀ s ∈ Icc t0 (t0 + h),
      |(experiment.data.toPhysicalNoiseData.globalData z).driver s.toNNReal (.inl (i, dnew)) -
        (experiment.data.toPhysicalNoiseData.globalData z).driver t0.toNNReal
          (.inl (i, dnew))| ≤ bW)
    (hXd : 0 ≤ Xd) (hQ0 : 0 ≤ Q) (hLc0 : 0 ≤ Lc) (hmp : 0 ≤ mp)
    (hgap : mp * Q * Lc * Xd * (h ^ 2 / 2 * ∑ l, experiment.data.data.rate l) + 2 * bW <
      mm * (experiment.data.data.β * a * (pm - wp) - (1 - experiment.data.data.β) * pp * Es) * h -
        bWj) :
    |mindRelation ((experiment.data.toPhysicalNoiseData.globalData z).state (t0 + h)) i dnew -
        mindRelation ((experiment.data.toPhysicalNoiseData.globalData z).state t0) i dnew| <
      mindRelation ((experiment.data.toPhysicalNoiseData.globalData z).state (t0 + h)) i j -
        mindRelation ((experiment.data.toPhysicalNoiseData.globalData z).state t0) i j := by
  have hj := result_05_21_clause_2_general experiment z i j h0 hh hpres hact hlink herr hgain
      hnoiseJ ha
    hwp hEs hmm hd
  have hdn := result_05_21_clause_3_general experiment z i dnew h0 hh htrace0 hx hW0 hQ hgainUp hLc
    hnoiseD hXd hQ0 hLc0 hmp
  rw [hW0, sub_zero]
  linarith [hdn.1, hdn.2]

/-- For any case of noise. At the constant case this theorem is
`result_05_21_clause_4`. -/
theorem result_05_21_clause_4_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) (z : Ω)
    (dn : Fin N) {t0 h bx : ℝ} (h0 : 0 ≤ t0)
    (htarget : ∀ s ∈ Icc t0 (t0 + h), normalizedTarget experiment.data.data.activity.σ
      experiment.data.data.activity.g (assembledInputs
        (experiment.data.toPhysicalNoiseData.globalData z).data
        ((experiment.data.toPhysicalNoiseData.globalData z).input s)
        ((experiment.data.toPhysicalNoiseData.globalData z).pulse s)
        ((experiment.data.toPhysicalNoiseData.globalData z).state s)) dn = 0)
    (hnoise : ∀ s ∈ Icc t0 (t0 + h),
      |(experiment.data.toPhysicalNoiseData.globalData z).driver s.toNNReal (.inr (.inl dn)) -
        (experiment.data.toPhysicalNoiseData.globalData z).driver t0.toNNReal
          (.inr (.inl dn))| ≤ bx) :
    (∀ t ∈ Icc t0 (t0 + h),
      |mindActivity ((experiment.data.toPhysicalNoiseData.globalData z).state t) dn -
        mindActivity ((experiment.data.toPhysicalNoiseData.globalData z).state t0) dn *
          Real.exp (-experiment.data.data.activity.ν * (t - t0))| ≤ 4 * bx) ∧
    (∀ l, ∀ t ∈ Icc t0 (t0 + h),
      |mindTrace ((experiment.data.toPhysicalNoiseData.globalData z).state t) dn l -
        traceDecay (experiment.data.data.rate l) experiment.data.data.activity.ν
          (mindTrace ((experiment.data.toPhysicalNoiseData.globalData z).state t0) dn l)
          (mindActivity ((experiment.data.toPhysicalNoiseData.globalData z).state t0) dn)
          (t - t0)| ≤ 4 * bx * (1 - Real.exp (-experiment.data.data.rate l * (t - t0)))) := by
  set G := experiment.data.toPhysicalNoiseData.globalData z with hG
  have hact := actual_zero_target_decay G dn h0 htarget hnoise
  refine ⟨hact, fun l t ht ↦ ?_⟩
  exact actual_trace_decay G dn l h0 hact t ht

/-- 05.25 (3)--(4): in the constant-coefficient comparison with three contents
(item a, item b and shared associate h), the limiting cue link
p_b((1-β)E+βX_a)/(βX_a+(1-β)(p_aX_a+p_bX_b+p_hX_h)) as a function of the
associate's activity X_h. -/
def rowLimit (β pa pb ph Xa Xb E Xh : ℝ) : ℝ :=
  pb * ((1 - β) * E + β * Xa) / (β * Xa + (1 - β) * (pa * Xa + pb * Xb + ph * Xh))

/-- For any case of noise. At the constant case this theorem is
`result_05_25_clause_5`. -/
theorem result_05_25_clause_5_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {pa pb Xa Xb E c : ℝ} (hc : 0 < c) :
    (∀ ph Xh ph' Xh', ph * Xh = ph' * Xh' →
      rowLimit experiment.data.data.β pa pb ph Xa Xb E Xh =
        rowLimit experiment.data.data.β pa pb ph' Xa Xb E Xh') ∧
    (0 ≤ pb * ((1 - experiment.data.data.β) * E + experiment.data.data.β * Xa) →
      ∀ ph Xh ph' Xh', ph * Xh ≤ ph' * Xh' →
      0 < experiment.data.data.β * Xa +
        (1 - experiment.data.data.β) * (pa * Xa + pb * Xb + ph * Xh) →
      rowLimit experiment.data.data.β pa pb ph' Xa Xb E Xh' ≤
        rowLimit experiment.data.data.β pa pb ph Xa Xb E Xh) ∧
    (0 < pb * ((1 - experiment.data.data.β) * E + experiment.data.data.β * Xa) →
      ∀ ph Xh ph' Xh', ph * Xh < ph' * Xh' →
      0 < experiment.data.data.β * Xa +
        (1 - experiment.data.data.β) * (pa * Xa + pb * Xb + ph * Xh) →
      rowLimit experiment.data.data.β pa pb ph' Xa Xb E Xh' <
        rowLimit experiment.data.data.β pa pb ph Xa Xb E Xh) ∧
    (0 < experiment.data.data.β * Xa + (1 - experiment.data.data.β) * (pa * Xa + pb * Xb) →
      ∃ Y0, ∀ ph Xh, Y0 < ph * Xh →
        rowLimit experiment.data.data.β pa pb ph Xa Xb E Xh < c ∧
        ∀ m, 0 < m → ∀ t, 0 ≤ t →
          pb * referenceActivity (m * (experiment.data.data.β * Xa +
              (1 - experiment.data.data.β) * (pa * Xa + pb * Xb + ph * Xh)))
            (((1 - experiment.data.data.β) * E + experiment.data.data.β * Xa) /
              (experiment.data.data.β * Xa +
                (1 - experiment.data.data.β) * (pa * Xa + pb * Xb + ph * Xh))) 0 t < c) := by
  set β := experiment.data.data.β with hβ
  have hβ0 : 0 < β := experiment.admission.binding_positive
  have hβ1 : β < 1 := experiment.admission.binding_lt_one
  have h1β : 0 < 1 - β := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ph Xh ph' Xh' heq
    simp only [rowLimit, heq]
  · intro hnum ph Xh ph' Xh' hle hden
    unfold rowLimit
    have hden' : 0 < β * Xa + (1 - β) * (pa * Xa + pb * Xb + ph' * Xh') := by
      nlinarith [mul_le_mul_of_nonneg_left hle h1β.le]
    apply div_le_div_of_nonneg_left hnum hden
    nlinarith [mul_le_mul_of_nonneg_left hle h1β.le]
  · intro hnum ph Xh ph' Xh' hlt hden
    unfold rowLimit
    have hden' : 0 < β * Xa + (1 - β) * (pa * Xa + pb * Xb + ph' * Xh') := by
      nlinarith [mul_lt_mul_of_pos_left hlt h1β]
    apply div_lt_div_of_pos_left hnum hden
    nlinarith [mul_lt_mul_of_pos_left hlt h1β]
  · intro hden0
    set A := pb * ((1 - β) * E + β * Xa) with hA
    set D0 := β * Xa + (1 - β) * (pa * Xa + pb * Xb) with hD0
    refine ⟨max 0 (|A| / (c * (1 - β))), fun ph Xh hY ↦ ?_⟩
    have hYpos : 0 < ph * Xh := lt_of_le_of_lt (le_max_left _ _) hY
    have hY2 : |A| / (c * (1 - β)) < ph * Xh := lt_of_le_of_lt (le_max_right _ _) hY
    have hk : 0 < c * (1 - β) := mul_pos hc h1β
    have hsplit : β * Xa + (1 - β) * (pa * Xa + pb * Xb + ph * Xh) =
        D0 + (1 - β) * (ph * Xh) := by
      rw [hD0]; ring
    have hden : 0 < β * Xa + (1 - β) * (pa * Xa + pb * Xb + ph * Xh) := by
      rw [hsplit]; nlinarith [mul_pos h1β hYpos]
    have h4 : |A| < c * ((1 - β) * (ph * Xh)) := by
      rw [div_lt_iff₀ hk] at hY2
      linarith
    have hlim : rowLimit β pa pb ph Xa Xb E Xh < c := by
      unfold rowLimit
      rw [div_lt_iff₀ hden, hsplit]
      nlinarith [le_abs_self A, mul_pos hc hden0]
    refine ⟨hlim, fun m hm t ht ↦ ?_⟩
    set e := Real.exp (-(m * (β * Xa + (1 - β) * (pa * Xa + pb * Xb + ph * Xh))) * t) with he
    have he0 : 0 < e := Real.exp_pos _
    have he1 : e ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have := mul_nonneg (mul_pos hm hden).le ht
      linarith
    have hrow : pb * referenceActivity (m * (β * Xa + (1 - β) * (pa * Xa + pb * Xb + ph * Xh)))
        (((1 - β) * E + β * Xa) / (β * Xa + (1 - β) * (pa * Xa + pb * Xb + ph * Xh))) 0 t =
        rowLimit β pa pb ph Xa Xb E Xh * (1 - e) := by
      simp only [referenceActivity, rowLimit, he]
      field_simp
      ring
    rw [hrow]
    rcases le_or_gt 0 (rowLimit β pa pb ph Xa Xb E Xh) with hL | hL
    · nlinarith
    · nlinarith

/-- For any case of noise. At the constant case this theorem is
`result_05_26_clause_3_hw5`. -/
theorem result_05_26_clause_3_hw5_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (Jin Jin' : Fin N → ℝ) (hJ : ∀ l, 0 ≤ Jin l) (hJ' : ∀ l, 0 ≤ Jin' l) (i : Fin N) :
    let σ := experiment.data.data.activity.σ
    let g := experiment.data.data.activity.g
    let D := pool σ Jin * (Jin' i - Jin i) - Jin i * (pool σ Jin' - pool σ Jin)
    Jin' i / pool σ Jin' - Jin i / pool σ Jin = D / (pool σ Jin * pool σ Jin') ∧
    (0 < normalizedTarget σ g Jin i → 0 < normalizedTarget σ g Jin' i →
      normalizedTarget σ g Jin' i - normalizedTarget σ g Jin i =
        D / (pool σ Jin * pool σ Jin') ∧
      (0 < normalizedTarget σ g Jin' i - normalizedTarget σ g Jin i ↔ 0 < D)) ∧
    (normalizedTarget σ g Jin i = 0 →
      normalizedTarget σ g Jin i ≤ normalizedTarget σ g Jin' i) := by
  intro σ g D
  have hP : 0 < pool σ Jin := pool_pos σ Jin experiment.data.data.activity.σ_pos hJ
  have hP' : 0 < pool σ Jin' := pool_pos σ Jin' experiment.data.data.activity.σ_pos hJ'
  have hshare : Jin' i / pool σ Jin' - Jin i / pool σ Jin = D / (pool σ Jin * pool σ Jin') := by
    simp only [D]
    field_simp
    ring
  have pos_eq (K : Fin N → ℝ) (h : 0 < normalizedTarget σ g K i) :
      normalizedTarget σ g K i = K i / pool σ K - g := by
    unfold normalizedTarget at h ⊢
    rcases le_total (K i / pool σ K - g) 0 with hc | hc
    · rw [max_eq_right hc] at h
      exact absurd h (lt_irrefl 0)
    · exact max_eq_left hc
  refine ⟨hshare, ?_, ?_⟩
  · intro h1 h2
    have hdiff : normalizedTarget σ g Jin' i - normalizedTarget σ g Jin i =
        D / (pool σ Jin * pool σ Jin') := by
      rw [pos_eq Jin h1, pos_eq Jin' h2, ← hshare]
      ring
    refine ⟨hdiff, ?_⟩
    rw [hdiff]
    exact div_pos_iff_of_pos_right (mul_pos hP hP')
  · intro h0
    rw [h0]
    exact le_max_right _ _

/-- For any case of noise. At the constant case this theorem is
`result_05_26_clause_3_hw6`. -/
theorem result_05_26_clause_3_hw6_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (e R x : Fin N → ℝ) (W B : Fin N → Fin N → ℝ) (ψ' : Fin N → ℝ)
    (hψ : ∀ l, HasDerivAt experiment.data.data.transform.ψ (ψ' l)
      (rawInput e R W x l)) (i : Fin N) :
    HasDerivAt (fun τ ↦ experiment.data.data.transform.ψ
        (rawInput e R (fun a b ↦ W a b + τ * B a b) x i) /
      (experiment.data.data.activity.σ + ∑ l, experiment.data.data.transform.ψ
        (rawInput e R (fun a b ↦ W a b + τ * B a b) x l)))
      (((experiment.data.data.activity.σ + ∑ l, experiment.data.data.transform.ψ
          (rawInput e R W x l)) * (ψ' i * ∑ j, x j * B i j) -
        experiment.data.data.transform.ψ (rawInput e R W x i) *
          ∑ l, ψ' l * ∑ j, x j * B l j) /
        (experiment.data.data.activity.σ + ∑ l, experiment.data.data.transform.ψ
          (rawInput e R W x l)) ^ 2) 0 := by
  set ψ := experiment.data.data.transform.ψ with hψdef
  set σ := experiment.data.data.activity.σ with hσ
  have hin (l : Fin N) : HasDerivAt (fun τ ↦ rawInput e R (fun a b ↦ W a b + τ * B a b) x l)
      (∑ j, x j * B l j) 0 := by
    have hfun : (fun τ ↦ rawInput e R (fun a b ↦ W a b + τ * B a b) x l) =
        fun τ ↦ rawInput e R W x l + τ * ∑ j, x j * B l j := by
      funext τ
      have hs : ∑ j, (W l j + τ * B l j) * x j = ∑ j, W l j * x j + τ * ∑ j, x j * B l j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ ↦ by ring)
      simp only [rawInput, hs]
      ring
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∑ j, x j * B l j)).const_add
      (rawInput e R W x l)
  have hzero (l : Fin N) : rawInput e R (fun a b ↦ W a b + 0 * B a b) x l = rawInput e R W x l := by
    simp
  have hJd (l : Fin N) : HasDerivAt (fun τ ↦ ψ (rawInput e R (fun a b ↦ W a b + τ * B a b) x l))
      (ψ' l * ∑ j, x j * B l j) 0 := by
    have h := hψ l
    rw [← hzero l] at h
    exact h.comp 0 (hin l)
  have hden : HasDerivAt (fun τ ↦ σ + ∑ l, ψ (rawInput e R (fun a b ↦ W a b + τ * B a b) x l))
      (∑ l, ψ' l * ∑ j, x j * B l j) 0 := by
    have := (HasDerivAt.fun_sum (u := Finset.univ) (fun l _ ↦ hJd l)).const_add σ
    simpa using this
  have hP0 : (σ + ∑ l, ψ (rawInput e R (fun a b ↦ W a b + 0 * B a b) x l)) ≠ 0 := by
    have hpos : 0 < σ + ∑ l, ψ (rawInput e R (fun a b ↦ W a b + 0 * B a b) x l) :=
      add_pos_of_pos_of_nonneg experiment.data.data.activity.σ_pos (Finset.sum_nonneg (fun l _ ↦
        experiment.data.data.transform.nonneg _))
    exact hpos.ne'
  have hq := (hJd i).div hden hP0
  simp only [hzero] at hq
  convert hq using 1
  ring

/-- 05.26 (HW7): the reference activity convolution X_i(t0,d) from a start x0
and target T over elapsed time d after t0. -/
def referenceConvolution (ν x0 : ℝ) (Tg : ℝ → ℝ) (t0 d : ℝ) : ℝ :=
  Real.exp (-ν * d) * x0 + ν * ∫ w in (0:ℝ)..d, Real.exp (-ν * (d - w)) * Tg (t0 + w)

/-- For any case of noise. At the constant case this theorem is
`result_05_26_clause_3_hw7`. -/
theorem result_05_26_clause_3_hw7_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H)
    (tested : Finset (Fin N)) {t0 Hh need : ℝ} (h0 : 0 ≤ t0) (hHh : 0 ≤ Hh)
    (htest : t0 + Hh ≤ H) :
    (∀ i, ∀ d ∈ Icc 0 Hh, R.path.IccExtend H.coe_nonneg (t0 + d) (.inr (.inl i)) =
      referenceConvolution experiment.data.data.activity.ν
        (R.path.IccExtend H.coe_nonneg t0 (.inr (.inl i))) (R.target i) t0 d) ∧
    (∀ i, (0 ≤ sInf ((fun d ↦ referenceConvolution experiment.data.data.activity.ν
        (R.path.IccExtend H.coe_nonneg t0 (.inr (.inl i))) (R.target i) t0 d) '' Icc 0 Hh) -
          need ↔ ∀ d ∈ Icc 0 Hh,
            need ≤ R.path.IccExtend H.coe_nonneg (t0 + d) (.inr (.inl i)))) ∧
    (tested.filter (fun i ↦ 0 ≤ sInf ((fun d ↦ referenceConvolution
        experiment.data.data.activity.ν (R.path.IccExtend H.coe_nonneg t0 (.inr (.inl i)))
        (R.target i) t0 d) '' Icc 0 Hh) - need)).card =
      (tested.filter (fun i ↦ ∀ d ∈ Icc 0 Hh,
        need ≤ R.path.IccExtend H.coe_nonneg (t0 + d) (.inr (.inl i)))).card := by
  set ν := experiment.data.data.activity.ν with hν
  have hνeq : experiment.data.toPhysicalNoiseData.data.activity.ν = ν := rfl
  have hconv (i : Fin N) (d : ℝ) (hd : d ∈ Icc 0 Hh) :
      R.path.IccExtend H.coe_nonneg (t0 + d) (.inr (.inl i)) =
        referenceConvolution ν (R.path.IccExtend H.coe_nonneg t0 (.inr (.inl i)))
          (R.target i) t0 d := by
    rw [learningReference_activity_shift R i h0 (by linarith [hd.1]) (by linarith [hd.2])]
    simp only [hνeq]
    unfold referenceConvolution
    have hcv := intervalIntegral.integral_comp_add_left
      (fun s ↦ Real.exp (-ν * (t0 + d - s)) * R.target i s) t0 (a := 0) (b := d)
    simp only [add_zero] at hcv
    rw [← hcv]
    have hint : (∫ w in (0:ℝ)..d, Real.exp (-ν * (t0 + d - (t0 + w))) * R.target i (t0 + w)) =
        ∫ w in (0:ℝ)..d, Real.exp (-ν * (d - w)) * R.target i (t0 + w) := by
      apply intervalIntegral.integral_congr
      intro w _
      simp only []
      ring_nf
    rw [hint, show t0 + d - t0 = d by ring]
  have hiff (i : Fin N) : (0 ≤ sInf ((fun d ↦ referenceConvolution ν
      (R.path.IccExtend H.coe_nonneg t0 (.inr (.inl i))) (R.target i) t0 d) '' Icc 0 Hh) -
        need ↔ ∀ d ∈ Icc 0 Hh,
          need ≤ R.path.IccExtend H.coe_nonneg (t0 + d) (.inr (.inl i))) := by
    have hcont : ContinuousOn (fun d ↦ referenceConvolution ν
        (R.path.IccExtend H.coe_nonneg t0 (.inr (.inl i))) (R.target i) t0 d) (Icc 0 Hh) := by
      have heq : EqOn (fun d ↦ R.path.IccExtend H.coe_nonneg (t0 + d) (.inr (.inl i)))
          (fun d ↦ referenceConvolution ν
            (R.path.IccExtend H.coe_nonneg t0 (.inr (.inl i))) (R.target i) t0 d) (Icc 0 Hh) :=
        fun d hd ↦ hconv i d hd
      refine ContinuousOn.congr ?_ heq.symm
      exact ((continuous_apply _).comp ((R.path.IccExtend H.coe_nonneg).continuous.comp
        (continuous_const.add continuous_id))).continuousOn
    have hbdd := isCompact_Icc.bddBelow_image hcont
    have hne : ((fun d ↦ referenceConvolution ν
        (R.path.IccExtend H.coe_nonneg t0 (.inr (.inl i))) (R.target i) t0 d) ''
          Icc 0 Hh).Nonempty := ⟨_, 0, ⟨le_rfl, hHh⟩, rfl⟩
    rw [sub_nonneg, le_csInf_iff hbdd hne]
    constructor
    · intro h d hd
      rw [hconv i d hd]
      exact h _ ⟨d, hd, rfl⟩
    · rintro h _ ⟨d, hd, rfl⟩
      dsimp only
      rw [← hconv i d hd]
      exact h d hd
  refine ⟨hconv, hiff, ?_⟩
  congr 1
  exact Finset.filter_congr (fun i _ ↦ hiff i)

/-- For any case of noise. At the constant case this theorem is
`result_05_26_clause_3_hw7_unbounded`. -/
theorem result_05_26_clause_3_hw7_unbounded_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (R : ∀ H : ℝ≥0, LearningReference experiment.data.toPhysicalNoiseData.data H)
    (continuing : ∀ H H' : ℝ≥0, H ≤ H' → ∀ s ∈ Icc 0 (H : ℝ),
      (R H).path.IccExtend H.coe_nonneg s = (R H').path.IccExtend H'.coe_nonneg s)
    (tested : Finset (Fin N)) {t0 need : ℝ} (h0 : 0 ≤ t0) :
    let x := fun (i : Fin N) (d : ℝ) ↦
      (R (t0 + d).toNNReal).path.IccExtend (t0 + d).toNNReal.coe_nonneg (t0 + d) (.inr (.inl i))
    let X := fun (i : Fin N) (d : ℝ) ↦ referenceConvolution experiment.data.data.activity.ν
      ((R t0.toNNReal).path.IccExtend t0.toNNReal.coe_nonneg t0 (.inr (.inl i)))
      ((R (t0 + d).toNNReal).target i) t0 d
    (∀ i d, 0 ≤ d → x i d = X i d) ∧
    (∀ i, (0 ≤ sInf (X i '' Ici 0) - need ↔ ∀ d, 0 ≤ d → need ≤ x i d)) ∧
    (tested.filter (fun i ↦ 0 ≤ sInf (X i '' Ici 0) - need)).card =
      (tested.filter (fun i ↦ ∀ d, 0 ≤ d → need ≤ x i d)).card := by
  intro x X
  have hconv (i : Fin N) (d : ℝ) (hd : 0 ≤ d) : x i d = X i d := by
    have htd : ((t0 + d).toNNReal : ℝ) = t0 + d := Real.coe_toNNReal _ (by linarith)
    have hfin := (result_05_26_clause_3_hw7_general experiment (R (t0 + d).toNNReal) ∅ (need := 0)
      h0 hd htd.ge).1 i d ⟨hd, le_rfl⟩
    have hstart : (R t0.toNNReal).path.IccExtend t0.toNNReal.coe_nonneg t0 =
        (R (t0 + d).toNNReal).path.IccExtend (t0 + d).toNNReal.coe_nonneg t0 :=
      continuing _ _ (Real.toNNReal_le_toNNReal (by linarith))
        t0 ⟨h0, (Real.coe_toNNReal _ h0).ge⟩
    simp only [x, X, hstart]
    exact hfin
  have hiff (i : Fin N) : (0 ≤ sInf (X i '' Ici 0) - need ↔ ∀ d, 0 ≤ d → need ≤ x i d) := by
    have hbdd : BddBelow (X i '' Ici 0) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨d, hd, rfl⟩
      rw [← hconv i d hd]
      exact ((R (t0 + d).toNNReal).physical _).1 i
    have hne : (X i '' Ici 0).Nonempty := ⟨_, 0, le_refl (0 : ℝ), rfl⟩
    rw [sub_nonneg, le_csInf_iff hbdd hne]
    constructor
    · intro h d hd
      rw [hconv i d hd]
      exact h _ ⟨d, hd, rfl⟩
    · rintro h _ ⟨d, hd, rfl⟩
      rw [← hconv i d hd]
      exact h d hd
  refine ⟨hconv, hiff, ?_⟩
  congr 1
  exact Finset.filter_congr (fun i _ ↦ hiff i)

/-- For any case of noise. At the constant case this theorem is
`result_05_26_clause_3_hw8`. -/
theorem result_05_26_clause_3_hw8_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R1 R2 : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N)
    {t0 d : ℝ} (h0 : 0 ≤ t0) (hd0 : 0 ≤ d) (hd : t0 + d ≤ H)
    (hmatch : R1.path.IccExtend H.coe_nonneg t0 (.inr (.inl i)) =
      R2.path.IccExtend H.coe_nonneg t0 (.inr (.inl i))) :
    R2.path.IccExtend H.coe_nonneg (t0 + d) (.inr (.inl i)) -
        R1.path.IccExtend H.coe_nonneg (t0 + d) (.inr (.inl i)) =
      experiment.data.data.activity.ν * ∫ w in (0:ℝ)..d,
        Real.exp (-experiment.data.data.activity.ν * (d - w)) *
          (R2.target i (t0 + w) - R1.target i (t0 + w)) ∧
    ((∀ w ∈ Icc 0 d, R1.target i (t0 + w) ≤ R2.target i (t0 + w)) →
      R1.path.IccExtend H.coe_nonneg (t0 + d) (.inr (.inl i)) ≤
        R2.path.IccExtend H.coe_nonneg (t0 + d) (.inr (.inl i))) ∧
    ((∀ w ∈ Icc 0 d, R2.target i (t0 + w) ≤ R1.target i (t0 + w)) →
      R2.path.IccExtend H.coe_nonneg (t0 + d) (.inr (.inl i)) ≤
        R1.path.IccExtend H.coe_nonneg (t0 + d) (.inr (.inl i))) := by
  set ν := experiment.data.data.activity.ν with hν
  have hνp : 0 < ν := experiment.data.data.activity.ν_pos
  have e1 := (result_05_26_clause_3_hw7_general experiment R1 ∅ h0 hd0 hd (need := 0)).1 i d
    ⟨hd0, le_rfl⟩
  have e2 := (result_05_26_clause_3_hw7_general experiment R2 ∅ h0 hd0 hd (need := 0)).1 i d
    ⟨hd0, le_rfl⟩
  have hEc : Continuous (fun w ↦ Real.exp (-ν * (d - w))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hTsh (R : LearningReference experiment.data.toPhysicalNoiseData.data H) :
      IntervalIntegrable (fun w ↦ R.target i (t0 + w)) MeasureTheory.volume 0 d := by
    have h := (learningReference_target_integrable R i).comp_add_left t0
    exact h.mono_set (by
      rw [uIcc_of_le hd0, uIcc_of_le (by linarith : (0:ℝ) - t0 ≤ H - t0)]
      exact Icc_subset_Icc (by linarith) (by linarith))
  have hdiff : R2.path.IccExtend H.coe_nonneg (t0 + d) (.inr (.inl i)) -
      R1.path.IccExtend H.coe_nonneg (t0 + d) (.inr (.inl i)) =
      ν * ∫ w in (0:ℝ)..d, Real.exp (-ν * (d - w)) *
        (R2.target i (t0 + w) - R1.target i (t0 + w)) := by
    rw [e1, e2]
    unfold referenceConvolution
    rw [hmatch]
    have hsplit : (∫ w in (0:ℝ)..d, Real.exp (-ν * (d - w)) *
        (R2.target i (t0 + w) - R1.target i (t0 + w))) =
        (∫ w in (0:ℝ)..d, Real.exp (-ν * (d - w)) * R2.target i (t0 + w)) -
          ∫ w in (0:ℝ)..d, Real.exp (-ν * (d - w)) * R1.target i (t0 + w) := by
      rw [← intervalIntegral.integral_sub ((hTsh R2).continuousOn_mul hEc.continuousOn)
        ((hTsh R1).continuousOn_mul hEc.continuousOn)]
      congr 1
      funext w
      ring
    rw [hsplit]
    ring
  refine ⟨hdiff, ?_, ?_⟩
  · intro hle
    have hnn : 0 ≤ ν * ∫ w in (0:ℝ)..d, Real.exp (-ν * (d - w)) *
        (R2.target i (t0 + w) - R1.target i (t0 + w)) := by
      apply mul_nonneg hνp.le
      apply intervalIntegral.integral_nonneg hd0
      intro w hw
      exact mul_nonneg (Real.exp_pos _).le (by linarith [hle w hw])
    linarith
  · intro hle
    have hnp : ν * ∫ w in (0:ℝ)..d, Real.exp (-ν * (d - w)) *
        (R2.target i (t0 + w) - R1.target i (t0 + w)) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos hνp.le
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_nonneg hd0
      intro w hw
      have := mul_nonneg (Real.exp_pos (-ν * (d - w))).le (by linarith [hle w hw] :
        0 ≤ R1.target i (t0 + w) - R2.target i (t0 + w))
      linarith
    linarith

/-- For any case of noise. At the constant case this theorem is
`result_05_26_clause_2_hw1`. -/
theorem result_05_26_clause_2_hw1_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) (i j : Fin N) :
    let d := experiment.data.toPhysicalNoiseData.data
    let m := d.gain (fun a b ↦ |assembledResidual d u s a b|)
    let E := d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l
    assembledDrift d u q s (.inl (i, j)) =
      writerForcing d.β m (d.presence (mindTrace s j)) (d.drive (u i) (q i) (mindValue s i))
          (∑ l ∈ Finset.univ.erase j, mindRelation s i l * mindActivity s l) (mindActivity s i) -
        writerLoss d.β m (d.presence (mindTrace s j)) (mindActivity s j) (mindActivity s i) *
          mindRelation s i j ∧
    0 ≤ writerLoss d.β m (d.presence (mindTrace s j)) (mindActivity s j) (mindActivity s i) ∧
    (0 < assembledDrift d u q s (.inl (i, j)) ↔
      0 < (1 - d.β) * d.presence (mindTrace s j) * E +
        d.β * mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j)) ∧
    (assembledDrift d u q s (.inl (i, j)) = 0 ↔
      (1 - d.β) * d.presence (mindTrace s j) * E +
        d.β * mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j) = 0) ∧
    (assembledDrift d u q s (.inl (i, j)) < 0 ↔
      (1 - d.β) * d.presence (mindTrace s j) * E +
        d.β * mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j) < 0) := by
  intro d m E
  have hm : 0 < m := experiment.admission.gain_positive _ (fun a b ↦ abs_nonneg _)
  have hβ0 : 0 < d.β := experiment.admission.binding_positive
  have hβ1 : d.β < 1 := experiment.admission.binding_lt_one
  have hc : 0 ≤ d.presence (mindTrace s j) := experiment.admission.presence_nonnegative _ (hs.2 j)
  have hfac : assembledDrift d u q s (.inl (i, j)) = m * ((1 - d.β) *
      d.presence (mindTrace s j) * E + d.β * mindActivity s i *
        (d.presence (mindTrace s j) - mindRelation s i j)) := by
    simp only [assembledDrift, Sum.elim_inl, E, m]
    ring
  have hsg := writer_gain_sign (factor := (1 - d.β) * d.presence (mindTrace s j) * E +
    d.β * mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j)) hm
  refine ⟨assembled_writer_forcing_loss d u q s i j, ?_, ?_, ?_, ?_⟩
  · unfold writerLoss
    exact mul_nonneg hm.le (add_nonneg (mul_nonneg (mul_nonneg (by linarith) hc) (hs.1 j))
      (mul_nonneg hβ0.le (hs.1 i)))
  · rw [hfac]; exact hsg.1
  · rw [hfac]; exact hsg.2.2
  · rw [hfac]; exact hsg.2.1

/-- For any case of noise. At the constant case this theorem is
`result_05_26_clause_2_hw2`. -/
theorem result_05_26_clause_2_hw2_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i j : Fin N)
    {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ H) :
    let d := experiment.data.toPhysicalNoiseData.data
    let x := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let m := fun s ↦ d.gain (fun a b ↦ |assembledResidual d (R.input s) (x s) a b|)
    let μ := fun s ↦ writerLoss d.β (m s) (d.presence (mindTrace (x s) j))
      (mindActivity (x s) j) (mindActivity (x s) i)
    let F := fun s ↦ writerForcing d.β (m s) (d.presence (mindTrace (x s) j))
      (d.drive (R.input s i) (R.mode s i) (mindValue (x s) i))
      (∑ l ∈ Finset.univ.erase j, mindRelation (x s) i l * mindActivity (x s) l)
      (mindActivity (x s) i)
    mindRelation (x t) i j = Real.exp (-∫ u in (0:ℝ)..t, μ u) * (mindRelation (x 0) i j +
      ∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, μ u) * F s) ∧
    (mindRelation (x 0) i j < mindRelation (x t) i j ↔
      mindRelation (x 0) i j * (Real.exp (∫ u in (0:ℝ)..t, μ u) - 1) <
        ∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, μ u) * F s) := by
  intro d x m μ F
  have hreg : PhysicalCoefficientRegularity d := experiment.data.toPhysicalNoiseData.regular
  have hxc : Continuous x := (R.path.IccExtend H.coe_nonneg).continuous
  have hxr (s : ℝ) (k : Fin N) : 0 ≤ mindTrace (x s) k := (R.physical _).2 k
  have hcj := presence_path_continuous d hreg x hxc hxr j
  have hact (k : Fin N) : Continuous (fun s ↦ mindActivity (x s) k) :=
    (continuous_apply _).comp hxc
  have hWc : Continuous (fun s ↦ mindRelation (x s) i j) := (continuous_apply _).comp hxc
  have hun : ∀ s ∈ Icc 0 t, 0 ≤ R.input s := fun s hs ↦ R.input_nonnegative s ⟨hs.1, hs.2.trans htH⟩
  have hg : Continuous (fun s ↦ (1 - d.β) * d.presence (mindTrace (x s) j) *
      mindActivity (x s) j + d.β * mindActivity (x s) i) :=
    ((continuous_const.mul hcj).mul (hact j)).add (continuous_const.mul (hact i))
  have hμ : IntervalIntegrable μ volume 0 t :=
    gain_path_integrable d hreg ht0 R.input R.input_measurable hun x hxc (fun s _ ↦ hxr s) _ hg
  have hμW : IntervalIntegrable (fun s ↦ μ s * mindRelation (x s) i j) volume 0 t := by
    have := gain_path_integrable d hreg ht0 R.input R.input_measurable hun x hxc (fun s _ ↦ hxr s)
      _ (hg.mul hWc)
    refine this.congr (fun s _ ↦ ?_)
    simp only [μ, writerLoss, m, Pi.mul_apply]
    ring
  have hD : IntervalIntegrable (fun s ↦ assembledDrift d (R.input s) (R.mode s) (x s)
      (.inl (i, j))) volume 0 t := by
    let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj (.inl (i, j))
    have h1 : IntervalIntegrable (fun s ↦ proj (learningForcing d H.coe_nonneg R.input R.mode
        R.path s)) volume 0 H := ⟨proj.integrable_comp R.integrable.1,
          proj.integrable_comp R.integrable.2⟩
    exact h1.mono_set (by
      rw [uIcc_of_le ht0, uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc le_rfl htH)
  have hDF (s : ℝ) : assembledDrift d (R.input s) (R.mode s) (x s) (.inl (i, j)) =
      F s - μ s * mindRelation (x s) i j :=
    assembled_writer_forcing_loss d (R.input s) (R.mode s) (x s) i j
  have hF : IntervalIntegrable F volume 0 t := by
    refine (hD.add hμW).congr (fun s _ ↦ ?_)
    change assembledDrift d (R.input s) (R.mode s) (x s) (.inl (i, j)) +
      μ s * mindRelation (x s) i j = F s
    rw [hDF]
    ring
  have hw : ∀ s ∈ Icc 0 t, mindRelation (x s) i j = mindRelation (x 0) i j +
      (∫ u in (0:ℝ)..s, (F u - μ u * mindRelation (x u) i j)) + (fun _ ↦ (0 : ℝ)) s := by
    intro s hs
    have := learningReference_relation R i j hs.1 (hs.2.trans htH)
    change mindRelation (x s) i j = mindRelation (x 0) i j + _ at this
    rw [this, add_zero]
    congr 1
    apply intervalIntegral.integral_congr
    intro u _
    exact hDF u
  have hlv := linear_variation ht0 (fun s ↦ mindRelation (x s) i j) (fun _ ↦ 0) μ F hμ hF hWc
    continuous_const hw
  simp only [mul_zero, sub_zero, intervalIntegral.integral_zero, add_zero] at hlv
  refine ⟨hlv, ?_⟩
  set V := ∫ u in (0:ℝ)..t, μ u
  set I := ∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, μ u) * F s
  have hE := Real.exp_pos (-V)
  have hinv : Real.exp (-V) * Real.exp V = 1 := by rw [← Real.exp_add]; simp
  have hdiff : mindRelation (x t) i j - mindRelation (x 0) i j =
      Real.exp (-V) * (I - mindRelation (x 0) i j * (Real.exp V - 1)) := by
    rw [hlv]
    linear_combination (mindRelation (x 0) i j) * hinv
  constructor
  · intro h
    have : 0 < Real.exp (-V) * (I - mindRelation (x 0) i j * (Real.exp V - 1)) := by linarith
    have := (mul_pos_iff_of_pos_left hE).mp this
    linarith
  · intro h
    have : 0 < Real.exp (-V) * (I - mindRelation (x 0) i j * (Real.exp V - 1)) :=
      mul_pos hE (by linarith)
    linarith

/-- 05.25 (2), 05.26 (HW2): on the actual run of draw z, the loss rate μ_ij=M[(1-β)c_j x_j+βx_i]
and the forcing F_ij=Mc_j[(1-β)(e_i-S_ij)+βx_i] of relation (i,j) are interval integrable on
[0,t], t≥0: the gain is bounded and measurable along the run's measurable input, the rest is
continuous, and F_ij is the drift plus μ_ijW_ij. -/
theorem actual_writer_integrable (experiment : NoiseExperiment Ω N n T Λ J 𝒩) (z : Ω) (i j : Fin N)
    {t : ℝ} (ht0 : 0 ≤ t) :
    let G := experiment.data.toPhysicalNoiseData.globalData z
    IntervalIntegrable (fun s ↦ writerLoss G.data.β (actualGain G s) (actualPresence G j s)
      (mindActivity (G.state s) j) (mindActivity (G.state s) i)) volume 0 t ∧
    IntervalIntegrable (fun s ↦ writerForcing G.data.β (actualGain G s) (actualPresence G j s)
      (G.data.drive (G.input s i) (G.pulse s i) (mindValue (G.state s) i))
      (∑ l ∈ Finset.univ.erase j, mindRelation (G.state s) i l * mindActivity (G.state s) l)
      (mindActivity (G.state s) i)) volume 0 t := by
  intro G
  set μ := fun s ↦ writerLoss G.data.β (actualGain G s) (actualPresence G j s)
    (mindActivity (G.state s) j) (mindActivity (G.state s) i) with hμdef
  set F := fun s ↦ writerForcing G.data.β (actualGain G s) (actualPresence G j s)
    (G.data.drive (G.input s i) (G.pulse s i) (mindValue (G.state s) i))
    (∑ l ∈ Finset.univ.erase j, mindRelation (G.state s) i l * mindActivity (G.state s) l)
    (mindActivity (G.state s) i) with hFdef
  have hreg : PhysicalCoefficientRegularity G.data := experiment.data.toPhysicalNoiseData.regular
  have hxc : Continuous G.state := G.state.continuous
  have hfields := physicalGlobal_coordinate_fields G
  let H : ℝ≥0 := ⟨t, ht0⟩
  let D := G.toFinite H
  set u : ℝ → Fin N → ℝ := D.world.input (D.coupledHistory false).val with hu
  have humeas : Measurable u := D.world.measurable _ (D.coupledHistory false).property
  have hueq (s : ℝ) (hs : s ∈ Icc 0 t) : G.input s = u s := physicalGlobal_input_eq G H s hs
  have hun : ∀ s ∈ Icc 0 t, 0 ≤ u s := by
    intro s hs
    have := D.world.nonnegative _ (D.coupledHistory false).property s hs
    simpa [hu, PhysicalWorld.input, max_eq_left hs.1] using this
  -- traces are nonnegative only for nonnegative times; use the Icc-clamped state
  set y : ℝ → MindState (Fin N) n T Λ := fun s ↦ G.state (max s 0) with hy
  have hyc : Continuous y := hxc.comp (continuous_id.max continuous_const)
  have hyr (s : ℝ) (k : Fin N) : 0 ≤ mindTrace (y s) k :=
    fun l ↦ (hfields.2 (max s 0) (le_max_right _ _)).2 k l
  have hyeq (s : ℝ) (hs : 0 ≤ s) : y s = G.state s := by simp [hy, max_eq_left hs]
  have hcj := presence_path_continuous G.data hreg y hyc hyr j
  have hact (k : Fin N) : Continuous (fun s ↦ mindActivity (y s) k) :=
    (continuous_apply _).comp hyc
  have hWc : Continuous (fun s ↦ mindRelation (G.state s) i j) := (continuous_apply _).comp hxc
  have hg : Continuous (fun s ↦ (1 - G.data.β) * G.data.presence (mindTrace (y s) j) *
      mindActivity (y s) j + G.data.β * mindActivity (y s) i) :=
    ((continuous_const.mul hcj).mul (hact j)).add (continuous_const.mul (hact i))
  have hbase := gain_path_integrable G.data hreg ht0 u humeas hun y hyc (fun s _ ↦ hyr s) _ hg
  have hμ : IntervalIntegrable μ volume 0 t := by
    refine hbase.congr (fun s hs ↦ ?_)
    rw [uIoc_of_le ht0] at hs
    have hs0 : 0 ≤ s := hs.1.le
    simp only [μ, writerLoss, actualGain, actualPresence, hyeq s hs0, hueq s ⟨hs0, hs.2⟩]
  have hbase2 := gain_path_integrable G.data hreg ht0 u humeas hun y hyc (fun s _ ↦ hyr s) _
    (hg.mul hWc)
  have hμW : IntervalIntegrable (fun s ↦ μ s * mindRelation (G.state s) i j) volume 0 t := by
    refine hbase2.congr (fun s hs ↦ ?_)
    rw [uIoc_of_le ht0] at hs
    have hs0 : 0 ≤ s := hs.1.le
    simp only [μ, writerLoss, actualGain, actualPresence, hyeq s hs0, hueq s ⟨hs0, hs.2⟩,
      Pi.mul_apply]
    ring
  have hD := physicalGlobal_drift_coordinate_integrable G (.inl (i, j)) le_rfl ht0
  have hDF (s : ℝ) : assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) =
      F s - μ s * mindRelation (G.state s) i j :=
    assembled_writer_forcing_loss G.data (G.input s) (G.pulse s) (G.state s) i j
  refine ⟨hμ, (hD.add hμW).congr (fun s _ ↦ ?_)⟩
  change assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) +
    μ s * mindRelation (G.state s) i j = F s
  rw [hDF]
  ring

/-- For any case of noise. At the constant case this theorem is
`result_05_26_clause_2_hw2_actual`. -/
theorem result_05_26_clause_2_hw2_actual_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (z : Ω) (i j : Fin N) {t : ℝ} (ht0 : 0 ≤ t) :
    let G := experiment.data.toPhysicalNoiseData.globalData z
    let μ := fun s ↦ writerLoss G.data.β (actualGain G s) (actualPresence G j s)
      (mindActivity (G.state s) j) (mindActivity (G.state s) i)
    let F := fun s ↦ writerForcing G.data.β (actualGain G s) (actualPresence G j s)
      (G.data.drive (G.input s i) (G.pulse s i) (mindValue (G.state s) i))
      (∑ l ∈ Finset.univ.erase j, mindRelation (G.state s) i l * mindActivity (G.state s) l)
      (mindActivity (G.state s) i)
    let ξ := fun s : ℝ ↦ G.driver s.toNNReal (.inl (i, j))
    mindRelation (G.state t) i j = Real.exp (-∫ u in (0:ℝ)..t, μ u) *
      (mindRelation (G.state 0) i j + (∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, μ u) * F s) +
        (Real.exp (∫ u in (0:ℝ)..t, μ u) * ξ t -
          ∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, μ u) * μ s * ξ s)) := by
  intro G μ F ξ
  obtain ⟨hμ, hF⟩ := actual_writer_integrable experiment z i j ht0
  have hxc : Continuous G.state := G.state.continuous
  have hWc : Continuous (fun s ↦ mindRelation (G.state s) i j) := (continuous_apply _).comp hxc
  have hDF (s : ℝ) : assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) =
      F s - μ s * mindRelation (G.state s) i j :=
    assembled_writer_forcing_loss G.data (G.input s) (G.pulse s) (G.state s) i j
  have hξc : Continuous ξ :=
    (continuous_apply _).comp (G.driver.continuous.comp continuous_real_toNNReal)
  have hw : ∀ s ∈ Icc 0 t, mindRelation (G.state s) i j = mindRelation (G.state 0) i j +
      (∫ u in (0:ℝ)..s, (F u - μ u * mindRelation (G.state u) i j)) + ξ s := by
    intro s hs
    have e := physicalGlobal_coordinate_equation G s hs.1 (.inl (i, j))
    dsimp only at e
    change G.state s (.inl (i, j)) = G.state 0 (.inl (i, j)) + _ + ξ s
    rw [e, add_zero]
    congr 2
    apply intervalIntegral.integral_congr
    intro v _
    exact hDF v
  exact linear_variation ht0 (fun s ↦ mindRelation (G.state s) i j) ξ μ F hμ hF hWc hξc hw

/-- 05.26 (HW3): a rectangular comparison activity of height xp on [a,a+ρ]. -/
def rectPulse (xp a ρ w : ℝ) : ℝ := if a ≤ w ∧ w ≤ a + ρ then xp else 0

/-- 05.26 (HW3): the D4 comparison trace of rate λ driven by a rectangular
activity from a zero trace at time 0. -/
def rectTrace (lr xp a ρ w : ℝ) : ℝ :=
  lr * ∫ v in (0:ℝ)..w, Real.exp (-lr * (w - v)) * rectPulse xp a ρ v

/-- 05.26 (HW3): after its pulse ends, a trace driven from zero by a
rectangular activity on [0,ρ] is xp(1-e^{-λρ})e^{-λ(w-ρ)}. -/
theorem rectTrace_after {lr xp ρ w : ℝ} (hρ : 0 ≤ ρ) (hw : ρ ≤ w) :
    rectTrace lr xp 0 ρ w = xp * (1 - Real.exp (-lr * ρ)) * Real.exp (-lr * (w - ρ)) := by
  unfold rectTrace
  have hEc : Continuous (fun v ↦ Real.exp (-lr * (w - v))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hint1 : IntervalIntegrable (fun v ↦ Real.exp (-lr * (w - v)) * rectPulse xp 0 ρ v)
      MeasureTheory.volume 0 ρ := by
    have h := (hEc.mul (continuous_const : Continuous (fun _ : ℝ ↦ xp))).intervalIntegrable
      (μ := MeasureTheory.volume) 0 ρ
    refine h.congr ?_
    intro v hv
    rw [uIoc_of_le hρ] at hv
    simp only [Pi.mul_apply, rectPulse, zero_add, hv.1.le, hv.2, and_self, ite_true]
  have hoff (v : ℝ) (hv : v ∈ Ioc ρ w) : rectPulse xp 0 ρ v = 0 := by
    have : ¬(0 ≤ v ∧ v ≤ ρ) := fun h ↦ by linarith [h.2, hv.1]
    simp [rectPulse, this]
  have hint2 : IntervalIntegrable (fun v ↦ Real.exp (-lr * (w - v)) * rectPulse xp 0 ρ v)
      MeasureTheory.volume ρ w := by
    refine (intervalIntegrable_const (c := (0:ℝ))).congr ?_
    intro v hv
    rw [uIoc_of_le hw] at hv
    simp only [hoff v hv, mul_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have h2 : (∫ v in ρ..w, Real.exp (-lr * (w - v)) * rectPulse xp 0 ρ v) =
      ∫ v in ρ..w, (0:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with v hv
    rw [uIoc_of_le hw] at hv
    simp only [hoff v hv, mul_zero]
  have h1 : (∫ v in (0:ℝ)..ρ, Real.exp (-lr * (w - v)) * rectPulse xp 0 ρ v) =
      ∫ v in (0:ℝ)..ρ, Real.exp (-lr * (ρ - v)) * (xp * Real.exp (-lr * (w - ρ))) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with v hv
    rw [uIoc_of_le hρ] at hv
    simp only [rectPulse, zero_add, hv.1.le, hv.2, and_self, ite_true]
    rw [mul_comm (xp) _, ← mul_assoc, ← Real.exp_add]
    ring_nf
  rw [h1, h2, intervalIntegral.integral_zero, add_zero, intervalIntegral.integral_mul_const,
    ← mul_assoc, exp_decay_integral lr 0 ρ]
  ring_nf

/-- For any case of noise. At the constant case this theorem is
`result_05_26_clause_2_hw3`. -/
theorem result_05_26_clause_2_hw3_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) (z : Ω)
    (j : Fin N) (l : Λ) {t : ℝ} (ht : 0 ≤ t) {xp γ ρ Δ M0 : ℝ} (hρ : 0 < ρ) (hρΔ : ρ ≤ Δ) :
    let G := experiment.data.toPhysicalNoiseData.globalData z
    let lr := experiment.data.data.rate l
    mindTrace (G.state t) j l = Real.exp (-lr * t) * mindTrace (G.state 0) j l +
      lr * ∫ w in (0:ℝ)..t, Real.exp (-lr * (t - w)) * mindActivity (G.state w) j ∧
    (∫ w in Δ..(Δ + ρ), γ * rectTrace lr xp 0 ρ w * rectPulse xp Δ ρ w) =
      γ * xp ^ 2 * (1 - Real.exp (-lr * ρ)) ^ 2 * Real.exp (-lr * (Δ - ρ)) / lr ∧
    (∫ w in (0:ℝ)..ρ, γ * rectTrace lr xp Δ ρ w * rectPulse xp 0 ρ w) = 0 ∧
    (0 < γ → xp ≠ 0 → 0 < M0 → 0 < M0 * experiment.data.data.β *
      (γ * xp ^ 2 * (1 - Real.exp (-lr * ρ)) ^ 2 * Real.exp (-lr * (Δ - ρ)) / lr)) := by
  intro G lr
  have hl : 0 < lr := experiment.admission.rate_positive l
  have hlr : G.data.rate l = lr := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the D4 solution on the actual run
    set r : ℝ → ℝ := fun w ↦ mindTrace (G.state w) j l with hr
    have hrc : Continuous r := (continuous_apply _).comp G.state.continuous
    have hxc : Continuous (fun w ↦ mindActivity (G.state w) j) :=
      (continuous_apply _).comp G.state.continuous
    have hφd (w : ℝ) (hw : 0 < w) : HasDerivAt (fun w ↦ Real.exp (lr * w) * r w)
        (lr * (Real.exp (lr * w) * mindActivity (G.state w) j)) w := by
      have hd := (physicalGlobal_trace_derivative G w hw.le j l).hasDerivAt (Ici_mem_nhds hw)
      have he : HasDerivAt (fun w ↦ Real.exp (lr * w)) (Real.exp (lr * w) * lr) w := by
        simpa using ((hasDerivAt_id w).const_mul lr).exp
      convert he.mul hd using 1
      rw [hlr]
      ring
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hrc).continuousOn
      (fun w hw ↦ (hφd w hw.1).hasDerivWithinAt)
      ((continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        hxc)).intervalIntegrable _ _)
    have hFTC' : (∫ w in (0:ℝ)..t, lr * (Real.exp (lr * w) * mindActivity (G.state w) j)) =
        Real.exp (lr * t) * r t - r 0 := by
      change _ = Real.exp (lr * t) * r t - Real.exp (lr * 0) * r 0 at hFTC
      rw [hFTC, mul_zero, Real.exp_zero, one_mul]
    have hconv : lr * ∫ w in (0:ℝ)..t, Real.exp (-lr * (t - w)) * mindActivity (G.state w) j =
        Real.exp (-lr * t) * ∫ w in (0:ℝ)..t, lr * (Real.exp (lr * w) *
          mindActivity (G.state w) j) := by
      rw [intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      congr 1
      funext w
      rw [show Real.exp (-lr * (t - w)) = Real.exp (-lr * t) * Real.exp (lr * w) by
        rw [← Real.exp_add]; ring_nf]
      ring
    rw [hconv, hFTC']
    have hinv : Real.exp (-lr * t) * Real.exp (lr * t) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    change r t = Real.exp (-lr * t) * r 0 + Real.exp (-lr * t) * (Real.exp (lr * t) * r t - r 0)
    linear_combination (r t) * hinv.symm
  · -- forward overlap
    have hcongr : (∫ w in Δ..(Δ + ρ), γ * rectTrace lr xp 0 ρ w * rectPulse xp Δ ρ w) =
        ∫ w in Δ..(Δ + ρ), γ * xp * (xp * (1 - Real.exp (-lr * ρ)) * Real.exp (-lr * (w - ρ))) := by
      apply intervalIntegral.integral_congr
      intro w hw
      rw [uIcc_of_le (by linarith)] at hw
      dsimp only
      rw [rectTrace_after hρ.le (show ρ ≤ w by linarith [hw.1, hρΔ])]
      simp only [rectPulse, hw.1, hw.2, and_self, ite_true]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hval : (∫ w in Δ..(Δ + ρ), xp * (1 - Real.exp (-lr * ρ)) * Real.exp (-lr * (w - ρ))) =
        xp * (1 - Real.exp (-lr * ρ)) ^ 2 * Real.exp (-lr * (Δ - ρ)) / lr := by
      rw [intervalIntegral.integral_const_mul]
      have hd (x : ℝ) : HasDerivAt (fun w ↦ -Real.exp (-lr * (w - ρ)) / lr)
          (Real.exp (-lr * (x - ρ))) x := by
        have h1 : HasDerivAt (fun w ↦ -lr * (w - ρ)) (-lr) x := by
          simpa using ((hasDerivAt_id x).sub_const ρ).const_mul (-lr)
        have := (h1.exp.neg).div_const lr
        convert this using 1
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub
          continuous_const))).intervalIntegrable _ _)]
      have e1 : Real.exp (-lr * (Δ + ρ - ρ)) = Real.exp (-lr * (Δ - ρ)) * Real.exp (-lr * ρ) := by
        rw [← Real.exp_add]; ring_nf
      rw [e1]
      field_simp
      ring
    rw [hval]
    ring
  · -- reverse overlap
    have hzero (w : ℝ) (hw : w ∈ Icc 0 ρ) : rectTrace lr xp Δ ρ w = 0 := by
      unfold rectTrace
      have hz : (∫ v in (0:ℝ)..w, Real.exp (-lr * (w - v)) * rectPulse xp Δ ρ v) =
          ∫ v in (0:ℝ)..w, (0:ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume Δ] with v hvΔ hv
        rw [uIoc_of_le hw.1] at hv
        have hn : ¬(Δ ≤ v ∧ v ≤ Δ + ρ) := by
          rintro ⟨h1, _⟩
          have : v ≤ Δ := hv.2.trans (hw.2.trans hρΔ)
          exact hvΔ (le_antisymm this h1)
        simp [rectPulse, hn]
      rw [hz, intervalIntegral.integral_zero, mul_zero]
    have hz2 : (∫ w in (0:ℝ)..ρ, γ * rectTrace lr xp Δ ρ w * rectPulse xp 0 ρ w) =
        ∫ w in (0:ℝ)..ρ, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro w hw
      rw [uIcc_of_le hρ.le] at hw
      simp only [hzero w hw, mul_zero, zero_mul]
    rw [hz2, intervalIntegral.integral_zero]
  · intro hγ0 hxp hM
    have hβ := experiment.admission.binding_positive
    have h1 : 0 < 1 - Real.exp (-lr * ρ) := by
      have := Real.exp_lt_one_iff.mpr (show -lr * ρ < 0 by nlinarith)
      linarith
    have := Real.exp_pos (-lr * (Δ - ρ))
    have hxp2 : 0 < xp ^ 2 := by positivity
    positivity

/-- For any case of noise. At the constant case this theorem is
`result_05_26_clause_2_hw4`. -/
theorem result_05_26_clause_2_hw4_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {C : Type*} [Fintype C] (presence activity : C → ℝ) (receiver input M0 : ℝ)
    (hd : 0 < experiment.data.data.β * receiver +
      (1 - experiment.data.data.β) * ∑ j, presence j * activity j) :
    let β := experiment.data.data.β
    let forcing := (1 - β) * input + β * receiver
    let decay := β * receiver + (1 - β) * ∑ j, presence j * activity j
    let z := fun t ↦ referenceActivity (M0 * decay) (forcing / decay) 0 t
    (∀ i t, HasDerivAt (fun s ↦ presence i * z s)
      (M0 * writerFactor β (presence i) receiver (input - ∑ j, presence j * z t * activity j)
        (presence i * z t)) t) ∧
    (∀ t, HasDerivAt z (M0 * (forcing - decay * z t)) t) ∧
    (∀ j d', 0 < d' → decay ≤ d' → 0 ≤ presence j * forcing →
      presence j * forcing / d' ≤ presence j * forcing / decay) := by
  intro β forcing decay z
  refine ⟨fun i t ↦ full_row_solution presence activity β receiver input M0 hd.ne' i t, ?_, ?_⟩
  · intro t
    have h := referenceActivity_solves (M0 * decay) (forcing / decay) 0 t
    have hdec : decay ≠ 0 := hd.ne'
    convert h using 1
    simp only [z]
    field_simp
  · intro j d' hd' hle hnum
    exact div_le_div_of_nonneg_left hnum hd hle

/-- 05.26 (HW10): the increasing written floor T∞-(T∞-T0)e^{-μt}. -/
def writtenFloor (T0 Tinf mu t : ℝ) : ℝ := Tinf - (Tinf - T0) * Real.exp (-mu * t)

/-- 05.26 (HW10) algebra; ORDERS O01, O02 helper for `result_05_26_clause_5_hw10_general`.
Own conditions: return and wait survival fractions gr, gw at most one (hgr,
hgw), the attended target Tatt, start x0, required level need, and a strictly
increasing floor from T0 to T∞ at rate μ>0 (hmu, hTinc). Conclusion: (i) a
constant floor T>=0 meets both the trough and the initial-wait requirement
exactly when T>=max{0, each fraction (need-Tatt·gr)/(1-gr), (need-x0·gw)/(1-gw)
whose denominator is positive}, and each fraction equal to one has its original
inequality instead (Tatt>=need, x0>=need); (ii) for T0<ϑ<T∞ the floor equals ϑ
exactly at μ⁻¹log((T∞-T0)/(T∞-ϑ)), below before and above after; (iii) a
threshold at or below T0 is met from the start; (iv) one at or above T∞ is
never met. -/
theorem floor_threshold_comparison {gr gw Tatt x0 need T0 Tinf mu : ℝ}
    (hgr : gr ≤ 1) (hgw : gw ≤ 1) (hmu : 0 < mu) (hTinc : T0 < Tinf) :
    (∀ T, 0 ≤ T → (need ≤ T + (Tatt - T) * gr ∧ need ≤ T + (x0 - T) * gw ↔
      max 0 (max (if gr < 1 then (need - Tatt * gr) / (1 - gr) else 0)
        (if gw < 1 then (need - x0 * gw) / (1 - gw) else 0)) ≤ T ∧
      (gr < 1 ∨ need ≤ Tatt) ∧ (gw < 1 ∨ need ≤ x0))) ∧
    (∀ θ, T0 < θ → θ < Tinf →
      writtenFloor T0 Tinf mu (Real.log ((Tinf - T0) / (Tinf - θ)) / mu) = θ ∧
      (∀ t, t < Real.log ((Tinf - T0) / (Tinf - θ)) / mu → writtenFloor T0 Tinf mu t < θ) ∧
      (∀ t, Real.log ((Tinf - T0) / (Tinf - θ)) / mu < t → θ < writtenFloor T0 Tinf mu t)) ∧
    (∀ θ, θ ≤ T0 → ∀ t, 0 ≤ t → θ ≤ writtenFloor T0 Tinf mu t) ∧
    (∀ θ, Tinf ≤ θ → ∀ t, writtenFloor T0 Tinf mu t < θ) := by
  have hmono : StrictMono (writtenFloor T0 Tinf mu) := by
    intro a b hab
    unfold writtenFloor
    have : Real.exp (-mu * b) < Real.exp (-mu * a) := Real.exp_lt_exp.mpr (by nlinarith)
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hT
    have key (g A : ℝ) (hg : g ≤ 1) : need ≤ T + (A - T) * g ↔
        (if g < 1 then (need - A * g) / (1 - g) else 0) ≤ T ∧ (g < 1 ∨ need ≤ A) := by
      by_cases hlt : g < 1
      · rw [ite_eq_left hlt, div_le_iff₀ (by linarith)]
        constructor
        · intro h; exact ⟨by nlinarith, Or.inl hlt⟩
        · rintro ⟨h, -⟩; nlinarith
      · have h1 : g = 1 := le_antisymm hg (not_lt.mp hlt)
        rw [ite_eq_right hlt, h1]
        constructor
        · intro h; exact ⟨hT, Or.inr (by linarith)⟩
        · rintro ⟨-, h | h⟩
          · exact absurd h (by norm_num)
          · linarith
    rw [key gr Tatt hgr, key gw x0 hgw, max_le_iff, max_le_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨hT, h1, h3⟩, h2, h4⟩
    · rintro ⟨⟨-, h1, h3⟩, h2, h4⟩; exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  · intro θ h0 h1
    set tθ := Real.log ((Tinf - T0) / (Tinf - θ)) / mu with htθ
    have hpos : 0 < (Tinf - T0) / (Tinf - θ) := div_pos (by linarith) (by linarith)
    have heq : writtenFloor T0 Tinf mu tθ = θ := by
      unfold writtenFloor
      have he : Real.exp (-mu * tθ) = (Tinf - θ) / (Tinf - T0) := by
        rw [htθ, show -mu * (Real.log ((Tinf - T0) / (Tinf - θ)) / mu) =
          -Real.log ((Tinf - T0) / (Tinf - θ)) by field_simp, Real.exp_neg,
          Real.exp_log hpos, inv_div]
      rw [he]
      have hne : Tinf - T0 ≠ 0 := (sub_pos.mpr hTinc).ne'
      field_simp
      ring
    refine ⟨heq, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [← heq]; exact hmono ht
    · rw [← heq]; exact hmono ht
  · intro θ hθ t ht
    have : writtenFloor T0 Tinf mu 0 = T0 := by simp [writtenFloor]
    have hle := hmono.monotone ht
    rw [this] at hle
    linarith
  · intro θ hθ t
    unfold writtenFloor
    have := Real.exp_pos (-mu * t)
    nlinarith

/-- For any case of noise. At the constant case this theorem is
`result_05_26_clause_5_hw10`. -/
theorem result_05_26_clause_5_hw10_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {M : ℕ} {Δ ρ Tatt x0 need T0 Tinf mu : ℝ}
    (hM : 1 ≤ M) (hΔ : 0 < Δ) (hρM : ρ ≤ M * Δ) (hmu : 0 < mu) (hTinc : T0 < Tinf) :
    let ν := experiment.data.data.activity.ν
    let γret := (Real.exp (ν * ρ) - 1) / (Real.exp (ν * (M * Δ)) - 1)
    let γwait := Real.exp (-ν * ((M : ℝ) - 1) * Δ)
    (∀ Toff, 0 ≤ Toff →
      (need ≤ periodicTrough ν ρ (M * Δ) Toff Tatt ∧ need ≤ initialWait ν Δ Toff x0 M ↔
        max 0 (max (if γret < 1 then (need - Tatt * γret) / (1 - γret) else 0)
          (if γwait < 1 then (need - x0 * γwait) / (1 - γwait) else 0)) ≤ Toff ∧
        (γret < 1 ∨ need ≤ Tatt) ∧ (γwait < 1 ∨ need ≤ x0))) ∧
    (∀ θ, T0 < θ → θ < Tinf →
      writtenFloor T0 Tinf mu (Real.log ((Tinf - T0) / (Tinf - θ)) / mu) = θ ∧
      (∀ t, t < Real.log ((Tinf - T0) / (Tinf - θ)) / mu → writtenFloor T0 Tinf mu t < θ) ∧
      (∀ t, Real.log ((Tinf - T0) / (Tinf - θ)) / mu < t → θ < writtenFloor T0 Tinf mu t)) ∧
    (∀ θ, θ ≤ T0 → ∀ t, 0 ≤ t → θ ≤ writtenFloor T0 Tinf mu t) ∧
    (∀ θ, Tinf ≤ θ → ∀ t, writtenFloor T0 Tinf mu t < θ) := by
  intro ν γret γwait
  have hν : 0 < ν := experiment.data.data.activity.ν_pos
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h3 : 0 < Real.exp (ν * (M * Δ)) - 1 := by
    have := Real.add_one_lt_exp (mul_pos hν (by positivity : (0 : ℝ) < M * Δ)).ne'
    linarith [mul_pos hν (by positivity : (0 : ℝ) < M * Δ)]
  have hgr : γret ≤ 1 := by
    have h2 : Real.exp (ν * ρ) ≤ Real.exp (ν * (M * Δ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hρM hν.le)
    exact (div_le_one h3).mpr (by linarith)
  have hgw : γwait ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ ν * ((M : ℝ) - 1) * Δ := mul_nonneg (mul_nonneg hν.le (by linarith)) hΔ.le
    linarith [show -ν * ((M : ℝ) - 1) * Δ = -(ν * ((M : ℝ) - 1) * Δ) by ring]
  have h := floor_threshold_comparison (Tatt := Tatt) (x0 := x0) (need := need) hgr hgw hmu hTinc
  refine ⟨fun Toff hT ↦ ?_, h.2⟩
  have ht : periodicTrough ν ρ (M * Δ) Toff Tatt = Toff + (Tatt - Toff) * γret := by
    simp only [periodicTrough, γret]
    ring
  have hw : initialWait ν Δ Toff x0 M = Toff + (x0 - Toff) * γwait := rfl
  rw [ht, hw]
  exact h.1 Toff hT

/-- For any case of noise. At the constant case this theorem is
`result_05_26_clause_5_hw12`. -/
theorem result_05_26_clause_5_hw12_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {z Joff0 Joff1 Jatt0 Jatt1 P0 P1 Jfree0 Jfree1 Pf0 Pf1 gr gw x0 need : ℝ}
    (hP : 0 < P0 + P1 * z) (hPf : 0 < Pf0 + Pf1 * z) (hgw : 0 ≤ gw ∧ gw < 1) :
    let g := experiment.data.data.activity.g
    let Toff := (Joff0 + Joff1 * z) / (P0 + P1 * z) - g
    let Tatt := (Jatt0 + Jatt1 * z) / (P0 + P1 * z) - g
    let share := need + g
    let θ0 := (need - gw * x0) / (1 - gw)
    (need ≤ Toff + (Tatt - Toff) * gr ↔
      ((1 - gr) * Joff1 + gr * Jatt1 - share * P1) * z ≥
        share * P0 - (1 - gr) * Joff0 - gr * Jatt0) ∧
    (need ≤ Toff + (x0 - Toff) * gw ↔ (Joff1 - (g + θ0) * P1) * z ≥ (g + θ0) * P0 - Joff0) ∧
    (need ≤ 0 + (Tatt - 0) * gr ↔
      (gr * Jatt1 - (need + gr * g) * P1) * z ≥ (need + gr * g) * P0 - gr * Jatt0) ∧
    (need ≤ (Jfree0 + Jfree1 * z) / (Pf0 + Pf1 * z) - g ↔
      (Jfree1 - share * Pf1) * z ≥ share * Pf0 - Jfree0) := by
  intro g Toff Tatt share θ0
  have hw1 : 0 < 1 - gw := by linarith
  have hPne := hP.ne'
  have hPfne := hPf.ne'
  have e1 : Toff + (Tatt - Toff) * gr =
      ((1 - gr) * (Joff0 + Joff1 * z) + gr * (Jatt0 + Jatt1 * z)) / (P0 + P1 * z) - g := by
    simp only [Toff, Tatt]
    field_simp
    ring
  have e2 : Toff + (x0 - Toff) * gw = (1 - gw) * ((Joff0 + Joff1 * z) / (P0 + P1 * z) - g) +
      gw * x0 := by
    simp only [Toff]
    ring
  have e3 : 0 + (Tatt - 0) * gr = gr * (Jatt0 + Jatt1 * z) / (P0 + P1 * z) - gr * g := by
    simp only [Tatt]
    field_simp
    ring
  have hθ0 : (1 - gw) * θ0 = need - gw * x0 := by
    simp only [θ0]
    field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]
    constructor
    · intro h
      have h' := (le_div_iff₀ hP).mp (show share ≤ ((1 - gr) * (Joff0 + Joff1 * z) +
        gr * (Jatt0 + Jatt1 * z)) / (P0 + P1 * z) by simp only [share]; linarith)
      linarith
    · intro h
      have h' : share ≤ ((1 - gr) * (Joff0 + Joff1 * z) + gr * (Jatt0 + Jatt1 * z)) /
          (P0 + P1 * z) := (le_div_iff₀ hP).mpr (by linarith)
      simp only [share] at h'
      linarith
  · rw [e2]
    constructor
    · intro h
      have h1 : θ0 ≤ (Joff0 + Joff1 * z) / (P0 + P1 * z) - g := by
        have : (1 - gw) * θ0 ≤ (1 - gw) * ((Joff0 + Joff1 * z) / (P0 + P1 * z) - g) := by
          rw [hθ0]; linarith
        exact le_of_mul_le_mul_left this hw1
      have h' := (le_div_iff₀ hP).mp
        (show g + θ0 ≤ (Joff0 + Joff1 * z) / (P0 + P1 * z) by linarith)
      linarith
    · intro h
      have h' : g + θ0 ≤ (Joff0 + Joff1 * z) / (P0 + P1 * z) :=
        (le_div_iff₀ hP).mpr (by linarith)
      have := mul_le_mul_of_nonneg_left (show θ0 ≤ (Joff0 + Joff1 * z) / (P0 + P1 * z) - g by
        linarith) hw1.le
      rw [hθ0] at this
      linarith
  · rw [e3]
    constructor
    · intro h
      have h' := (le_div_iff₀ hP).mp (show need + gr * g ≤ gr * (Jatt0 + Jatt1 * z) /
        (P0 + P1 * z) by linarith)
      linarith
    · intro h
      have h' : need + gr * g ≤ gr * (Jatt0 + Jatt1 * z) / (P0 + P1 * z) :=
        (le_div_iff₀ hP).mpr (by linarith)
      linarith
  · constructor
    · intro h
      have h' := (le_div_iff₀ hPf).mp (show share ≤ (Jfree0 + Jfree1 * z) / (Pf0 + Pf1 * z) by
        simp only [share]; linarith)
      linarith
    · intro h
      have h' : share ≤ (Jfree0 + Jfree1 * z) / (Pf0 + Pf1 * z) :=
        (le_div_iff₀ hPf).mpr (by linarith)
      simp only [share] at h'
      linarith

/-- For any case of noise. At the constant case this theorem is
`result_05_26_clause_5_hw16`. -/
theorem result_05_26_clause_5_hw16_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {Ja0 Ja1 P0 P1 θ : ℝ} (hP0 : 0 < P0) (hP1 : 0 < P0 + P1)
    (hstart : θ < Ja0 / P0 - experiment.data.data.activity.g)
    (hend : (Ja0 + Ja1) / (P0 + P1) - experiment.data.data.activity.g < θ) :
    let g := experiment.data.data.activity.g
    let Tatt := fun z ↦ (Ja0 + Ja1 * z) / (P0 + P1 * z) - g
    let zdown := ((g + θ) * P0 - Ja0) / (Ja1 - (g + θ) * P1)
    ((∀ z1 z2, 0 ≤ z1 → z1 < z2 → z2 ≤ 1 → Tatt z2 < Tatt z1) ↔ Ja1 * P0 - Ja0 * P1 < 0) ∧
    0 < zdown ∧ zdown < 1 ∧ Tatt zdown = θ ∧
    (∀ z, 0 ≤ z → z < zdown → θ < Tatt z) ∧ (∀ z, zdown < z → z ≤ 1 → Tatt z < θ) := by
  intro g Tatt zdown
  have hPz (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) : 0 < P0 + P1 * z := by
    rcases le_total 0 P1 with hp | hp
    · nlinarith
    · nlinarith
  have hdiff (z1 z2 : ℝ) (h1 : 0 ≤ z1) (h2 : z2 ≤ 1) (h12 : z1 ≤ z2) :
      Tatt z2 - Tatt z1 = (Ja1 * P0 - Ja0 * P1) * (z2 - z1) /
        ((P0 + P1 * z1) * (P0 + P1 * z2)) := by
    have ha := (hPz z1 h1 (h12.trans h2)).ne'
    have hb := (hPz z2 (h1.trans h12) h2).ne'
    simp only [Tatt]
    rw [sub_sub_sub_cancel_right, div_sub_div _ _ hb ha,
      div_eq_div_iff (mul_ne_zero hb ha) (mul_ne_zero ha hb)]
    ring
  -- the endpoint conditions force a strict decrease
  have hneg : Ja1 * P0 - Ja0 * P1 < 0 := by
    have h := hdiff 0 1 le_rfl le_rfl zero_le_one
    simp only [Tatt, mul_zero, add_zero, mul_one] at h hstart hend
    have hlt : (Ja0 + Ja1) / (P0 + P1) - g - (Ja0 / P0 - g) < 0 := by linarith
    rw [h] at hlt
    have hden : 0 < P0 * (P0 + P1) := mul_pos hP0 hP1
    rcases div_neg_iff.mp hlt with ⟨_, hb⟩ | ⟨ha, _⟩
    · linarith
    · linarith
  have hdec (z1 z2 : ℝ) (h1 : 0 ≤ z1) (h12 : z1 < z2) (h2 : z2 ≤ 1) : Tatt z2 < Tatt z1 := by
    have := hdiff z1 z2 h1 h2 h12.le
    have hden : 0 < (P0 + P1 * z1) * (P0 + P1 * z2) :=
      mul_pos (hPz z1 h1 (h12.le.trans h2)) (hPz z2 (h1.trans h12.le) h2)
    have : (Ja1 * P0 - Ja0 * P1) * (z2 - z1) / ((P0 + P1 * z1) * (P0 + P1 * z2)) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg (by linarith)) hden
    linarith
  have hT0 : Tatt 0 = Ja0 / P0 - g := by simp [Tatt]
  have hT1 : Tatt 1 = (Ja0 + Ja1) / (P0 + P1) - g := by simp [Tatt]
  -- the crossing value by the intermediate value theorem and uniqueness
  have hcont : ContinuousOn Tatt (Icc 0 1) := by
    apply ContinuousOn.sub _ continuousOn_const
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro z hz
    exact (hPz z hz.1 hz.2).ne'
  obtain ⟨zc, hzc, hTzc⟩ := intermediate_value_Icc' zero_le_one hcont
    (show θ ∈ Icc (Tatt 1) (Tatt 0) from ⟨by rw [hT1]; linarith, by rw [hT0]; linarith⟩)
  have hzc0 : 0 < zc := by
    rcases eq_or_lt_of_le hzc.1 with h | h
    · rw [← h, hT0] at hTzc; linarith
    · exact h
  have hzc1 : zc < 1 := by
    rcases eq_or_lt_of_le hzc.2 with h | h
    · rw [h, hT1] at hTzc; linarith
    · exact h
  have hzd : zdown = zc := by
    have hP := hPz zc hzc.1 hzc.2
    have h' : (Ja0 + Ja1 * zc) / (P0 + P1 * zc) = θ + g := by
      simp only [Tatt] at hTzc; linarith
    rw [div_eq_iff hP.ne'] at h'
    have hden : Ja1 - (g + θ) * P1 ≠ 0 := by
      intro h0
      have : Ja0 = (g + θ) * P0 := by nlinarith
      have hst : θ < Ja0 / P0 - g := hstart
      rw [this, mul_div_assoc, div_self hP0.ne', mul_one] at hst
      linarith
    simp only [zdown]
    rw [div_eq_iff hden]
    nlinarith
  rw [hzd]
  refine ⟨⟨fun _ ↦ hneg, fun _ ↦ hdec⟩, hzc0, hzc1, hTzc, fun z hz hlt ↦ ?_, fun z hlt hz ↦ ?_⟩
  · rw [← hTzc]; exact hdec z zc hz hlt hzc.2
  · rw [← hTzc]; exact hdec zc z hzc.1 hlt hz

/-- For any case of noise. At the constant case this theorem is
`result_05_26_clause_5_hw17`. -/
theorem result_05_26_clause_5_hw17_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N)
    {t1 p Hn ρ Toff Tatt Xp need : ℝ} (K : ℕ) (hp1 : t1 ≤ p) (hp2 : p ≤ t1 + Hn) (hp0 : 0 ≤ p)
    (hHn : 0 < Hn) (hρ : 0 ≤ ρ) (hρH : ρ ≤ Hn) (hK : p + K * Hn ≤ H)
    (hvisit : ∀ k : ℕ, k < K → ∀ s ∈ Ioc (p + k * Hn) (p + k * Hn + ρ), R.target i s ≤ Tatt)
    (hoff : ∀ k : ℕ, k < K → ∀ s ∈ Ioc (p + k * Hn + ρ) (p + (k + 1) * Hn), R.target i s ≤ Toff)
    (hstart : R.path.IccExtend H.coe_nonneg p (.inr (.inl i)) ≤ Xp) :
    let ν := experiment.data.data.activity.ν
    let trough := periodicTrough ν ρ Hn Toff Tatt
    (∀ k : ℕ, k ≤ K → R.path.IccExtend H.coe_nonneg (p + k * Hn) (.inr (.inl i)) ≤
      trough + (Xp - trough) * Real.exp (-ν * (k * Hn))) ∧
    (trough < need → need ≤ Xp →
      trough + (Xp - trough) * Real.exp (-ν * ((1 + ⌊Real.log ((Xp - trough) / (need - trough)) /
        (ν * Hn)⌋₊ : ℕ) * Hn)) < need ∧
      ((1 + ⌊Real.log ((Xp - trough) / (need - trough)) / (ν * Hn)⌋₊ : ℕ) ≤ K →
        R.path.IccExtend H.coe_nonneg (p + ((1 + ⌊Real.log ((Xp - trough) / (need - trough)) /
          (ν * Hn)⌋₊ : ℕ) : ℝ) * Hn) (.inr (.inl i)) < need ∧
        p + ((1 + ⌊Real.log ((Xp - trough) / (need - trough)) / (ν * Hn)⌋₊ : ℕ) : ℝ) * Hn ≤
          t1 + (1 + ((1 + ⌊Real.log ((Xp - trough) / (need - trough)) / (ν * Hn)⌋₊ : ℕ) : ℝ)) *
            Hn)) := by
  intro ν trough
  have hν : 0 < ν := experiment.data.data.activity.ν_pos
  have hνeq : experiment.data.toPhysicalNoiseData.data.activity.ν = ν := rfl
  set x : ℝ → ℝ := fun s ↦ R.path.IccExtend H.coe_nonneg s (.inr (.inl i)) with hx
  have hmonoRef (c a b u : ℝ) (hu : 0 ≤ u) (hab : a ≤ b) :
      referenceActivity ν c a u ≤ referenceActivity ν c b u := by
    unfold referenceActivity
    have := Real.exp_pos (-ν * u)
    nlinarith
  have hround (k : ℕ) (hk : k < K) :
      x (p + (k + 1 : ℕ) * Hn) ≤ trough + (x (p + k * Hn) - trough) / Real.exp (ν * Hn) := by
    have hk' : ((k : ℝ) + 1) * Hn ≤ K * Hn := by
      have : (k : ℝ) + 1 ≤ K := by exact_mod_cast hk
      nlinarith
    have ha0 : 0 ≤ p + k * Hn := by positivity
    have hvis := (learningReference_activity_bounds R i ha0 (by linarith : p + k * Hn ≤
      p + k * Hn + ρ) (by nlinarith)).2 (fun s hs ↦ hvisit k hk s hs)
    have hgap := (learningReference_activity_bounds R i (by linarith : 0 ≤ p + k * Hn + ρ)
      (by nlinarith : p + k * Hn + ρ ≤ p + (k + 1) * Hn) (by nlinarith)).2
      (fun s hs ↦ hoff k hk s hs)
    rw [hνeq] at hvis hgap
    have e1 : p + k * Hn + ρ - (p + k * Hn) = ρ := by ring
    rw [e1] at hvis
    have hgap' : x (p + (k + 1 : ℕ) * Hn) ≤ referenceActivity ν Toff
        (x (p + k * Hn + ρ)) (Hn - ρ) := by
      have := hgap
      push_cast at this ⊢
      rw [show p + ((k : ℝ) + 1) * Hn - (p + k * Hn + ρ) = Hn - ρ by ring] at this
      exact this
    calc x (p + (k + 1 : ℕ) * Hn) ≤ referenceActivity ν Toff (x (p + k * Hn + ρ)) (Hn - ρ) :=
          hgap'
      _ ≤ referenceActivity ν Toff (referenceActivity ν Tatt (x (p + k * Hn)) ρ) (Hn - ρ) :=
          hmonoRef _ _ _ _ (by linarith) hvis
      _ = trough + (x (p + k * Hn) - trough) / Real.exp (ν * Hn) :=
          return_about_trough hν hHn ρ Toff Tatt (x (p + k * Hn))
  have hbound : ∀ k : ℕ, k ≤ K → x (p + k * Hn) ≤ trough + (Xp - trough) *
      Real.exp (-ν * (k * Hn)) := by
    intro k
    induction k with
    | zero => intro _; simp only [Nat.cast_zero, zero_mul, add_zero, mul_zero, Real.exp_zero,
        mul_one]; linarith
    | succ k ih =>
      intro hk
      have hk' : k < K := by omega
      have h1 := hround k hk'
      have h2 := ih hk'.le
      have hE := Real.exp_pos (ν * Hn)
      have hsplit : Real.exp (-ν * (((k + 1 : ℕ) : ℝ) * Hn)) =
          Real.exp (-ν * (k * Hn)) / Real.exp (ν * Hn) := by
        rw [eq_div_iff hE.ne', ← Real.exp_add]
        push_cast
        ring_nf
      rw [hsplit]
      calc x (p + (k + 1 : ℕ) * Hn) ≤ trough + (x (p + k * Hn) - trough) / Real.exp (ν * Hn) :=
            h1
        _ ≤ trough + ((Xp - trough) * Real.exp (-ν * (k * Hn))) / Real.exp (ν * Hn) := by
            gcongr
            linarith
        _ = _ := by ring
  refine ⟨hbound, fun hlow hhigh ↦ ?_⟩
  set L := Real.log ((Xp - trough) / (need - trough)) with hL
  set Nl : ℕ := 1 + ⌊L / (ν * Hn)⌋₊ with hNl
  have hgap : 0 < need - trough := by linarith
  have hXg : 0 < Xp - trough := by linarith
  have hL0 : 0 ≤ L := Real.log_nonneg ((one_le_div hgap).mpr (by linarith))
  have hNlgt : L / (ν * Hn) < Nl := by
    have := Nat.lt_floor_add_one (L / (ν * Hn))
    simp only [hNl]
    push_cast
    linarith
  have hmain : trough + (Xp - trough) * Real.exp (-ν * (Nl * Hn)) < need := by
    have h1 : L < ν * Hn * Nl := by
      have := (div_lt_iff₀ (mul_pos hν hHn)).mp hNlgt
      linarith
    have h2 : Real.exp (-ν * (Nl * Hn)) < (need - trough) / (Xp - trough) := by
      have : Real.exp (-ν * (Nl * Hn)) < Real.exp (-L) := Real.exp_lt_exp.mpr (by nlinarith)
      rw [hL, Real.exp_neg, Real.exp_log (div_pos hXg hgap), inv_div] at this
      exact this
    have := mul_lt_mul_of_pos_left h2 hXg
    rw [mul_div_cancel₀ _ hXg.ne'] at this
    linarith
  refine ⟨hmain, fun hNK ↦ ⟨lt_of_le_of_lt (hbound Nl hNK) hmain, ?_⟩⟩
  nlinarith

/-- For any case of noise. At the constant case this theorem is
`result_05_26_clause_5_hw17_off`. -/
theorem result_05_26_clause_5_hw17_off_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N)
    {a D need : ℝ} (ha : 0 ≤ a) (hD : a + D ≤ H)
    (hzero : ∀ s ∈ Ioc a (a + D), R.target i s = 0) (hneed : 0 < need)
    (habove : need < R.path.IccExtend H.coe_nonneg a (.inr (.inl i)))
    (hcross : Real.log (R.path.IccExtend H.coe_nonneg a (.inr (.inl i)) / need) /
      experiment.data.data.activity.ν ≤ D) :
    let ν := experiment.data.data.activity.ν
    let xa := R.path.IccExtend H.coe_nonneg a (.inr (.inl i))
    let dstar := Real.log (xa / need) / ν
    R.path.IccExtend H.coe_nonneg (a + dstar) (.inr (.inl i)) = need ∧
    (∀ d, 0 ≤ d → d < dstar → need < R.path.IccExtend H.coe_nonneg (a + d) (.inr (.inl i))) ∧
    (∀ d, dstar < d → d ≤ D → R.path.IccExtend H.coe_nonneg (a + d) (.inr (.inl i)) < need) := by
  intro ν xa dstar
  have hν : 0 < ν := experiment.data.data.activity.ν_pos
  have hνeq : experiment.data.toPhysicalNoiseData.data.activity.ν = ν := rfl
  have hxa : 0 < xa := hneed.trans habove
  have hds0 : 0 ≤ dstar := div_nonneg (Real.log_nonneg ((one_le_div hneed).mpr habove.le)) hν.le
  have hval (d : ℝ) (hd0 : 0 ≤ d) (hdD : d ≤ D) :
      R.path.IccExtend H.coe_nonneg (a + d) (.inr (.inl i)) = xa * Real.exp (-ν * d) := by
    rw [learningReference_activity_const R i ha (by linarith) (by linarith) (c := 0)
      (fun s hs ↦ hzero s ⟨hs.1, hs.2.trans (by linarith)⟩), hνeq]
    simp only [referenceActivity, zero_add, sub_zero, add_sub_cancel_left]
    rfl
  have hexp : Real.exp (-ν * dstar) = need / xa := by
    rw [show -ν * dstar = -Real.log (xa / need) by simp only [dstar]; field_simp, Real.exp_neg,
      Real.exp_log (div_pos hxa hneed), inv_div]
  refine ⟨?_, fun d hd0 hd ↦ ?_, fun d hd hdD ↦ ?_⟩
  · rw [hval dstar hds0 hcross, hexp]
    field_simp
  · rw [hval d hd0 (hd.le.trans hcross)]
    have : need / xa < Real.exp (-ν * d) := by
      rw [← hexp]; exact Real.exp_lt_exp.mpr (by nlinarith)
    rw [div_lt_iff₀ hxa] at this
    linarith
  · rw [hval d (hds0.trans hd.le) hdD]
    have : Real.exp (-ν * d) < need / xa := by
      rw [← hexp]; exact Real.exp_lt_exp.mpr (by nlinarith)
    rw [lt_div_iff₀ hxa] at this
    linarith

/-- 05.15: one object's balanced-return reference lower bound. With the first
visit at phase φ<=(M-1)Δ, visits of length ρ every MΔ>=ρ, a target at least B
during visits (and nonnegative always), and a start of at least xe, the
reference activity stays at least min(initial wait, periodic trough) at every
time up to the horizon end Hh. -/
theorem balanced_return_lower {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (i : Fin N) {Δ ρ B xe φ Hh : ℝ} {M : ℕ}
    (hM : 0 < M) (hΔ : 0 < Δ) (hρ : 0 ≤ ρ) (hρM : ρ ≤ M * Δ) (hB : 0 ≤ B)
    (hφ0 : 0 ≤ φ) (hφ : φ ≤ ((M : ℝ) - 1) * Δ) (hHh : Hh ≤ H) (hxe : 0 ≤ xe)
    (hstart : xe ≤ R.path.IccExtend H.coe_nonneg 0 (.inr (.inl i)))
    (hvisit : ∀ k : ℕ, ∀ s ∈ Ioc (φ + k * (M * Δ)) (φ + k * (M * Δ) + ρ), s ≤ Hh →
      B ≤ R.target i s) :
    ∀ t ∈ Icc 0 Hh, min (initialWait d.activity.ν Δ 0 xe M)
      (periodicTrough d.activity.ν ρ (M * Δ) 0 B) ≤
        R.path.IccExtend H.coe_nonneg t (.inr (.inl i)) := by
  set ν := d.activity.ν with hνdef
  have hν : 0 < ν := d.activity.ν_pos
  set P := (M : ℝ) * Δ with hP
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hPpos : 0 < P := by positivity
  set x : ℝ → ℝ := fun s ↦ R.path.IccExtend H.coe_nonneg s (.inr (.inl i)) with hx
  set w := initialWait ν Δ 0 xe M with hw
  set tr := periodicTrough ν ρ P 0 B with htr
  set m := min w tr with hm
  have htrB : tr ≤ B := by
    simp only [htr, periodicTrough, zero_add, sub_zero]
    have h1 : Real.exp (ν * ρ) - 1 ≤ Real.exp (ν * P) - 1 := by
      have := Real.exp_le_exp.mpr (show ν * ρ ≤ ν * P by nlinarith)
      linarith
    have h2 : 0 < Real.exp (ν * P) - 1 := by
      have := Real.one_lt_exp_iff.mpr (mul_pos hν hPpos); linarith
    have h3 : 0 ≤ Real.exp (ν * ρ) - 1 := by
      have := Real.one_le_exp_iff.mpr (mul_nonneg hν.le hρ); linarith
    rw [mul_div_assoc]
    have : (Real.exp (ν * ρ) - 1) / (Real.exp (ν * P) - 1) ≤ 1 := (div_le_one h2).mpr h1
    nlinarith [div_nonneg h3 h2.le]
  have htr0 : 0 ≤ tr := by
    simp only [htr, periodicTrough, zero_add, sub_zero]
    apply div_nonneg (mul_nonneg hB _)
    · have := Real.one_lt_exp_iff.mpr (mul_pos hν hPpos); linarith
    · have := Real.one_le_exp_iff.mpr (mul_nonneg hν.le hρ); linarith
  have hmtr : m ≤ tr := min_le_right _ _
  have hmB : m ≤ B := hmtr.trans htrB
  have hcoef : ν = d.activity.ν := rfl
  have hT0 (s : ℝ) : 0 ≤ R.target i s := (assembledTarget_bounds d _ _ _ i).1
  -- lower bound from a zero target bound on an interval
  have hzeroLow (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) :
      x a * Real.exp (-ν * (b - a)) ≤ x b := by
    have := (learningReference_activity_bounds R i ha hab hb (c := 0)).1 (fun s _ ↦ hT0 s)
    simp only [referenceActivity, zero_add, sub_zero] at this
    exact this
  have hBLow (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H)
      (hT : ∀ s ∈ Ioc a b, B ≤ R.target i s) :
      referenceActivity ν B (x a) (b - a) ≤ x b :=
    (learningReference_activity_bounds R i ha hab hb).1 hT
  have hrefmin (y τ : ℝ) (hτ : 0 ≤ τ) : min y B ≤ referenceActivity ν B y τ := by
    unfold referenceActivity
    have he1 : Real.exp (-ν * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have he0 := Real.exp_pos (-ν * τ)
    rcases le_total y B with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  have hw0 : 0 ≤ w := by
    simp only [hw, initialWait, sub_zero, zero_add]
    exact mul_nonneg hxe (Real.exp_pos _).le
  have hm0 : 0 ≤ m := le_min hw0 htr0
  -- one round from a previsit time a with m ≤ x a
  have hstep (a : ℝ) (k : ℕ) (hak : a = φ + k * P) (ha0 : 0 ≤ a) (haH : a ≤ Hh) (hma : m ≤ x a) :
      ∀ t ∈ Icc a (min (a + P) Hh), m ≤ x t := by
    intro t ht
    have htH : t ≤ Hh := ht.2.trans (min_le_right _ _)
    have htP : t ≤ a + P := ht.2.trans (min_le_left _ _)
    by_cases hcase : t ≤ a + ρ
    · have hT : ∀ s ∈ Ioc a t, B ≤ R.target i s := by
        intro s hs
        have hs' : s ∈ Ioc (φ + k * P) (φ + k * P + ρ) := by
          rw [← hak]; exact ⟨hs.1, hs.2.trans hcase⟩
        exact hvisit k s hs' (hs.2.trans htH)
      have h1 := hBLow a t ha0 ht.1 (htH.trans hHh) hT
      have h2 := hrefmin (x a) (t - a) (by linarith [ht.1])
      exact le_trans (le_min hma hmB) (h2.trans h1)
    · rw [not_le] at hcase
      have hρH : a + ρ ≤ H := by linarith
      have hT : ∀ s ∈ Ioc a (a + ρ), B ≤ R.target i s := by
        intro s hs
        have hs' : s ∈ Ioc (φ + k * P) (φ + k * P + ρ) := by rw [← hak]; exact hs
        exact hvisit k s hs' (by linarith [hs.2])
      have h1 := hBLow a (a + ρ) ha0 (by linarith) hρH hT
      rw [show a + ρ - a = ρ by ring] at h1
      have hmono : referenceActivity ν B m ρ ≤ referenceActivity ν B (x a) ρ := by
        unfold referenceActivity
        have := Real.exp_pos (-ν * ρ)
        nlinarith
      have hr0 : 0 ≤ referenceActivity ν B m ρ := le_trans (le_min hm0 (hm0.trans hmB))
        (hrefmin m ρ hρ)
      have h2 := hzeroLow (a + ρ) t (by linarith) hcase.le (htH.trans hHh)
      have hexp : Real.exp (-ν * (P - ρ)) ≤ Real.exp (-ν * (t - (a + ρ))) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hret := return_about_trough hν hPpos ρ 0 B m
      have hret' : referenceActivity ν 0 (referenceActivity ν B m ρ) (P - ρ) =
          referenceActivity ν B m ρ * Real.exp (-ν * (P - ρ)) := by
        simp [referenceActivity]
      have hE : 1 ≤ Real.exp (ν * P) := Real.one_le_exp_iff.mpr (by positivity)
      have hfinal : m ≤ tr + (m - tr) / Real.exp (ν * P) := by
        have hE0 : 0 < Real.exp (ν * P) := Real.exp_pos _
        have : m - tr ≤ (m - tr) / Real.exp (ν * P) := by
          rw [le_div_iff₀ hE0]
          nlinarith
        linarith
      calc m ≤ tr + (m - tr) / Real.exp (ν * P) := hfinal
        _ = referenceActivity ν B m ρ * Real.exp (-ν * (P - ρ)) := by
            rw [← hret', hret]
        _ ≤ x (a + ρ) * Real.exp (-ν * (t - (a + ρ))) := by
            apply mul_le_mul (hmono.trans h1) hexp (Real.exp_pos _).le
            exact hr0.trans (hmono.trans h1)
        _ ≤ x t := h2
  have hround : ∀ k : ℕ, φ + k * P ≤ Hh → m ≤ x (φ + k * P) ∧
      ∀ t ∈ Icc (φ + k * P) (min (φ + k * P + P) Hh), m ≤ x t := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [Nat.cast_zero, zero_mul, add_zero] at hk ⊢
      have h1 := hzeroLow 0 φ le_rfl hφ0 (hk.trans hHh)
      have hwle : w ≤ xe * Real.exp (-ν * φ) := by
        simp only [hw, initialWait, sub_zero, zero_add]
        apply mul_le_mul_of_nonneg_left _ hxe
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hx0 : xe * Real.exp (-ν * φ) ≤ x φ := by
        calc xe * Real.exp (-ν * φ) ≤ x 0 * Real.exp (-ν * (φ - 0)) := by
              rw [sub_zero]; exact mul_le_mul_of_nonneg_right hstart (Real.exp_pos _).le
          _ ≤ x φ := h1
      have hfirst : m ≤ x φ := (min_le_left _ _).trans (hwle.trans hx0)
      exact ⟨hfirst, hstep φ 0 (by simp) hφ0 hk hfirst⟩
    | succ k ih =>
      intro hk
      have hk' : φ + k * P ≤ Hh := by push_cast at hk; nlinarith
      obtain ⟨_, hrange⟩ := ih hk'
      have hnext : m ≤ x (φ + ((k + 1 : ℕ) : ℝ) * P) := by
        apply hrange
        push_cast
        constructor
        · nlinarith
        · exact le_min (by ring_nf; linarith) (by push_cast at hk; linarith)
      refine ⟨hnext, ?_⟩
      exact hstep _ (k + 1) rfl (by positivity) hk hnext
  intro t ht
  by_cases hcase : t ≤ φ
  · have h1 := hzeroLow 0 t le_rfl ht.1 (ht.2.trans hHh)
    have hwle : w ≤ xe * Real.exp (-ν * t) := by
      simp only [hw, initialWait, sub_zero, zero_add]
      apply mul_le_mul_of_nonneg_left _ hxe
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hx0 : xe * Real.exp (-ν * t) ≤ x t := by
      calc xe * Real.exp (-ν * t) ≤ x 0 * Real.exp (-ν * (t - 0)) := by
            rw [sub_zero]; exact mul_le_mul_of_nonneg_right hstart (Real.exp_pos _).le
        _ ≤ x t := h1
    exact (min_le_left _ _).trans (hwle.trans hx0)
  · rw [not_le] at hcase
    set k := ⌊(t - φ) / P⌋₊ with hk
    have hkle : (k : ℝ) ≤ (t - φ) / P := Nat.floor_le (div_nonneg (by linarith) hPpos.le)
    have hklt : (t - φ) / P < k + 1 := Nat.lt_floor_add_one _
    have ha : φ + k * P ≤ t := by
      have := (le_div_iff₀ hPpos).mp hkle
      linarith
    have hb : t < φ + k * P + P := by
      have := (div_lt_iff₀ hPpos).mp hklt
      linarith
    exact (hround k (ha.trans ht.2)).2 t ⟨ha, le_min hb.le ht.2⟩

/-- For any case of noise. At the constant case this theorem is
`result_05_15_clause_3`. -/
theorem result_05_15_clause_3_general (C : NoiseLearning Ω N n T Λ J 𝒩) {M : ℕ}
    (objects : Fin M → Fin N)
    {Δ ρ B xe need Hh : ℝ} (hM : 0 < M) (hΔ : 0 < Δ) (hρ : 0 < ρ) (hρM : ρ ≤ M * Δ) (hB : 0 ≤ B)
    (hHhH : Hh ≤ C.horizon) (hneed : 0 < need + C.run.control.error)
    (hencode : need + C.run.control.error ≤ xe)
    (hcount : M ≤ zeroFloorCount C.experiment.data.data.activity.ν ρ Δ B xe
      (need + C.run.control.error))
    (hstart : ∀ z q, xe ≤ (C.reference z).path.IccExtend C.horizon.coe_nonneg 0
      (.inr (.inl (objects q))))
    (hvisit : ∀ z (q : Fin M) (k : ℕ), ∀ s ∈ Ioc ((q : ℝ) * Δ + k * (M * Δ))
      ((q : ℝ) * Δ + k * (M * Δ) + ρ), s ≤ Hh → B ≤ (C.reference z).target (objects q) s) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∀ q, ∀ t ∈ Icc 0 Hh,
      need ≤ C.run.coordinate z (.inr (.inl (objects q))) t} := by
  set ν := C.experiment.data.data.activity.ν with hνdef
  have hν : 0 < ν := C.experiment.data.data.activity.ν_pos
  have hconds := (supportedCount_iff hν hρ hΔ hM hneed hB hencode).mp
    (by rw [supportedCount_zero]; exact hcount)
  refine (learningRun_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz q t ht
  have hq : (q : ℝ) ≤ (M : ℝ) - 1 := by
    have := q.isLt
    have : (q : ℝ) + 1 ≤ M := by exact_mod_cast this
    linarith
  have hlow := balanced_return_lower (C.reference z) (objects q) hM hΔ hρ.le hρM hB
    (by positivity) (mul_le_mul_of_nonneg_right hq hΔ.le) hHhH (hneed.le.trans hencode)
    (hstart z q) (hvisit z q) t ht
  have hm : need + C.run.control.error ≤ min (initialWait ν Δ 0 xe M)
      (periodicTrough ν ρ (M * Δ) 0 B) := le_min hconds.2 hconds.1
  have hd := (abs_le.mp (learningRun_coordinate_distance C.run z hz (.inr (.inl (objects q))) t
    ⟨ht.1, ht.2.trans hHhH⟩)).1
  change need + C.run.control.error ≤ min (initialWait ν Δ 0 xe M)
    (periodicTrough ν ρ (M * Δ) 0 B) at hm
  have hlow' : min (initialWait ν Δ 0 xe M) (periodicTrough ν ρ (M * Δ) 0 B) ≤
      C.run.refCoordinate z (.inr (.inl (objects q))) t := hlow
  linarith

end
end MindFormal
