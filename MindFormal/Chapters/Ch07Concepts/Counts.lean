import Mathlib
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
Chapter 7's (Concepts) integer counts: the strictly rounded first count of a saturating margin
(10.10 (CC1.13), 10.17 (CC9.11)), the least number of feature changes (10.11 (CC2.4)), the first
rejected block (10.15 (CC6.4)), the ceiling counts of a link level (10.16 (C2), 10.18
(AB1.6)–(AB1.7)), the evidence count (10.17 (CC9.9)) and the prefix-sum enclosure of a first
passing count (10.17 (CC9.14)). Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Finset
open scoped BigOperators

/-- A positive x is exceeded by nℓ exactly from the strictly rounded count ⌊x/ℓ⌋+1. -/
theorem lt_mul_iff_floor_succ_le {x ℓ : ℝ} (hx : 0 ≤ x) (hℓ : 0 < ℓ) (n : ℕ) :
    x < n * ℓ ↔ ⌊x / ℓ⌋₊ + 1 ≤ n := by
  rw [← Nat.lt_iff_add_one_le, Nat.floor_lt (div_nonneg hx hℓ.le), div_lt_iff₀ hℓ]

/-- (CC1.13), (CC9.11): the first count n with 𝒢(1−e^{−Ωnℓ})>𝒟. With 0 ≤ 𝒟 < 𝒢 it is exactly
1+⌊log(𝒢/(𝒢−𝒟))/(Ωℓ)⌋; with 𝒢 ≤ 𝒟 no count passes; with 𝒟<0 the count is zero. -/
theorem saturating_count {G D Ω ℓ : ℝ} (hΩ : 0 < Ω) (hℓ : 0 < ℓ) :
    (0 ≤ D → D < G → ∀ n : ℕ,
      (D < G * (1 - Real.exp (-(Ω * n * ℓ))) ↔
        ⌊Real.log (G / (G - D)) / (Ω * ℓ)⌋₊ + 1 ≤ n)) ∧
    (0 ≤ D → G ≤ D → ∀ n : ℕ, ¬ D < G * (1 - Real.exp (-(Ω * n * ℓ)))) ∧
    (D < 0 → D < G * (1 - Real.exp (-(Ω * (0 : ℕ) * ℓ)))) := by
  have he : ∀ n : ℕ, 0 < Real.exp (-(Ω * n * ℓ)) ∧ Real.exp (-(Ω * n * ℓ)) ≤ 1 := fun n ↦
    ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by
      have : 0 ≤ Ω * n * ℓ := by positivity
      linarith)⟩
  refine ⟨fun hD hGD n ↦ ?_, fun hD hGD n h ↦ ?_, fun hD ↦ by simpa using hD⟩
  · have hG : 0 < G := by linarith
    have hGD' : 0 < G - D := by linarith
    have hL : 0 ≤ Real.log (G / (G - D)) :=
      Real.log_nonneg ((one_le_div hGD').2 (by linarith))
    rw [← lt_mul_iff_floor_succ_le hL (mul_pos hΩ hℓ) n]
    have h1 : D < G * (1 - Real.exp (-(Ω * n * ℓ))) ↔
        Real.exp (-(Ω * n * ℓ)) < (G - D) / G := by
      rw [lt_div_iff₀ hG]; constructor <;> intro h <;> nlinarith
    rw [h1, ← Real.lt_log_iff_exp_lt (div_pos hGD' hG), Real.log_div hGD'.ne' hG.ne',
      Real.log_div hG.ne' hGD'.ne']
    constructor <;> intro h <;> nlinarith
  · obtain ⟨h0, h1⟩ := he n
    rcases le_or_gt G 0 with hG | hG
    · nlinarith
    · nlinarith

/-- (CC2.4): with equal positive net gains 𝒢 and a deficit 𝒟 ≥ 0, m changes clear the target exactly
when m ≥ 1+⌊𝒟/𝒢⌋. -/
theorem equal_gain_count {G D : ℝ} (hG : 0 < G) (hD : 0 ≤ D) (m : ℕ) :
    D < m * G ↔ ⌊D / G⌋₊ + 1 ≤ m :=
  lt_mul_iff_floor_succ_le hD hG m

/-- (CC2.4): with gains sorted in decreasing order, every set of m changes sums to at most the m
largest gains; so the least clearing count over sets of changes is the least prefix length. -/
theorem subset_sum_le_prefix {K : ℕ} (g : Fin K → ℝ) (hg : Antitone g) (S : Finset (Fin K)) :
    ∑ j ∈ S, g j ≤ ∑ j ∈ univ.filter (fun j : Fin K ↦ (j : ℕ) < S.card), g j := by
  set m := S.card
  set e := S.orderEmbOfFin rfl
  have hS : ∑ j ∈ S, g j = ∑ i : Fin m, g (e i) := by
    have hmap : (univ : Finset (Fin m)).map e.toEmbedding = S := by
      ext j
      simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨i, rfl⟩; exact S.orderEmbOfFin_mem rfl i
      · intro hj
        have : j ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hj
        obtain ⟨i, hi⟩ := this
        exact ⟨i, hi⟩
    calc ∑ j ∈ S, g j = ∑ j ∈ univ.map e.toEmbedding, g j := by rw [hmap]
      _ = ∑ i : Fin m, g (e i) := by rw [Finset.sum_map]; rfl
  have hle : m ≤ K := by
    simpa using S.card_le_univ
  have hP : ∑ j ∈ univ.filter (fun j : Fin K ↦ (j : ℕ) < m), g j =
      ∑ i : Fin m, g (Fin.castLE hle i) := by
    have hmap : (univ : Finset (Fin m)).map (Fin.castLEEmb hle) =
        univ.filter (fun j : Fin K ↦ (j : ℕ) < m) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      constructor
      · rintro ⟨i, rfl⟩; simp
      · intro hj; exact ⟨⟨j, hj⟩, Fin.ext rfl⟩
    rw [← hmap, Finset.sum_map]
    rfl
  rw [hS, hP]
  refine Finset.sum_le_sum fun i _ ↦ hg ?_
  have hmono : StrictMono (fun i : Fin m ↦ ((e i : Fin K) : ℕ)) :=
    fun a b hab ↦ by simpa using e.strictMono hab
  have : ∀ k (hk : k < m), k ≤ ((e ⟨k, hk⟩ : Fin K) : ℕ) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hmono (show (⟨k, by omega⟩ : Fin m) < ⟨k + 1, hk⟩ from by simp [Fin.lt_def])
      simp only at h2
      omega
  change (i : ℕ) ≤ ((e i : Fin K) : ℕ)
  exact this i i.isLt

/-- (CC2.4): with decreasing gains, some set of m changes clears 𝒟 exactly when the m largest do. -/
theorem sorted_count_iff {K : ℕ} (g : Fin K → ℝ) (hg : Antitone g) (D : ℝ) {m : ℕ} (hm : m ≤ K) :
    (∃ S : Finset (Fin K), S.card = m ∧ D < ∑ j ∈ S, g j) ↔
      D < ∑ j ∈ univ.filter (fun j : Fin K ↦ (j : ℕ) < m), g j := by
  constructor
  · rintro ⟨S, hS, hD⟩
    have := subset_sum_le_prefix g hg S
    rw [hS] at this
    linarith
  · intro h
    refine ⟨univ.filter (fun j : Fin K ↦ (j : ℕ) < m), ?_, h⟩
    have : (univ.filter (fun j : Fin K ↦ (j : ℕ) < m)) =
        (univ : Finset (Fin m)).map (Fin.castLEEmb hm) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      constructor
      · intro hj; exact ⟨⟨j, hj⟩, Fin.ext rfl⟩
      · rintro ⟨i, rfl⟩; simp
    rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- (C2), (AB1.6): a saturating link W∞(1−e^{−cn}) reaches a level L<W∞ exactly from
⌈log(W∞/(W∞−L))/c⌉ doses. -/
theorem link_level_count {Winf L c : ℝ} (hc : 0 < c) (hL0 : 0 ≤ L) (hL : L < Winf) (n : ℕ) :
    L ≤ Winf * (1 - Real.exp (-(c * n))) ↔
      ⌈Real.log (Winf / (Winf - L)) / c⌉₊ ≤ n := by
  rw [Nat.ceil_le, div_le_iff₀ hc]
  have hWL : 0 < Winf - L := by linarith
  have hW : 0 < Winf := by linarith
  have h1 : L ≤ Winf * (1 - Real.exp (-(c * n))) ↔
      Real.exp (-(c * n)) ≤ (Winf - L) / Winf := by
    rw [le_div_iff₀ hW]; constructor <;> intro h <;> nlinarith
  rw [h1, ← Real.le_log_iff_exp_le (div_pos hWL hW), Real.log_div hWL.ne' hW.ne',
    Real.log_div hW.ne' hWL.ne']
  constructor <;> intro h <;> nlinarith

/-- (AB1.7): a row within Γe^{−cn} of its limit is within ε from ⌈log₊(Γ/ε)/c⌉ doses. -/
theorem certified_count {Γ ε c : ℝ} (hΓ : 0 ≤ Γ) (hε : 0 < ε) (hc : 0 < c) (n : ℕ)
    (hn : ⌈max 0 (Real.log (Γ / ε)) / c⌉₊ ≤ n) : Γ * Real.exp (-(c * n)) ≤ ε := by
  rw [Nat.ceil_le, div_le_iff₀ hc] at hn
  rcases eq_or_lt_of_le hΓ with h0 | hpos
  · rw [← h0]; simp [hε.le]
  · have hlog : Real.log (Γ / ε) ≤ n * c := (le_max_right _ _).trans hn
    have : Real.exp (-(c * n)) ≤ ε / Γ := by
      rw [← Real.le_log_iff_exp_le (div_pos hε hpos), Real.log_div hε.ne' hpos.ne']
      rw [Real.log_div hpos.ne' hε.ne'] at hlog
      nlinarith
    calc Γ * Real.exp (-(c * n)) ≤ Γ * (ε / Γ) := mul_le_mul_of_nonneg_left this hΓ
      _ = ε := by field_simp

/-- (CC9.9): in the revealing experiment the optimal error after K opportunities is (1−p)^K/2, at
most ε<1/2 exactly from ⌈log(2ε)/log(1−p)⌉ opportunities. -/
theorem evidence_count {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hε0 : 0 < ε)
    (K : ℕ) : (1 - p) ^ K / 2 ≤ ε ↔ ⌈Real.log (2 * ε) / Real.log (1 - p)⌉₊ ≤ K := by
  have hq : 0 < 1 - p := by linarith
  have hlq : Real.log (1 - p) < 0 := Real.log_neg hq (by linarith)
  rw [Nat.ceil_le, div_le_iff_of_neg hlq, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  rw [← Real.log_le_log_iff (pow_pos hq K) (by positivity), Real.log_pow, mul_comm ε 2]

/-- (CC9.14): the prefix-sum count Σ_{m≤K}Π_{n≤m}(1−[p n]) of a 0–1 sequence. -/
def prefixCount (p : ℕ → Prop) [DecidablePred p] (K : ℕ) : ℕ :=
  ∑ m ∈ range (K + 1), ∏ n ∈ range (m + 1), if p n then 0 else 1

theorem prefixCount_eq_card (p : ℕ → Prop) [DecidablePred p] (K : ℕ) :
    prefixCount p K = ((range (K + 1)).filter fun m ↦ ∀ n ≤ m, ¬ p n).card := by
  unfold prefixCount
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases h : ∀ n ≤ m, ¬ p n
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun n hn ↦ by
      simp [h n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨n, hn, hpn⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) (by simp [hpn])

/-- (CC9.14): the prefix count is K+1 exactly when no index up to K passes, and is the first passing
index m ≤ K otherwise; and a sequence that passes wherever another does has the smaller count: so s
⇒ a ⇒ t gives count(t) ≤ count(a) ≤ count(s). -/
theorem prefixCount_spec (p : ℕ → Prop) [DecidablePred p] (K : ℕ) :
    (prefixCount p K = K + 1 ↔ ∀ n ≤ K, ¬ p n) ∧
    (∀ m ≤ K, p m → (∀ n < m, ¬ p n) → prefixCount p K = m) := by
  rw [prefixCount_eq_card]
  constructor
  · constructor
    · intro h n hn hpn
      have hsub : (range (K + 1)).filter (fun m ↦ ∀ n ≤ m, ¬ p n) ⊆ (range (K + 1)).erase n := by
        intro m hm
        rw [Finset.mem_filter] at hm
        rw [Finset.mem_erase]
        refine ⟨fun hmn ↦ hm.2 n hmn.ge hpn, hm.1⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)),
        Finset.card_range] at this
      omega
    · intro h
      rw [Finset.filter_true_of_mem fun m hm n hn ↦ h n (hn.trans
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))), Finset.card_range]
  · intro m hm hpm hbefore
    have : (range (K + 1)).filter (fun m' ↦ ∀ n ≤ m', ¬ p n) = range m := by
      ext m'
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨-, h⟩
        by_contra hc
        exact h m (by omega) hpm
      · intro hm'
        exact ⟨by omega, fun n hn ↦ hbefore n (by omega)⟩
    rw [this, Finset.card_range]

theorem prefixCount_anti (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q] (K : ℕ)
    (hpq : ∀ n, p n → q n) : prefixCount q K ≤ prefixCount p K := by
  rw [prefixCount_eq_card, prefixCount_eq_card]
  exact Finset.card_le_card fun m hm ↦ by
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, fun n hn hpn ↦ hm.2 n hn (hpq n hpn)⟩

/-- (CC9.11): a query's first individual count: zero if 𝒟<0, 1+⌊log(𝒢/(𝒢−𝒟))/(Ωℓ)⌋ if 𝒢>𝒟 ≥ 0,
and infinity otherwise. -/
def queryCount (G D Ω ℓ : ℝ) : ℕ∞ :=
  if D < 0 then 0 else if D < G then ((⌊Real.log (G / (G - D)) / (Ω * ℓ)⌋₊ + 1 : ℕ) : ℕ∞) else ⊤

/-- (CC9.11): the query count is the first count at which the margin 𝒢(1−e^{−Ωnℓ})−𝒟 is positive:
no passing count lies below it, the margin passes at it when it is finite; a rising query (𝒢 ≥ 0)
passes exactly from it on, and a falling query (𝒢 ≤ 0) that passes at a count passes at every
earlier count. -/
theorem queryCount_spec {G D Ω ℓ : ℝ} (hΩ : 0 < Ω) (hℓ : 0 < ℓ) :
    (∀ k : ℕ, D < G * (1 - Real.exp (-(Ω * k * ℓ))) → queryCount G D Ω ℓ ≤ k) ∧
    (∀ k : ℕ, queryCount G D Ω ℓ = k → D < G * (1 - Real.exp (-(Ω * k * ℓ)))) ∧
    (0 ≤ G → ∀ k : ℕ, D < G * (1 - Real.exp (-(Ω * k * ℓ))) ↔ queryCount G D Ω ℓ ≤ k) ∧
    (G ≤ 0 → ∀ k k' : ℕ, k ≤ k' → D < G * (1 - Real.exp (-(Ω * k' * ℓ))) →
      D < G * (1 - Real.exp (-(Ω * k * ℓ)))) := by
  obtain ⟨h1, h2, -⟩ := saturating_count (G := G) (D := D) hΩ hℓ
  have hz : ∀ k : ℕ, 0 ≤ 1 - Real.exp (-(Ω * k * ℓ)) := fun k ↦ by
    have : Real.exp (-(Ω * k * ℓ)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ Ω * k * ℓ := by positivity
      linarith)
    linarith
  have hmono : ∀ k k' : ℕ, k ≤ k' →
      1 - Real.exp (-(Ω * k * ℓ)) ≤ 1 - Real.exp (-(Ω * k' * ℓ)) := fun k k' h ↦ by
    have : Real.exp (-(Ω * k' * ℓ)) ≤ Real.exp (-(Ω * k * ℓ)) := Real.exp_le_exp.2 (by
      have : (k : ℝ) ≤ k' := Nat.cast_le.2 h
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hΩ.le) hℓ.le
      linarith)
    linarith
  have hdown : G ≤ 0 → ∀ k k' : ℕ, k ≤ k' → D < G * (1 - Real.exp (-(Ω * k' * ℓ))) →
      D < G * (1 - Real.exp (-(Ω * k * ℓ))) := fun hG k k' h hp ↦
    hp.trans_le (mul_le_mul_of_nonpos_left (hmono k k' h) hG)
  refine ⟨?_, ?_, ?_, hdown⟩
  · intro k hp
    unfold queryCount
    split_ifs with hD hDG
    · exact bot_le
    · exact Nat.cast_le.2 ((h1 (not_lt.1 hD) hDG k).1 hp)
    · exact absurd hp (h2 (not_lt.1 hD) (not_lt.1 hDG) k)
  · intro k hk
    unfold queryCount at hk
    split_ifs at hk with hD hDG
    · have : k = 0 := by exact_mod_cast hk.symm
      subst this
      simpa using hD
    · have : ⌊Real.log (G / (G - D)) / (Ω * ℓ)⌋₊ + 1 = k := by exact_mod_cast hk
      exact (h1 (not_lt.1 hD) hDG k).2 this.le
    · exact absurd hk (ENat.top_ne_natCast k)
  · intro hG k
    unfold queryCount
    split_ifs with hD hDG
    · exact ⟨fun _ ↦ bot_le, fun _ ↦ hD.trans_le (mul_nonneg hG (hz k))⟩
    · rw [h1 (not_lt.1 hD) hDG k]; exact_mod_cast Iff.rfl
    · exact ⟨fun hp ↦ absurd hp (h2 (not_lt.1 hD) (not_lt.1 hDG) k),
        fun hk ↦ absurd hk (by simp)⟩

/-- (CC9.11), CC7's joint rule: over a finite battery of queries, the joint first count is k exactly
when the largest individual count is k and every margin passes at k; some count passes every
margin exactly when the largest individual count is finite and every margin passes there
(otherwise the joint count is infinite). -/
theorem joint_query_count {β : Type*} (Q : Finset β) (G D : β → ℝ) {Ω ℓ : ℝ} (hΩ : 0 < Ω)
    (hℓ : 0 < ℓ) :
    (∀ k : ℕ, ((∀ b ∈ Q, D b < G b * (1 - Real.exp (-(Ω * k * ℓ)))) ∧
        ∀ k' : ℕ, k' < k → ¬ ∀ b ∈ Q, D b < G b * (1 - Real.exp (-(Ω * k' * ℓ)))) ↔
      (Q.sup (fun b ↦ queryCount (G b) (D b) Ω ℓ) = k ∧
        ∀ b ∈ Q, D b < G b * (1 - Real.exp (-(Ω * k * ℓ))))) ∧
    ((∃ k : ℕ, ∀ b ∈ Q, D b < G b * (1 - Real.exp (-(Ω * k * ℓ)))) ↔
      ∃ k : ℕ, Q.sup (fun b ↦ queryCount (G b) (D b) Ω ℓ) = k ∧
        ∀ b ∈ Q, D b < G b * (1 - Real.exp (-(Ω * k * ℓ)))) := by
  set nstar := Q.sup (fun b ↦ queryCount (G b) (D b) Ω ℓ)
  have hspec := fun b ↦ queryCount_spec (G := G b) (D := D b) hΩ hℓ
  have key : ∀ k : ℕ, (∀ b ∈ Q, D b < G b * (1 - Real.exp (-(Ω * k * ℓ)))) →
      ∃ m : ℕ, m ≤ k ∧ nstar = m ∧ ∀ b ∈ Q, D b < G b * (1 - Real.exp (-(Ω * m * ℓ))) := by
    intro k hk
    have hle : nstar ≤ k := Finset.sup_le fun b hb ↦ (hspec b).1 k (hk b hb)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle)
    have hmk : m ≤ k := by rw [← hm] at hle; exact_mod_cast hle
    refine ⟨m, hmk, hm.symm, fun b hb ↦ ?_⟩
    rcases le_or_gt 0 (G b) with hG | hG
    · exact ((hspec b).2.2.1 hG m).2 ((Finset.le_sup (f := fun b ↦
        queryCount (G b) (D b) Ω ℓ) hb).trans hm.symm.le)
    · exact (hspec b).2.2.2 hG.le m k hmk (hk b hb)
  refine ⟨fun k ↦ ⟨fun ⟨hk, hfirst⟩ ↦ ?_, fun ⟨hn, hk⟩ ↦ ⟨hk, fun k' hk' hall ↦ ?_⟩⟩,
    ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩⟩
  · obtain ⟨m, hmk, hm, hall⟩ := key k hk
    rcases eq_or_lt_of_le hmk with h | h
    · exact ⟨h ▸ hm, hk⟩
    · exact absurd hall (hfirst m h)
  · obtain ⟨m, hmk', hm, -⟩ := key k' hall
    have : (k : ℕ∞) = m := hn.symm.trans hm
    have : k = m := by exact_mod_cast this
    omega
  · obtain ⟨m, -, hm, hall⟩ := key k hk
    exact ⟨m, hm, hall⟩

/-- (AB1.6): the required edges all reach their levels exactly from the largest of their individual
counts ⌈log(W^∞/(W^∞−l−ε_W))/c⌉. -/
theorem edge_joint_count {ε : Type*} (E : Finset ε) (Winf L c : ε → ℝ) (hc : ∀ e ∈ E, 0 < c e)
    (hL0 : ∀ e ∈ E, 0 ≤ L e) (hL : ∀ e ∈ E, L e < Winf e) (n : ℕ) :
    (∀ e ∈ E, L e ≤ Winf e * (1 - Real.exp (-(c e * n)))) ↔
      E.sup (fun e ↦ ⌈Real.log (Winf e / (Winf e - L e)) / c e⌉₊) ≤ n := by
  rw [Finset.sup_le_iff]
  exact forall₂_congr fun e he ↦ link_level_count (hc e he) (hL0 e he) (hL e he) n

/-- (AB1.7): from the largest of the required receivers' certified counts ⌈log₊(Γ/ε)/c⌉ on, every
required receiver's Γe^{−cn} is at most its ε. -/
theorem receiver_joint_count {ρ : Type*} (R : Finset ρ) (Γ ε c : ρ → ℝ) (hΓ : ∀ i ∈ R, 0 ≤ Γ i)
    (hε : ∀ i ∈ R, 0 < ε i) (hc : ∀ i ∈ R, 0 < c i) (n : ℕ)
    (hn : R.sup (fun i ↦ ⌈max 0 (Real.log (Γ i / ε i)) / c i⌉₊) ≤ n) :
    ∀ i ∈ R, Γ i * Real.exp (-(c i * n)) ≤ ε i :=
  fun i hi ↦ certified_count (hΓ i hi) (hε i hi) (hc i hi) n
    ((Finset.le_sup (f := fun i ↦ ⌈max 0 (Real.log (Γ i / ε i)) / c i⌉₊) hi).trans hn)

end
end MindFormal
