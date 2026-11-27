import MindFormal.Chapters.Ch06.ReferenceRates
import MindFormal.Chapters.Ch06.CorridorTransfer
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
11.10 (SW8), 11.13 (SI8)-(SI9): log reserves that are absolutely continuous between events, their
almost-everywhere rates, and their accumulated form with jumps. The loss clocks need only a.e.
rate bounds on the whole interval; no derivative at every time is assumed.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology

/-- SW8, SI9: an absolutely continuous function on [0,H] whose a.e. derivative lies in [lo,hi]
stays between the two straight lines f(0)+lo·t and f(0)+hi·t on [0,H]. -/
theorem ac_rate_envelope {f : ℝ → ℝ} {H lo hi : ℝ} (hf : AbsolutelyContinuousOnInterval f 0 H)
    (hb : ∀ᵐ u, u ∈ Icc 0 H → lo ≤ deriv f u ∧ deriv f u ≤ hi) {t : ℝ} (ht : t ∈ Icc 0 H) :
    f 0 + lo * t ≤ f t ∧ f t ≤ f 0 + hi * t := by
  have hft : AbsolutelyContinuousOnInterval f 0 t := hf.mono (by
    rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc le_rfl ht.2)
  have hftc := hft.integral_deriv_eq_sub
  have hint := hft.intervalIntegrable_deriv
  have hae : ∀ᵐ u ∂(volume.restrict (Icc 0 t)), lo ≤ deriv f u ∧ deriv f u ≤ hi := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hb] with u hu hut
    exact hu ⟨hut.1, hut.2.trans ht.2⟩
  have h1 : ∫ _ in (0:ℝ)..t, lo ≤ ∫ u in (0:ℝ)..t, deriv f u :=
    intervalIntegral.integral_mono_ae_restrict ht.1 intervalIntegrable_const hint
      (hae.mono fun u hu ↦ hu.1)
  have h2 : ∫ u in (0:ℝ)..t, deriv f u ≤ ∫ _ in (0:ℝ)..t, hi :=
    intervalIntegral.integral_mono_ae_restrict ht.1 hint intervalIntegrable_const
      (hae.mono fun u hu ↦ hu.2)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1 h2
  constructor <;> linarith

/-- 11.10 (SW8), 11.13 (SI9): a finite cue family whose log reserves are absolutely continuous on
[0,H] (no uncharged jump) with a.e. rates in [-d⁺_j,-d⁻_j], d⁻_j>0. Before the largest
lower-rate clock some cue still has a positive reserve; from the largest upper-rate clock every
reserve is nonpositive. -/
theorem reserve_family_loss_ac {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (reserve : I → ℝ → ℝ) (dlo dhi : I → ℝ) {H : ℝ}
    (hac : ∀ j ∈ s, AbsolutelyContinuousOnInterval (reserve j) 0 H)
    (hb : ∀ j ∈ s, ∀ᵐ u, u ∈ Icc 0 H →
      -dhi j ≤ deriv (reserve j) u ∧ deriv (reserve j) u ≤ -dlo j)
    (hlo : ∀ j ∈ s, 0 < dlo j) :
    (∀ t ∈ Icc 0 H, t < s.sup' hs (fun j ↦ max (reserve j 0) 0 / dhi j) →
      ∃ j ∈ s, 0 < reserve j t) ∧
    (∀ t ∈ Icc 0 H, s.sup' hs (fun j ↦ max (reserve j 0) 0 / dlo j) ≤ t →
      ∀ j ∈ s, reserve j t ≤ 0) := by
  have env (j : I) (hj : j ∈ s) (t : ℝ) (ht : t ∈ Icc 0 H) :
      reserve j 0 - dhi j * t ≤ reserve j t ∧ reserve j t ≤ reserve j 0 - dlo j * t := by
    have h := ac_rate_envelope (hac j hj) (hb j hj) ht
    constructor <;> linarith [h.1, h.2]
  constructor
  · intro t ht hlt
    obtain ⟨j, hj, hjt⟩ := (Finset.lt_sup'_iff hs).mp hlt
    have hq : 0 < max (reserve j 0) 0 / dhi j := lt_of_le_of_lt ht.1 hjt
    have hpos : 0 < dhi j := by
      rcases (div_pos_iff.mp hq) with h | h
      · exact h.2
      · exact absurd h.1 (not_lt.mpr (le_max_right _ _))
    have hm : t * dhi j < max (reserve j 0) 0 := (lt_div_iff₀ hpos).mp hjt
    have hr : 0 < reserve j 0 := by
      by_contra hn
      rw [max_eq_right (not_lt.mp hn)] at hm
      nlinarith [ht.1]
    rw [max_eq_left hr.le] at hm
    exact ⟨j, hj, by linarith [(env j hj t ht).1]⟩
  · intro t ht hle j hj
    have hjt := (Finset.sup'_le_iff hs _).mp hle j hj
    have hm : max (reserve j 0) 0 ≤ t * dlo j := (div_le_iff₀ (hlo j hj)).mp hjt
    have hr := le_max_left (reserve j 0) 0
    linarith [(env j hj t ht).2]

/-- SB5-SB6, SI8: on [p,q] an absolutely continuous G whose a.e. rate lies between lo and hi
moves from G(p) by between ∫_p^t lo and ∫_p^t hi. -/
theorem ac_integral_bounds {G lo hi : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hG : AbsolutelyContinuousOnInterval G p q) (hlo : IntervalIntegrable lo volume p q)
    (hhi : IntervalIntegrable hi volume p q)
    (hb : ∀ᵐ s, s ∈ Icc p q → lo s ≤ deriv G s ∧ deriv G s ≤ hi s) {t : ℝ} (ht : t ∈ Icc p q) :
    G p + (∫ s in p..t, lo s) ≤ G t ∧ G t ≤ G p + ∫ s in p..t, hi s := by
  have hsub : uIcc p t ⊆ uIcc p q := by
    rw [uIcc_of_le ht.1, uIcc_of_le hpq]; exact Icc_subset_Icc le_rfl ht.2
  have hGt := hG.mono hsub
  have hftc := hGt.integral_deriv_eq_sub
  have hint := hGt.intervalIntegrable_deriv
  have hae : ∀ᵐ s ∂(volume.restrict (Icc p t)), lo s ≤ deriv G s ∧ deriv G s ≤ hi s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hb] with s hs hst
    exact hs ⟨hst.1, hst.2.trans ht.2⟩
  have h1 := intervalIntegral.integral_mono_ae_restrict ht.1 (hlo.mono_set hsub) hint
    (hae.mono fun s hs ↦ hs.1)
  have h2 := intervalIntegral.integral_mono_ae_restrict ht.1 hint (hhi.mono_set hsub)
    (hae.mono fun s hs ↦ hs.2)
  constructor <;> linarith

/-- SB5-SB6, SI8: a quantity absolutely continuous on each piece [e_k,e_{k+1}] between events,
whose a.e. rate on every piece lies in [lo,hi] and whose jump at each event e_k (k≥1), the
next piece's value there less the previous piece's, lies in [jlo_k,jhi_k], is bounded on piece k
by its start plus the integrated rate bounds and the summed jump bounds up to that piece. -/
theorem piecewise_accumulate {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hmono : ∀ k, e k ≤ e (k + 1))
    (G : ℕ → ℝ → ℝ) (lo hi : ℝ → ℝ) (hlo : IntervalIntegrable lo volume 0 (e K))
    (hhi : IntervalIntegrable hi volume 0 (e K)) (jlo jhi : ℕ → ℝ)
    (hac : ∀ k < K, AbsolutelyContinuousOnInterval (G k) (e k) (e (k + 1)))
    (hrate : ∀ k < K, ∀ᵐ s, s ∈ Icc (e k) (e (k + 1)) →
      lo s ≤ deriv (G k) s ∧ deriv (G k) s ≤ hi s)
    (hjump : ∀ k, 0 < k → k < K →
      jlo k ≤ G k (e k) - G (k - 1) (e k) ∧ G k (e k) - G (k - 1) (e k) ≤ jhi k) :
    ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)),
      G 0 0 + (∫ s in (0:ℝ)..t, lo s) + ∑ m ∈ Finset.Ioc 0 k, jlo m ≤ G k t ∧
      G k t ≤ G 0 0 + (∫ s in (0:ℝ)..t, hi s) + ∑ m ∈ Finset.Ioc 0 k, jhi m := by
  have emono : Monotone e := monotone_nat_of_le_succ hmono
  have hpos : ∀ k, 0 ≤ e k := fun k ↦ he0 ▸ emono (Nat.zero_le k)
  have hsubK {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ e K) : uIcc a b ⊆ uIcc 0 (e K) := by
    rw [uIcc_of_le hab, uIcc_of_le ((ha.trans hab).trans hb)]; exact Icc_subset_Icc ha hb
  intro k
  induction k with
  | zero =>
    intro hk t ht
    have hK1 : e 1 ≤ e K := emono (by omega)
    have hb := ac_integral_bounds (hmono 0) (hac 0 hk)
      (hlo.mono_set (hsubK (hpos 0) (hmono 0) hK1)) (hhi.mono_set (hsubK (hpos 0) (hmono 0) hK1))
      (hrate 0 hk) ht
    simp only [he0, Finset.Ioc_self, Finset.sum_empty, add_zero] at hb ⊢
    exact hb
  | succ k ih =>
    intro hk t ht
    have hk' : k < K := by omega
    have hKk2 : e (k + 1 + 1) ≤ e K := emono (by omega)
    have hKk1 : e (k + 1) ≤ e K := emono (by omega)
    have hprev := ih hk' (e (k + 1)) ⟨hmono k, le_rfl⟩
    have hpiece := ac_integral_bounds (hmono (k + 1)) (hac (k + 1) hk)
      (hlo.mono_set (hsubK (hpos _) (hmono _) hKk2)) (hhi.mono_set (hsubK (hpos _) (hmono _) hKk2))
      (hrate (k + 1) hk) ht
    have hj := hjump (k + 1) (Nat.succ_pos k) hk
    simp only [Nat.add_sub_cancel] at hj
    have htK : t ≤ e K := ht.2.trans hKk2
    have hsplit (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 (e K)) :
        (∫ s in (0:ℝ)..t, f s) = (∫ s in (0:ℝ)..e (k + 1), f s) + ∫ s in e (k + 1)..t, f s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf.mono_set (hsubK le_rfl (hpos _) hKk1)) (hf.mono_set (hsubK (hpos _) ht.1 htK))).symm
    rw [hsplit lo hlo, hsplit hi hhi, Finset.sum_Ioc_succ_top (Nat.zero_le k),
      Finset.sum_Ioc_succ_top (Nat.zero_le k)]
    constructor <;> linarith [hprev.1, hprev.2, hpiece.1, hpiece.2, hj.1, hj.2]

/-- The jumps out of the first k+1 event points, split as the first and the rest. -/
theorem sum_range_succ_eq_add_Ioc (a : ℕ → ℝ) (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), a m = a 0 + ∑ m ∈ Finset.Ioc 0 k, a m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Ioc_succ_top (Nat.zero_le k)]
    ring

/-- SB5-SB6, SI8, THE ACTUAL READ AT EVERY TIME. A read S agrees on each open piece between events 0
= e_0 < … < e_K with a function G_k absolutely continuous on the closed piece, whose a.e. rate lies
in [lo,hi]; at an event point S takes its own value, which may equal neither side's limit. With the
jump out of each event point into the next piece, G_k(e_k) − S(e_k), in [alo_k, ahi_k] and the jump
into each event point from the previous piece, S(e_k) − G_{k−1}(e_k), in [blo_k, bhi_k], S is
bounded at every time inside piece k by S(0) plus its integrated rate bounds plus the jumps out of
e_0,…,e_k and into e_1,…,e_k, and at an event point e_k by S(0) plus its integrated rate bounds plus
the jumps out of e_0,…,e_{k−1} and into e_1,…,e_k. -/
theorem actual_accumulate {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1))
    (S : ℝ → ℝ) (G : ℕ → ℝ → ℝ) (lo hi : ℝ → ℝ) (hlo : IntervalIntegrable lo volume 0 (e K))
    (hhi : IntervalIntegrable hi volume 0 (e K)) (alo ahi blo bhi : ℕ → ℝ)
    (hac : ∀ k < K, AbsolutelyContinuousOnInterval (G k) (e k) (e (k + 1)))
    (hagree : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), S s = G k s)
    (hrate : ∀ k < K, ∀ᵐ s, s ∈ Icc (e k) (e (k + 1)) →
      lo s ≤ deriv (G k) s ∧ deriv (G k) s ≤ hi s)
    (hout : ∀ k < K, alo k ≤ G k (e k) - S (e k) ∧ G k (e k) - S (e k) ≤ ahi k)
    (hin : ∀ k, 0 < k → k ≤ K →
      blo k ≤ S (e k) - G (k - 1) (e k) ∧ S (e k) - G (k - 1) (e k) ≤ bhi k) :
    (∀ k < K, ∀ t ∈ Ioo (e k) (e (k + 1)),
      S 0 + (∫ s in (0:ℝ)..t, lo s) + ∑ m ∈ Finset.range (k + 1), alo m +
          ∑ m ∈ Finset.Ioc 0 k, blo m ≤ S t ∧
      S t ≤ S 0 + (∫ s in (0:ℝ)..t, hi s) + ∑ m ∈ Finset.range (k + 1), ahi m +
          ∑ m ∈ Finset.Ioc 0 k, bhi m) ∧
    (∀ k, 0 < k → k ≤ K →
      S 0 + (∫ s in (0:ℝ)..e k, lo s) + ∑ m ∈ Finset.range k, alo m +
          ∑ m ∈ Finset.Ioc 0 k, blo m ≤ S (e k) ∧
      S (e k) ≤ S 0 + (∫ s in (0:ℝ)..e k, hi s) + ∑ m ∈ Finset.range k, ahi m +
          ∑ m ∈ Finset.Ioc 0 k, bhi m) := by
  have hb := piecewise_accumulate e he0 (fun k ↦ (hlt k).le) G lo hi hlo hhi
    (fun m ↦ alo m + blo m) (fun m ↦ ahi m + bhi m) hac hrate (fun m hm0 hmK ↦ by
      have h1 := hout m hmK
      have h2 := hin m hm0 hmK.le
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
  constructor
  · intro k hk t ht
    have hG0 := hout 0 (by omega)
    rw [he0] at hG0
    have hbk := hb k hk t ⟨ht.1.le, ht.2.le⟩
    rw [hagree k hk t ht]
    simp only [Finset.sum_add_distrib] at hbk
    rw [sum_range_succ_eq_add_Ioc alo k, sum_range_succ_eq_add_Ioc ahi k]
    constructor <;> linarith [hbk.1, hbk.2, hG0.1, hG0.2]
  · intro k hk0 hkK
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hG0 := hout 0 (by omega)
    rw [he0] at hG0
    have hbk := hb j (by omega) (e (j + 1)) ⟨(hlt j).le, le_rfl⟩
    have hin1 := hin (j + 1) hk0 hkK
    simp only [Nat.add_sub_cancel] at hin1
    simp only [Finset.sum_add_distrib] at hbk
    rw [sum_range_succ_eq_add_Ioc alo j, sum_range_succ_eq_add_Ioc ahi j,
      Finset.sum_Ioc_succ_top (Nat.zero_le j), Finset.sum_Ioc_succ_top (Nat.zero_le j)]
    constructor <;> linarith [hbk.1, hbk.2, hG0.1, hG0.2, hin1.1, hin1.2]

theorem ae_ne_point (c : ℝ) : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ c := by
  rw [ae_iff]
  simp

/-- SI8: the accumulated form. A read S that agrees on each open piece between events with a
function G_k absolutely continuous on the closed piece has an interval-integrable a.e. rate on
[0,e_K], and on piece k, G_k(t) is G_0(0) plus the integral of S's rate from 0 to t plus the
jumps G_m(e_m)-G_{m-1}(e_m) at the events up to that piece. -/
theorem accumulated_identity {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1))
    (G : ℕ → ℝ → ℝ) (S : ℝ → ℝ)
    (hac : ∀ k < K, AbsolutelyContinuousOnInterval (G k) (e k) (e (k + 1)))
    (hagree : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), S s = G k s) :
    IntervalIntegrable (deriv S) volume 0 (e K) ∧
    ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)),
      G k t = G 0 0 + (∫ s in (0:ℝ)..t, deriv S s) +
        ∑ m ∈ Finset.Ioc 0 k, (G m (e m) - G (m - 1) (e m)) := by
  have hderiv : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), deriv (G k) s = deriv S s := by
    intro k hk s hs
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact (hagree k hk r hr).symm
  have hint : IntervalIntegrable (deriv S) volume 0 (e K) := by
    rw [← he0]
    apply IntervalIntegrable.trans_iterate
    intro k hk
    apply (hac k hk).intervalIntegrable_deriv.congr_uIoo
    intro s hs
    rw [uIoo_of_le (hlt k).le] at hs
    exact hderiv k hk s hs
  refine ⟨hint, ?_⟩
  have hb := piecewise_accumulate e he0 (fun k ↦ (hlt k).le) G (deriv S) (deriv S) hint hint
    (fun m ↦ G m (e m) - G (m - 1) (e m)) (fun m ↦ G m (e m) - G (m - 1) (e m)) hac
    (fun k hk ↦ by
      filter_upwards [ae_ne_point (e k), ae_ne_point (e (k + 1))] with s h1 h2 hs
      have hs' : s ∈ Ioo (e k) (e (k + 1)) := ⟨lt_of_le_of_ne hs.1 (Ne.symm h1),
        lt_of_le_of_ne hs.2 h2⟩
      rw [hderiv k hk s hs']
      exact ⟨le_rfl, le_rfl⟩)
    (fun k _ _ ↦ ⟨le_rfl, le_rfl⟩)
  intro k hk t ht
  exact le_antisymm (hb k hk t ht).2 (hb k hk t ht).1

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- For any case of noise. At the constant case this theorem is `result_11_13_clause_7_ceiling`. -/
theorem result_11_13_clause_7_ceiling_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {Γ : Type*} (H : Γ → ℝ≥0)
    (R : ∀ γ, LearningReference experiment.data.toPhysicalNoiseData.data (H γ)) (i : Fin N)
    {α : ℝ} (hα : 0 < α) :
    let g := experiment.data.toPhysicalNoiseData.data.activity.g
    let ϑ := g + α
    let ceiling := sSup {v : ℝ | ∃ γ, ∃ s ∈ Icc 0 (H γ : ℝ), v = (R γ).target i s}
    ((∃ γ, ∃ s ∈ Icc 0 (H γ : ℝ), α < (R γ).target i s) ↔ α < ceiling) ∧
    ((∃ γ, ∃ s ∈ Icc 0 (H γ : ℝ), α < (R γ).target i s) ↔
      ∃ γ, ∃ s ∈ Icc 0 (H γ : ℝ), ϑ * (R γ).rest i s < (1 - ϑ) * (R γ).useful i s) ∧
    ceiling ≤ 1 - g := by
  intro g ϑ ceiling
  set S := {v : ℝ | ∃ γ, ∃ s ∈ Icc 0 (H γ : ℝ), v = (R γ).target i s} with hSdef
  have hg1 : 0 ≤ 1 - g := by
    have := experiment.data.toPhysicalNoiseData.data.activity.g_lt_one
    change 0 ≤ 1 - experiment.data.toPhysicalNoiseData.data.activity.g
    linarith
  have hbound : ∀ v ∈ S, v ≤ 1 - g := by
    rintro v ⟨γ, s, -, rfl⟩
    exact (assembledTarget_bounds _ _ _ _ i).2.le
  refine ⟨?_, ?_, ?_⟩
  · rcases S.eq_empty_or_nonempty with he | hne
    · have hc : ceiling = 0 := by
        change sSup S = 0
        rw [he, Real.sSup_empty]
      rw [hc]
      constructor
      · rintro ⟨γ, s, hs, -⟩
        exact absurd (show (R γ).target i s ∈ S from ⟨γ, s, hs, rfl⟩) (by rw [he]; exact id)
      · intro h
        linarith
    · rw [show ceiling = sSup S from rfl, lt_csSup_iff ⟨1 - g, hbound⟩ hne]
      constructor
      · rintro ⟨γ, s, hs, hlt⟩
        exact ⟨_, ⟨γ, s, hs, rfl⟩, hlt⟩
      · rintro ⟨v, ⟨γ, s, hs, rfl⟩, hlt⟩
        exact ⟨γ, s, hs, hlt⟩
  · constructor
    · rintro ⟨γ, s, hs, hlt⟩
      have h := ((result_11_12_clause_3_general experiment (R γ) i (t := s) (t0 := s) hα).1).mp hlt
      exact ⟨γ, s, hs, by linarith⟩
    · rintro ⟨γ, s, hs, hlt⟩
      exact ⟨γ, s, hs, ((result_11_12_clause_3_general experiment (R γ) i (t := s) (t0 := s)
        hα).1).mpr (by linarith)⟩
  · exact Real.sSup_le hbound hg1

/-- For any case of noise. At the constant case this theorem is `result_11_12_clause_4_events`. -/
theorem result_11_12_clause_4_events_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N)
    {need : ℝ} (hn : 0 < need) {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1))
    (hK : e K ≤ H) (w : ℕ → ℝ → Fin N → ℝ) (q : ℕ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (fixed : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s ∧ R.mode s = q k)
    (γUlo γUhi γLlo γLhi : ℝ → ℝ) (hUlo : IntervalIntegrable γUlo volume 0 (e K))
    (hUhi : IntervalIntegrable γUhi volume 0 (e K))
    (hLlo : IntervalIntegrable γLlo volume 0 (e K))
    (hLhi : IntervalIntegrable γLhi volume 0 (e K)) (jUlo jUhi jLlo jLhi : ℕ → ℝ)
    (rates : ∀ k < K, ∀ᵐ s, s ∈ Icc (e k) (e (k + 1)) →
      γUlo s ≤ (1 - (experiment.data.toPhysicalNoiseData.data.activity.g + need)) *
          deriv (R.pathUseful (w k) (q k) i) s ∧
      (1 - (experiment.data.toPhysicalNoiseData.data.activity.g + need)) *
          deriv (R.pathUseful (w k) (q k) i) s ≤ γUhi s ∧
      γLlo s ≤ -(experiment.data.toPhysicalNoiseData.data.activity.g + need) *
          deriv (R.pathRest (w k) (q k) i) s ∧
      -(experiment.data.toPhysicalNoiseData.data.activity.g + need) *
          deriv (R.pathRest (w k) (q k) i) s ≤ γLhi s)
    (jumps : ∀ k, 0 < k → k < K →
      jUlo k ≤ (1 - (experiment.data.toPhysicalNoiseData.data.activity.g + need)) *
          (R.pathUseful (w k) (q k) i (e k) - R.pathUseful (w (k - 1)) (q (k - 1)) i (e k)) ∧
      (1 - (experiment.data.toPhysicalNoiseData.data.activity.g + need)) *
          (R.pathUseful (w k) (q k) i (e k) - R.pathUseful (w (k - 1)) (q (k - 1)) i (e k)) ≤
        jUhi k ∧
      jLlo k ≤ -(experiment.data.toPhysicalNoiseData.data.activity.g + need) *
          (R.pathRest (w k) (q k) i (e k) - R.pathRest (w (k - 1)) (q (k - 1)) i (e k)) ∧
      -(experiment.data.toPhysicalNoiseData.data.activity.g + need) *
          (R.pathRest (w k) (q k) i (e k) - R.pathRest (w (k - 1)) (q (k - 1)) i (e k)) ≤
        jLhi k) :
    let d := experiment.data.toPhysicalNoiseData.data
    let ϑ := d.activity.g + need
    let Tk := fun k t ↦ normalizedTarget d.activity.σ d.activity.g
      (assembledInputs d (w k t) (q k) (R.path.IccExtend H.coe_nonneg t)) i
    let J0 := R.pathUseful (w 0) (q 0) i 0
    let H0 := R.pathRest (w 0) (q 0) i 0
    let D := ϑ * H0 - (1 - ϑ) * J0
    let U := fun k t ↦ (1 - ϑ) * (R.pathUseful (w k) (q k) i t - J0)
    let L := fun k t ↦ ϑ * (H0 - R.pathRest (w k) (q k) i t)
    let Ulo := fun k t ↦ (∫ s in (0:ℝ)..t, γUlo s) + ∑ m ∈ Finset.Ioc 0 k, jUlo m
    let Uhi := fun k t ↦ (∫ s in (0:ℝ)..t, γUhi s) + ∑ m ∈ Finset.Ioc 0 k, jUhi m
    let Llo := fun k t ↦ (∫ s in (0:ℝ)..t, γLlo s) + ∑ m ∈ Finset.Ioc 0 k, jLlo m
    let Lhi := fun k t ↦ (∫ s in (0:ℝ)..t, γLhi s) + ∑ m ∈ Finset.Ioc 0 k, jLhi m
    ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)),
      (Ulo k t ≤ U k t ∧ U k t ≤ Uhi k t) ∧ (Llo k t ≤ L k t ∧ L k t ≤ Lhi k t) ∧
      (need < Tk k t ↔ D < U k t + L k t) ∧
      (Uhi k t + Lhi k t ≤ D → Tk k t ≤ need) ∧ (D < Ulo k t + Llo k t → need < Tk k t) ∧
      (R.input t = w k t ∧ R.mode t = q k → R.target i t = Tk k t) ∧
      (Uhi k t ≤ D → U k t ≤ D) ∧ (D < Ulo k t → D < U k t) ∧
      (Lhi k t ≤ D → L k t ≤ D) ∧ (D < Llo k t → D < L k t) := by
  intro d ϑ Tk J0 H0 D U L Ulo Uhi Llo Lhi
  have hreg := experiment.data.toPhysicalNoiseData.regular
  have hψ : LipschitzOnBalls experiment.data.toPhysicalNoiseData.data.transform.ψ univ :=
    experiment.admission.transform_bounded_lipschitz
  have emono : Monotone e := monotone_nat_of_le_succ fun k ↦ (hlt k).le
  have hpos : ∀ k, 0 ≤ e k := fun k ↦ he0 ▸ emono (Nat.zero_le k)
  have hmode (k : ℕ) (hk : k < K) : ∀ j, q k j ∈ ({0, 1} : Set ℝ) := by
    obtain ⟨s0, hs0⟩ : (Ioo (e k) (e (k + 1))).Nonempty := nonempty_Ioo.mpr (hlt k)
    have hs0H : s0 ∈ Icc 0 (H : ℝ) := ⟨(hpos k).trans hs0.1.le,
      hs0.2.le.trans ((emono (show k + 1 ≤ K by omega)).trans hK)⟩
    exact (fixed k hk s0 hs0).2 ▸ R.mode_binary s0 hs0H
  have hac (k : ℕ) (hk : k < K) := R.path_ac hreg hψ (hw k hk)
    (fun s hs ↦ hwnn k hk s (by rwa [uIcc_of_le (hlt k).le] at hs)) (hmode k hk) (hpos k)
    (hlt k).le ((emono (show k + 1 ≤ K by omega)).trans hK)
  have hacJ (k : ℕ) (hk : k < K) := (hac k hk).1 i
  have hacH (k : ℕ) (hk : k < K) := (hac k hk).2 i
  have hU := piecewise_accumulate e he0 (fun k ↦ (hlt k).le) U γUlo γUhi hUlo hUhi jUlo jUhi
    (fun k hk ↦ ((hacJ k hk).fun_sub (ac_const J0 _ _)).const_mul (1 - ϑ))
    (fun k hk ↦ by
      filter_upwards [rates k hk] with s hs hsI
      have h := hs hsI
      have hd : deriv (U k) s = (1 - ϑ) * deriv (R.pathUseful (w k) (q k) i) s := by
        change deriv (fun t ↦ (1 - ϑ) * (R.pathUseful (w k) (q k) i t - J0)) s = _
        rw [deriv_const_mul_field, deriv_sub_const]
      rw [hd]
      exact ⟨h.1, h.2.1⟩)
    (fun k hk0 hk ↦ by
      have h := jumps k hk0 hk
      change jUlo k ≤ (1 - ϑ) * (R.pathUseful (w k) (q k) i (e k) - J0) -
          (1 - ϑ) * (R.pathUseful (w (k - 1)) (q (k - 1)) i (e k) - J0) ∧
        (1 - ϑ) * (R.pathUseful (w k) (q k) i (e k) - J0) -
          (1 - ϑ) * (R.pathUseful (w (k - 1)) (q (k - 1)) i (e k) - J0) ≤ jUhi k
      constructor <;> nlinarith [h.1, h.2.1])
  have hL := piecewise_accumulate e he0 (fun k ↦ (hlt k).le) L γLlo γLhi hLlo hLhi jLlo jLhi
    (fun k hk ↦ ((ac_const H0 _ _).fun_sub (hacH k hk)).const_mul ϑ)
    (fun k hk ↦ by
      filter_upwards [rates k hk] with s hs hsI
      have h := hs hsI
      have hd : deriv (L k) s = -ϑ * deriv (R.pathRest (w k) (q k) i) s := by
        change deriv (fun t ↦ ϑ * (H0 - R.pathRest (w k) (q k) i t)) s = _
        rw [deriv_const_mul_field, deriv_const_sub]
        ring
      rw [hd]
      exact ⟨h.2.2.1, h.2.2.2⟩)
    (fun k hk0 hk ↦ by
      have h := jumps k hk0 hk
      change jLlo k ≤ ϑ * (H0 - R.pathRest (w k) (q k) i (e k)) -
          ϑ * (H0 - R.pathRest (w (k - 1)) (q (k - 1)) i (e k)) ∧
        ϑ * (H0 - R.pathRest (w k) (q k) i (e k)) -
          ϑ * (H0 - R.pathRest (w (k - 1)) (q (k - 1)) i (e k)) ≤ jLhi k
      constructor <;> nlinarith [h.2.2.1, h.2.2.2])
  have hU00 : U 0 0 = 0 := by simp [U, J0]
  have hL00 : L 0 0 = 0 := by simp [L, H0]
  intro k hk t ht
  have hu := hU k hk t ht
  have hl := hL k hk t ht
  rw [hU00] at hu
  rw [hL00] at hl
  simp only [zero_add] at hu hl
  have reach : need < Tk k t ↔ D < U k t + L k t := by
    have hJ : ∀ l, 0 ≤ assembledInputs d (w k t) (q k) (R.path.IccExtend H.coe_nonneg t) l :=
      fun _ ↦ d.transform.nonneg _
    change need < normalizedTarget d.activity.σ d.activity.g _ i ↔ _
    rw [target_reserve_iff d.activity.σ_pos _ hJ i hn]
    change ϑ * R.pathRest (w k) (q k) i t < (1 - ϑ) * R.pathUseful (w k) (q k) i t ↔
      ϑ * H0 - (1 - ϑ) * J0 < (1 - ϑ) * (R.pathUseful (w k) (q k) i t - J0) +
        ϑ * (H0 - R.pathRest (w k) (q k) i t)
    constructor <;> intro h <;> linarith
  refine ⟨⟨hu.1, hu.2⟩, ⟨hl.1, hl.2⟩, reach, fun hle ↦ ?_, fun hlt' ↦ ?_, fun hs ↦ ?_,
    fun h ↦ by linarith [hu.2], fun h ↦ by linarith [hu.1], fun h ↦ by linarith [hl.2],
    fun h ↦ by linarith [hl.1]⟩
  · by_contra hc
    push Not at hc
    have := reach.mp hc
    change Uhi k t + Lhi k t ≤ D at hle
    linarith [hu.2, hl.2]
  · exact reach.mpr (by linarith [hu.1, hl.1])
  · unfold LearningReference.target
    rw [hs.1, hs.2]

/-- For any case of noise. At the constant case this theorem is `result_11_12_clause_4_actual`. -/
theorem result_11_12_clause_4_actual_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N)
    {need : ℝ} (hn : 0 < need) {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1))
    (hK : e K ≤ H) (w : ℕ → ℝ → Fin N → ℝ) (q : ℕ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (fixed : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s ∧ R.mode s = q k)
    (γUlo γUhi γLlo γLhi : ℝ → ℝ) (hUlo : IntervalIntegrable γUlo volume 0 (e K))
    (hUhi : IntervalIntegrable γUhi volume 0 (e K))
    (hLlo : IntervalIntegrable γLlo volume 0 (e K))
    (hLhi : IntervalIntegrable γLhi volume 0 (e K))
    (aUlo aUhi aLlo aLhi bUlo bUhi bLlo bLhi : ℕ → ℝ)
    (rates : ∀ k < K, ∀ᵐ s, s ∈ Icc (e k) (e (k + 1)) →
      γUlo s ≤ (1 - (experiment.data.toPhysicalNoiseData.data.activity.g + need)) *
          deriv (R.pathUseful (w k) (q k) i) s ∧
      (1 - (experiment.data.toPhysicalNoiseData.data.activity.g + need)) *
          deriv (R.pathUseful (w k) (q k) i) s ≤ γUhi s ∧
      γLlo s ≤ -(experiment.data.toPhysicalNoiseData.data.activity.g + need) *
          deriv (R.pathRest (w k) (q k) i) s ∧
      -(experiment.data.toPhysicalNoiseData.data.activity.g + need) *
          deriv (R.pathRest (w k) (q k) i) s ≤ γLhi s)
    (outJump : ∀ k < K,
      aUlo k ≤ (1 - (experiment.data.toPhysicalNoiseData.data.activity.g + need)) *
          (R.pathUseful (w k) (q k) i (e k) - R.useful i (e k)) ∧
      (1 - (experiment.data.toPhysicalNoiseData.data.activity.g + need)) *
          (R.pathUseful (w k) (q k) i (e k) - R.useful i (e k)) ≤ aUhi k ∧
      aLlo k ≤ -(experiment.data.toPhysicalNoiseData.data.activity.g + need) *
          (R.pathRest (w k) (q k) i (e k) - R.rest i (e k)) ∧
      -(experiment.data.toPhysicalNoiseData.data.activity.g + need) *
          (R.pathRest (w k) (q k) i (e k) - R.rest i (e k)) ≤ aLhi k)
    (inJump : ∀ k, 0 < k → k ≤ K →
      bUlo k ≤ (1 - (experiment.data.toPhysicalNoiseData.data.activity.g + need)) *
          (R.useful i (e k) - R.pathUseful (w (k - 1)) (q (k - 1)) i (e k)) ∧
      (1 - (experiment.data.toPhysicalNoiseData.data.activity.g + need)) *
          (R.useful i (e k) - R.pathUseful (w (k - 1)) (q (k - 1)) i (e k)) ≤ bUhi k ∧
      bLlo k ≤ -(experiment.data.toPhysicalNoiseData.data.activity.g + need) *
          (R.rest i (e k) - R.pathRest (w (k - 1)) (q (k - 1)) i (e k)) ∧
      -(experiment.data.toPhysicalNoiseData.data.activity.g + need) *
          (R.rest i (e k) - R.pathRest (w (k - 1)) (q (k - 1)) i (e k)) ≤ bLhi k) :
    let ϑ := experiment.data.toPhysicalNoiseData.data.activity.g + need
    let D := ϑ * R.rest i 0 - (1 - ϑ) * R.useful i 0
    let U := fun t ↦ (1 - ϑ) * (R.useful i t - R.useful i 0)
    let L := fun t ↦ ϑ * (R.rest i 0 - R.rest i t)
    let acc := fun (γ : ℝ → ℝ) (a b : ℕ → ℝ) (kA kB : ℕ) (t : ℝ) ↦
      (∫ s in (0:ℝ)..t, γ s) + ∑ m ∈ Finset.range kA, a m + ∑ m ∈ Finset.Ioc 0 kB, b m
    U 0 = 0 ∧ L 0 = 0 ∧ (∀ t, (need < R.target i t ↔ D < U t + L t)) ∧
    (∀ k < K, ∀ t ∈ Ioo (e k) (e (k + 1)),
      (acc γUlo aUlo bUlo (k + 1) k t ≤ U t ∧ U t ≤ acc γUhi aUhi bUhi (k + 1) k t) ∧
      (acc γLlo aLlo bLlo (k + 1) k t ≤ L t ∧ L t ≤ acc γLhi aLhi bLhi (k + 1) k t) ∧
      (acc γUhi aUhi bUhi (k + 1) k t + acc γLhi aLhi bLhi (k + 1) k t ≤ D →
        R.target i t ≤ need) ∧
      (D < acc γUlo aUlo bUlo (k + 1) k t + acc γLlo aLlo bLlo (k + 1) k t →
        need < R.target i t) ∧
      (acc γUhi aUhi bUhi (k + 1) k t ≤ D → U t ≤ D) ∧
      (D < acc γUlo aUlo bUlo (k + 1) k t → D < U t) ∧
      (acc γLhi aLhi bLhi (k + 1) k t ≤ D → L t ≤ D) ∧
      (D < acc γLlo aLlo bLlo (k + 1) k t → D < L t)) ∧
    (∀ k, 0 < k → k ≤ K →
      (acc γUlo aUlo bUlo k k (e k) ≤ U (e k) ∧ U (e k) ≤ acc γUhi aUhi bUhi k k (e k)) ∧
      (acc γLlo aLlo bLlo k k (e k) ≤ L (e k) ∧ L (e k) ≤ acc γLhi aLhi bLhi k k (e k)) ∧
      (acc γUhi aUhi bUhi k k (e k) + acc γLhi aLhi bLhi k k (e k) ≤ D →
        R.target i (e k) ≤ need) ∧
      (D < acc γUlo aUlo bUlo k k (e k) + acc γLlo aLlo bLlo k k (e k) →
        need < R.target i (e k)) ∧
      (acc γUhi aUhi bUhi k k (e k) ≤ D → U (e k) ≤ D) ∧
      (D < acc γUlo aUlo bUlo k k (e k) → D < U (e k)) ∧
      (acc γLhi aLhi bLhi k k (e k) ≤ D → L (e k) ≤ D) ∧
      (D < acc γLlo aLlo bLlo k k (e k) → D < L (e k))) := by
  intro ϑ D U L acc
  have hreg := experiment.data.toPhysicalNoiseData.regular
  have hψ : LipschitzOnBalls experiment.data.toPhysicalNoiseData.data.transform.ψ univ :=
    experiment.admission.transform_bounded_lipschitz
  have emono : Monotone e := monotone_nat_of_le_succ fun k ↦ (hlt k).le
  have hpos : ∀ k, 0 ≤ e k := fun k ↦ he0 ▸ emono (Nat.zero_le k)
  have hmode (k : ℕ) (hk : k < K) : ∀ j, q k j ∈ ({0, 1} : Set ℝ) := by
    obtain ⟨s0, hs0⟩ : (Ioo (e k) (e (k + 1))).Nonempty := nonempty_Ioo.mpr (hlt k)
    have hs0H : s0 ∈ Icc 0 (H : ℝ) := ⟨(hpos k).trans hs0.1.le,
      hs0.2.le.trans ((emono (show k + 1 ≤ K by omega)).trans hK)⟩
    exact (fixed k hk s0 hs0).2 ▸ R.mode_binary s0 hs0H
  have hac (k : ℕ) (hk : k < K) := R.path_ac hreg hψ (hw k hk)
    (fun s hs ↦ hwnn k hk s (by rwa [uIcc_of_le (hlt k).le] at hs)) (hmode k hk) (hpos k)
    (hlt k).le ((emono (show k + 1 ≤ K by omega)).trans hK)
  have hreach := fun t ↦ (result_11_12_clause_3_general experiment R i (t := t) (t0 := 0) hn).2.1
  -- the support contribution
  have hUb := actual_accumulate e he0 hlt U (fun k t ↦ (1 - ϑ) *
      (R.pathUseful (w k) (q k) i t - R.useful i 0)) γUlo γUhi hUlo hUhi aUlo aUhi bUlo bUhi
    (fun k hk ↦ (((hac k hk).1 i).fun_sub (ac_const _ _ _)).const_mul (1 - ϑ))
    (fun k hk s hs ↦ by
      change (1 - ϑ) * (R.useful i s - R.useful i 0) = _
      rw [R.useful_eq_path (fixed k hk s hs) i])
    (fun k hk ↦ by
      filter_upwards [rates k hk] with s hs hsI
      have h := hs hsI
      have hd : deriv (fun t ↦ (1 - ϑ) * (R.pathUseful (w k) (q k) i t - R.useful i 0)) s =
          (1 - ϑ) * deriv (R.pathUseful (w k) (q k) i) s := by
        rw [deriv_const_mul_field, deriv_sub_const]
      rw [hd]
      exact ⟨h.1, h.2.1⟩)
    (fun k hk ↦ by
      have h := outJump k hk
      change aUlo k ≤ (1 - ϑ) * (R.pathUseful (w k) (q k) i (e k) - R.useful i 0) -
          (1 - ϑ) * (R.useful i (e k) - R.useful i 0) ∧
        (1 - ϑ) * (R.pathUseful (w k) (q k) i (e k) - R.useful i 0) -
          (1 - ϑ) * (R.useful i (e k) - R.useful i 0) ≤ aUhi k
      constructor <;> nlinarith [h.1, h.2.1])
    (fun k hk0 hkK ↦ by
      have h := inJump k hk0 hkK
      change bUlo k ≤ (1 - ϑ) * (R.useful i (e k) - R.useful i 0) -
          (1 - ϑ) * (R.pathUseful (w (k - 1)) (q (k - 1)) i (e k) - R.useful i 0) ∧
        (1 - ϑ) * (R.useful i (e k) - R.useful i 0) -
          (1 - ϑ) * (R.pathUseful (w (k - 1)) (q (k - 1)) i (e k) - R.useful i 0) ≤ bUhi k
      constructor <;> nlinarith [h.1, h.2.1])
  -- the load contribution
  have hLb := actual_accumulate e he0 hlt L (fun k t ↦ ϑ *
      (R.rest i 0 - R.pathRest (w k) (q k) i t)) γLlo γLhi hLlo hLhi aLlo aLhi bLlo bLhi
    (fun k hk ↦ ((ac_const _ _ _).fun_sub ((hac k hk).2 i)).const_mul ϑ)
    (fun k hk s hs ↦ by
      change ϑ * (R.rest i 0 - R.rest i s) = _
      rw [R.rest_eq_path (fixed k hk s hs) i])
    (fun k hk ↦ by
      filter_upwards [rates k hk] with s hs hsI
      have h := hs hsI
      have hd : deriv (fun t ↦ ϑ * (R.rest i 0 - R.pathRest (w k) (q k) i t)) s =
          -ϑ * deriv (R.pathRest (w k) (q k) i) s := by
        rw [deriv_const_mul_field, deriv_const_sub]
        ring
      rw [hd]
      exact ⟨h.2.2.1, h.2.2.2⟩)
    (fun k hk ↦ by
      have h := outJump k hk
      change aLlo k ≤ ϑ * (R.rest i 0 - R.pathRest (w k) (q k) i (e k)) -
          ϑ * (R.rest i 0 - R.rest i (e k)) ∧
        ϑ * (R.rest i 0 - R.pathRest (w k) (q k) i (e k)) -
          ϑ * (R.rest i 0 - R.rest i (e k)) ≤ aLhi k
      constructor <;> nlinarith [h.2.2.1, h.2.2.2])
    (fun k hk0 hkK ↦ by
      have h := inJump k hk0 hkK
      change bLlo k ≤ ϑ * (R.rest i 0 - R.rest i (e k)) -
          ϑ * (R.rest i 0 - R.pathRest (w (k - 1)) (q (k - 1)) i (e k)) ∧
        ϑ * (R.rest i 0 - R.rest i (e k)) -
          ϑ * (R.rest i 0 - R.pathRest (w (k - 1)) (q (k - 1)) i (e k)) ≤ bLhi k
      constructor <;> nlinarith [h.2.2.1, h.2.2.2])
  have hU0 : U 0 = 0 := by simp [U]
  have hL0 : L 0 = 0 := by simp [L]
  rw [hU0] at hUb
  rw [hL0] at hLb
  simp only [zero_add] at hUb hLb
  refine ⟨hU0, hL0, hreach, fun k hk t ht ↦ ?_, fun k hk0 hkK ↦ ?_⟩
  · have hu := hUb.1 k hk t ht
    have hl := hLb.1 k hk t ht
    have hr := hreach t
    refine ⟨⟨hu.1, hu.2⟩, ⟨hl.1, hl.2⟩, fun h ↦ ?_, fun h ↦ hr.mpr (by
      change D < (∫ s in (0:ℝ)..t, γUlo s) + _ + _ + ((∫ s in (0:ℝ)..t, γLlo s) + _ + _) at h
      linarith [hu.1, hl.1]), fun h ↦ by linarith [hu.2], fun h ↦ by linarith [hu.1],
      fun h ↦ by linarith [hl.2], fun h ↦ by linarith [hl.1]⟩
    by_contra hc
    push Not at hc
    have := hr.mp hc
    change (∫ s in (0:ℝ)..t, γUhi s) + _ + _ + ((∫ s in (0:ℝ)..t, γLhi s) + _ + _) ≤ D at h
    linarith [hu.2, hl.2]
  · have hu := hUb.2 k hk0 hkK
    have hl := hLb.2 k hk0 hkK
    have hr := hreach (e k)
    refine ⟨⟨hu.1, hu.2⟩, ⟨hl.1, hl.2⟩, fun h ↦ ?_, fun h ↦ hr.mpr (by
      change D < (∫ s in (0:ℝ)..e k, γUlo s) + _ + _ + ((∫ s in (0:ℝ)..e k, γLlo s) + _ + _) at h
      linarith [hu.1, hl.1]), fun h ↦ by linarith [hu.2], fun h ↦ by linarith [hu.1],
      fun h ↦ by linarith [hl.2], fun h ↦ by linarith [hl.1]⟩
    by_contra hc
    push Not at hc
    have := hr.mp hc
    change (∫ s in (0:ℝ)..e k, γUhi s) + _ + _ + ((∫ s in (0:ℝ)..e k, γLhi s) + _ + _) ≤ D at h
    linarith [hu.2, hl.2]

/-- For any case of noise. At the constant case this theorem is
`result_11_13_clause_6_accumulated`. -/
theorem result_11_13_clause_6_accumulated_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N)
    {need : ℝ} (hn : 0 < need) {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1))
    (hK : e K ≤ H) (w : ℕ → ℝ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (world : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s) :
    let d := experiment.data.toPhysicalNoiseData.data
    let ϑ := d.activity.g + need
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let read := fun (j : Fin N) (s : ℝ) ↦ assembledInputs d (R.input s) (attendedMode j) (st s)
    let target := fun (j : Fin N) (s : ℝ) ↦ normalizedTarget d.activity.σ d.activity.g (read j s) i
    let S := fun (j : Fin N) (s : ℝ) ↦
      (1 - ϑ) * read j s i - ϑ * (d.activity.σ + ∑ l ∈ Finset.univ.erase i, read j s l)
    let readk := fun (j : Fin N) (k : ℕ) (s : ℝ) ↦ assembledInputs d (w k s) (attendedMode j) (st s)
    let targetk := fun (j : Fin N) (k : ℕ) (s : ℝ) ↦
      normalizedTarget d.activity.σ d.activity.g (readk j k s) i
    let G := fun (j : Fin N) (k : ℕ) (t : ℝ) ↦
      (1 - ϑ) * R.pathUseful (w k) (attendedMode j) i t -
        ϑ * R.pathRest (w k) (attendedMode j) i t
    let Lacc := fun (j : Fin N) (k : ℕ) (t : ℝ) ↦ G j 0 0 + (∫ s in (0:ℝ)..t, deriv (S j) s) +
      ∑ m ∈ Finset.Ioc 0 k, (G j m (e m) - G j (m - 1) (e m))
    (∀ j, IntervalIntegrable (deriv (S j)) volume 0 (e K)) ∧
    ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)),
      (∀ j, G j k t = Lacc j k t) ∧ (∀ j, need < targetk j k t ↔ 0 < Lacc j k t) ∧
      (∀ (Q : Finset (Fin N)) (hQ : Q.Nonempty),
        ((∃ j ∈ Q, need < targetk j k t) ↔ 0 < Q.sup' hQ (fun j ↦ Lacc j k t))) ∧
      (R.input t = w k t → ∀ j, S j t = G j k t ∧ target j t = targetk j k t) := by
  intro d ϑ st read target S readk targetk G Lacc
  have hreg := experiment.data.toPhysicalNoiseData.regular
  have hψ : LipschitzOnBalls experiment.data.toPhysicalNoiseData.data.transform.ψ univ :=
    experiment.admission.transform_bounded_lipschitz
  have emono : Monotone e := monotone_nat_of_le_succ fun k ↦ (hlt k).le
  have hpos : ∀ k, 0 ≤ e k := fun k ↦ he0 ▸ emono (Nat.zero_le k)
  have hread (j : Fin N) (k : ℕ) (s : ℝ) (hs : R.input s = w k s) :
      S j s = G j k s ∧ target j s = targetk j k s := by
    have hr : read j s = readk j k s := by
      simp only [read, readk, hs]
    refine ⟨?_, by simp only [target, targetk, hr]⟩
    change (1 - ϑ) * read j s i - ϑ * (d.activity.σ + ∑ l ∈ Finset.univ.erase i, read j s l) =
      (1 - ϑ) * R.pathUseful (w k) (attendedMode j) i s -
        ϑ * R.pathRest (w k) (attendedMode j) i s
    rw [hr]
    rfl
  have hacc (j : Fin N) := accumulated_identity e he0 hlt (G j) (S j) (fun k hk ↦ by
      have hac := R.path_ac hreg hψ (hw k hk)
        (fun s hs ↦ hwnn k hk s (by rwa [uIcc_of_le (hlt k).le] at hs)) (attendedMode_binary j)
        (hpos k) (hlt k).le ((emono (show k + 1 ≤ K by omega)).trans hK)
      exact ((hac.1 i).const_mul (1 - ϑ)).fun_sub ((hac.2 i).const_mul ϑ))
    (fun k hk s hs ↦ (hread j k s (world k hk s hs)).1)
  refine ⟨fun j ↦ (hacc j).1, fun k hk t ht ↦ ?_⟩
  have hGL (j : Fin N) : G j k t = Lacc j k t := (hacc j).2 k hk t ht
  have htest (j : Fin N) : need < targetk j k t ↔ 0 < Lacc j k t := by
    rw [← hGL j]
    have hJ : ∀ l, 0 ≤ readk j k t l := fun _ ↦ d.transform.nonneg _
    change need < normalizedTarget d.activity.σ d.activity.g (readk j k t) i ↔ _
    rw [target_reserve_iff d.activity.σ_pos _ hJ i hn, ← sub_pos]
    rfl
  refine ⟨hGL, htest, fun Q hQ ↦ ?_, fun hs j ↦ hread j k t hs⟩
  rw [Finset.lt_sup'_iff]
  exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, (htest j).mp h⟩, fun ⟨j, hj, h⟩ ↦ ⟨j, hj, (htest j).mpr h⟩⟩

/-- For any case of noise. At the constant case this theorem is
`result_11_13_clause_6_actual`. -/
theorem result_11_13_clause_6_actual_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N)
    {need : ℝ} (hn : 0 < need) {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1))
    (hK : e K ≤ H) (w : ℕ → ℝ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (world : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s) :
    let d := experiment.data.toPhysicalNoiseData.data
    let ϑ := d.activity.g + need
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let read := fun (j : Fin N) (s : ℝ) ↦ assembledInputs d (R.input s) (attendedMode j) (st s)
    let target := fun (j : Fin N) (s : ℝ) ↦ normalizedTarget d.activity.σ d.activity.g (read j s) i
    let S := fun (j : Fin N) (s : ℝ) ↦
      (1 - ϑ) * read j s i - ϑ * (d.activity.σ + ∑ l ∈ Finset.univ.erase i, read j s l)
    let G := fun (j : Fin N) (k : ℕ) (t : ℝ) ↦
      (1 - ϑ) * R.pathUseful (w k) (attendedMode j) i t -
        ϑ * R.pathRest (w k) (attendedMode j) i t
    let jout := fun (j : Fin N) (m : ℕ) ↦ G j m (e m) - S j (e m)
    let jin := fun (j : Fin N) (m : ℕ) ↦ S j (e m) - G j (m - 1) (e m)
    let Lacc := fun (j : Fin N) (kA kB : ℕ) (t : ℝ) ↦ S j 0 + (∫ s in (0:ℝ)..t, deriv (S j) s) +
      ∑ m ∈ Finset.range kA, jout j m + ∑ m ∈ Finset.Ioc 0 kB, jin j m
    (∀ j, IntervalIntegrable (deriv (S j)) volume 0 (e K)) ∧
    (∀ k < K, ∀ t ∈ Ioo (e k) (e (k + 1)), ∀ j, S j t = Lacc j (k + 1) k t) ∧
    (∀ k, 0 < k → k ≤ K → ∀ j, S j (e k) = Lacc j k k (e k)) ∧
    (∀ j t, need < target j t ↔ 0 < S j t) ∧
    (∀ t (Q : Finset (Fin N)) (hQ : Q.Nonempty),
      (∃ j ∈ Q, need < target j t) ↔ 0 < Q.sup' hQ (fun j ↦ S j t)) := by
  intro d ϑ st read target S G jout jin Lacc
  have hreg := experiment.data.toPhysicalNoiseData.regular
  have hψ : LipschitzOnBalls experiment.data.toPhysicalNoiseData.data.transform.ψ univ :=
    experiment.admission.transform_bounded_lipschitz
  have emono : Monotone e := monotone_nat_of_le_succ fun k ↦ (hlt k).le
  have hpos : ∀ k, 0 ≤ e k := fun k ↦ he0 ▸ emono (Nat.zero_le k)
  have hagree (j : Fin N) : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), S j s = G j k s := by
    intro k hk s hs
    have hr : read j s = assembledInputs d (w k s) (attendedMode j) (st s) := by
      simp only [read, world k hk s hs]
    change (1 - ϑ) * read j s i - ϑ * (d.activity.σ + ∑ l ∈ Finset.univ.erase i, read j s l) =
      (1 - ϑ) * R.pathUseful (w k) (attendedMode j) i s -
        ϑ * R.pathRest (w k) (attendedMode j) i s
    rw [hr]
    rfl
  have hac (j : Fin N) : ∀ k < K, AbsolutelyContinuousOnInterval (G j k) (e k) (e (k + 1)) := by
    intro k hk
    have hac := R.path_ac hreg hψ (hw k hk)
      (fun s hs ↦ hwnn k hk s (by rwa [uIcc_of_le (hlt k).le] at hs)) (attendedMode_binary j)
      (hpos k) (hlt k).le ((emono (show k + 1 ≤ K by omega)).trans hK)
    exact ((hac.1 i).const_mul (1 - ϑ)).fun_sub ((hac.2 i).const_mul ϑ)
  have hid (j : Fin N) := accumulated_identity e he0 hlt (G j) (S j) (hac j) (hagree j)
  have hderiv (j : Fin N) : ∀ k < K, ∀ᵐ s, s ∈ Icc (e k) (e (k + 1)) →
      deriv (S j) s ≤ deriv (G j k) s ∧ deriv (G j k) s ≤ deriv (S j) s := by
    intro k hk
    filter_upwards [ae_ne_point (e k), ae_ne_point (e (k + 1))] with s h1 h2 hs
    have hs' : s ∈ Ioo (e k) (e (k + 1)) := ⟨lt_of_le_of_ne hs.1 (Ne.symm h1),
      lt_of_le_of_ne hs.2 h2⟩
    have heq : deriv (G j k) s = deriv (S j) s := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with r hr
      exact (hagree j k hk r hr).symm
    rw [heq]
    exact ⟨le_rfl, le_rfl⟩
  have hb (j : Fin N) := actual_accumulate e he0 hlt (S j) (G j) (deriv (S j)) (deriv (S j))
    (hid j).1 (hid j).1 (jout j) (jout j) (jin j) (jin j) (hac j) (hagree j) (hderiv j)
    (fun k _ ↦ ⟨le_rfl, le_rfl⟩) (fun k _ _ ↦ ⟨le_rfl, le_rfl⟩)
  have htest (j : Fin N) (t : ℝ) : need < target j t ↔ 0 < S j t := by
    have hJ : ∀ l, 0 ≤ read j t l := fun _ ↦ d.transform.nonneg _
    change need < normalizedTarget d.activity.σ d.activity.g (read j t) i ↔ _
    rw [target_reserve_iff d.activity.σ_pos _ hJ i hn, ← sub_pos]
  refine ⟨fun j ↦ (hid j).1, fun k hk t ht j ↦ ?_, fun k hk0 hkK j ↦ ?_, htest,
    fun t Q hQ ↦ ?_⟩
  · exact le_antisymm ((hb j).1 k hk t ht).2 ((hb j).1 k hk t ht).1
  · exact le_antisymm ((hb j).2 k hk0 hkK).2 ((hb j).2 k hk0 hkK).1
  · rw [Finset.lt_sup'_iff]
    exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, (htest j t).mp h⟩,
      fun ⟨j, hj, h⟩ ↦ ⟨j, hj, (htest j t).mpr h⟩⟩

/-- For any case of noise. At the constant case this theorem is
`result_11_13_clause_6_actual_log`. -/
theorem result_11_13_clause_6_actual_log_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i j : Fin N)
    {need : ℝ} (hn : 0 < need)
    (hq1 : experiment.data.toPhysicalNoiseData.data.activity.g + need < 1)
    {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1)) (hK : e K ≤ H)
    (w : ℕ → ℝ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (world : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s)
    (hpos : ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)), 0 < R.pathUseful (w k) (attendedMode j) i t) :
    let d := experiment.data.toPhysicalNoiseData.data
    let ϑ := d.activity.g + need
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let read := fun (s : ℝ) ↦ assembledInputs d (R.input s) (attendedMode j) (st s)
    let target := fun (s : ℝ) ↦ normalizedTarget d.activity.σ d.activity.g (read s) i
    let ℓ := fun (s : ℝ) ↦ Real.log ((1 - ϑ) * read s i /
      (ϑ * (d.activity.σ + ∑ l ∈ Finset.univ.erase i, read s l)))
    let Jk := fun (k : ℕ) ↦ R.pathUseful (w k) (attendedMode j) i
    let Hk := fun (k : ℕ) ↦ R.pathRest (w k) (attendedMode j) i
    let Gl := fun (k : ℕ) (t : ℝ) ↦ Real.log ((1 - ϑ) * Jk k t / (ϑ * Hk k t))
    let jout := fun (m : ℕ) ↦ Gl m (e m) - ℓ (e m)
    let jin := fun (m : ℕ) ↦ ℓ (e m) - Gl (m - 1) (e m)
    let Lacc := fun (kA kB : ℕ) (t : ℝ) ↦ ℓ 0 + (∫ s in (0:ℝ)..t, deriv ℓ s) +
      ∑ m ∈ Finset.range kA, jout m + ∑ m ∈ Finset.Ioc 0 kB, jin m
    IntervalIntegrable (deriv ℓ) volume 0 (e K) ∧
    (∀ k < K, ∀ᵐ s, s ∈ Ioo (e k) (e (k + 1)) →
      deriv ℓ s = deriv (Jk k) s / Jk k s - deriv (Hk k) s / Hk k s) ∧
    (∀ k < K, ∀ t ∈ Ioo (e k) (e (k + 1)), ℓ t = Lacc (k + 1) k t) ∧
    (∀ k, 0 < k → k ≤ K → ℓ (e k) = Lacc k k (e k)) ∧
    (∀ t, 0 < read t i → (need < target t ↔ 0 < ℓ t)) := by
  intro d ϑ st read target ℓ Jk Hk Gl jout jin Lacc
  have hreg := experiment.data.toPhysicalNoiseData.regular
  have hψ : LipschitzOnBalls experiment.data.toPhysicalNoiseData.data.transform.ψ univ :=
    experiment.admission.transform_bounded_lipschitz
  have emono : Monotone e := monotone_nat_of_le_succ fun k ↦ (hlt k).le
  have hepos : ∀ k, 0 ≤ e k := fun k ↦ he0 ▸ emono (Nat.zero_le k)
  have hϑ : 0 < ϑ := add_pos d.activity.g_pos hn
  have hHσ : ∀ k t, d.activity.σ ≤ Hk k t := fun k t ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ d.transform.nonneg _)
  have hacJH (k : ℕ) (hk : k < K) := R.path_ac hreg hψ (hw k hk)
    (fun s hs ↦ hwnn k hk s (by rwa [uIcc_of_le (hlt k).le] at hs)) (attendedMode_binary j)
    (hepos k) (hlt k).le ((emono (show k + 1 ≤ K by omega)).trans hK)
  have hlog (k : ℕ) (hk : k < K) := log_reserve_ac (hlt k).le d.activity.σ_pos hϑ hq1
    ((hacJH k hk).1 i) ((hacJH k hk).2 i) (hpos k hk) (fun t _ ↦ hHσ k t)
  have hagree : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), ℓ s = Gl k s := by
    intro k hk s hs
    have hr : read s = assembledInputs d (w k s) (attendedMode j) (st s) := by
      simp only [read, world k hk s hs]
    change Real.log ((1 - ϑ) * read s i / (ϑ * (d.activity.σ +
      ∑ l ∈ Finset.univ.erase i, read s l))) =
      Real.log ((1 - ϑ) * R.pathUseful (w k) (attendedMode j) i s /
        (ϑ * R.pathRest (w k) (attendedMode j) i s))
    rw [hr]
    rfl
  have hid := accumulated_identity e he0 hlt Gl ℓ (fun k hk ↦ (hlog k hk).1) hagree
  have hderiv : ∀ k < K, ∀ᵐ s, s ∈ Icc (e k) (e (k + 1)) →
      deriv ℓ s ≤ deriv (Gl k) s ∧ deriv (Gl k) s ≤ deriv ℓ s := by
    intro k hk
    filter_upwards [ae_ne_point (e k), ae_ne_point (e (k + 1))] with s h1 h2 hs
    have hs' : s ∈ Ioo (e k) (e (k + 1)) := ⟨lt_of_le_of_ne hs.1 (Ne.symm h1),
      lt_of_le_of_ne hs.2 h2⟩
    have heq : deriv (Gl k) s = deriv ℓ s := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with r hr
      exact (hagree k hk r hr).symm
    rw [heq]
    exact ⟨le_rfl, le_rfl⟩
  have hb := actual_accumulate e he0 hlt ℓ Gl (deriv ℓ) (deriv ℓ) hid.1 hid.1 jout jout jin jin
    (fun k hk ↦ (hlog k hk).1) hagree hderiv (fun k _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun k _ _ ↦ ⟨le_rfl, le_rfl⟩)
  refine ⟨hid.1, fun k hk ↦ ?_, fun k hk t ht ↦ le_antisymm (hb.1 k hk t ht).2 (hb.1 k hk t ht).1,
    fun k hk0 hkK ↦ le_antisymm (hb.2 k hk0 hkK).2 (hb.2 k hk0 hkK).1, fun t ht ↦ ?_⟩
  · filter_upwards [((hacJH k hk).1 i).ae_differentiableAt,
      ((hacJH k hk).2 i).ae_differentiableAt] with s h1 h2 hs
    have hsI : s ∈ uIcc (e k) (e (k + 1)) := by
      rw [uIcc_of_le (hlt k).le]; exact ⟨hs.1.le, hs.2.le⟩
    have hd := (hlog k hk).2.1 s ⟨hs.1.le, hs.2.le⟩ (h1 hsI) (h2 hsI)
    have heq : ℓ =ᶠ[𝓝 s] Gl k := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      exact hagree k hk r hr
    rw [heq.deriv_eq]
    exact hd.deriv
  · exact (result_11_13_clause_6_general experiment (Γ := Unit) (fun _ _ ↦ R.input t)
      (fun _ _ ↦ attendedMode j) (fun _ _ ↦ st t) i hn hq1).2.1 () t ht

/-- For any case of noise. At the constant case this theorem is `result_11_12_clause_2_events`. -/
theorem result_11_12_clause_2_events_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N)
    {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1)) (hK : e K ≤ H)
    (w : ℕ → ℝ → Fin N → ℝ) (q : ℕ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (fixed : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s ∧ R.mode s = q k) :
    let d := experiment.data.toPhysicalNoiseData.data
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let Iref := fun s ↦ rawInput (fun j ↦ d.drive (R.input s j) (R.mode s j) (mindValue (st s) j))
      (fun j ↦ d.residue (mindTrace (st s) j)) (mindRelation (st s)) (mindActivity (st s)) i
    let G := fun (k : ℕ) (t : ℝ) ↦ R.pathInput (w k) (q k) i t
    IntervalIntegrable (deriv Iref) volume 0 (e K) ∧
    ∀ k < K, ∀ t ∈ Ioo (e k) (e (k + 1)),
      Iref t = G 0 0 + (∫ s in (0:ℝ)..t, deriv Iref s) +
        ∑ m ∈ Finset.Ioc 0 k, (G m (e m) - G (m - 1) (e m)) := by
  intro d st Iref G
  have hreg := experiment.data.toPhysicalNoiseData.regular
  have emono : Monotone e := monotone_nat_of_le_succ fun k ↦ (hlt k).le
  have hpos : ∀ k, 0 ≤ e k := fun k ↦ he0 ▸ emono (Nat.zero_le k)
  have hagree : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), Iref s = G k s := by
    intro k hk s hs
    change rawInput _ _ _ _ i = R.pathInput (w k) (q k) i s
    unfold LearningReference.pathInput
    rw [(fixed k hk s hs).1, (fixed k hk s hs).2]
  have hacc := accumulated_identity e he0 hlt G Iref (fun k hk ↦ by
      obtain ⟨s0, hs0⟩ : (Ioo (e k) (e (k + 1))).Nonempty := nonempty_Ioo.mpr (hlt k)
      have hs0H : s0 ∈ Icc 0 (H : ℝ) := ⟨(hpos k).trans hs0.1.le,
        hs0.2.le.trans ((emono (show k + 1 ≤ K by omega)).trans hK)⟩
      have hq : ∀ j, q k j ∈ ({0, 1} : Set ℝ) := (fixed k hk s0 hs0).2 ▸ R.mode_binary s0 hs0H
      exact R.pathInput_ac hreg (hw k hk) (fun s hs ↦ hwnn k hk s
        (by rwa [uIcc_of_le (hlt k).le] at hs)) hq i (hpos k) (hlt k).le
        ((emono (show k + 1 ≤ K by omega)).trans hK))
    hagree
  refine ⟨hacc.1, fun k hk t ht ↦ ?_⟩
  rw [hagree k hk t ht]
  exact hacc.2 k hk t ⟨ht.1.le, ht.2.le⟩

/-- For any case of noise. At the constant case this theorem is `result_11_13_clause_6_log`. -/
theorem result_11_13_clause_6_log_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i j : Fin N)
    {need : ℝ} (hn : 0 < need)
    (hq1 : experiment.data.toPhysicalNoiseData.data.activity.g + need < 1)
    {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1)) (hK : e K ≤ H)
    (w : ℕ → ℝ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (world : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s)
    (hpos : ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)), 0 < R.pathUseful (w k) (attendedMode j) i t) :
    let d := experiment.data.toPhysicalNoiseData.data
    let ϑ := d.activity.g + need
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let read := fun (s : ℝ) ↦ assembledInputs d (R.input s) (attendedMode j) (st s)
    let target := fun (s : ℝ) ↦ normalizedTarget d.activity.σ d.activity.g (read s) i
    let ℓ := fun (s : ℝ) ↦ Real.log ((1 - ϑ) * read s i /
      (ϑ * (d.activity.σ + ∑ l ∈ Finset.univ.erase i, read s l)))
    let targetk := fun (k : ℕ) (s : ℝ) ↦ normalizedTarget d.activity.σ d.activity.g
      (assembledInputs d (w k s) (attendedMode j) (st s)) i
    let Jk := fun (k : ℕ) ↦ R.pathUseful (w k) (attendedMode j) i
    let Hk := fun (k : ℕ) ↦ R.pathRest (w k) (attendedMode j) i
    let Gl := fun (k : ℕ) (t : ℝ) ↦ Real.log ((1 - ϑ) * Jk k t / (ϑ * Hk k t))
    let Lacc := fun (k : ℕ) (t : ℝ) ↦ Gl 0 0 + (∫ s in (0:ℝ)..t, deriv ℓ s) +
      ∑ m ∈ Finset.Ioc 0 k, (Gl m (e m) - Gl (m - 1) (e m))
    IntervalIntegrable (deriv ℓ) volume 0 (e K) ∧
    (∀ k < K, ∀ᵐ s, s ∈ Ioo (e k) (e (k + 1)) →
      deriv ℓ s = deriv (Jk k) s / Jk k s - deriv (Hk k) s / Hk k s) ∧
    ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)), Gl k t = Lacc k t ∧
      (need < targetk k t ↔ 0 < Lacc k t) ∧
      (R.input t = w k t → ℓ t = Gl k t ∧ target t = targetk k t) := by
  intro d ϑ st read target ℓ targetk Jk Hk Gl Lacc
  have hreg := experiment.data.toPhysicalNoiseData.regular
  have hψ : LipschitzOnBalls experiment.data.toPhysicalNoiseData.data.transform.ψ univ :=
    experiment.admission.transform_bounded_lipschitz
  have emono : Monotone e := monotone_nat_of_le_succ fun k ↦ (hlt k).le
  have hepos : ∀ k, 0 ≤ e k := fun k ↦ he0 ▸ emono (Nat.zero_le k)
  have hϑ : 0 < ϑ := add_pos d.activity.g_pos hn
  have hHσ : ∀ k t, d.activity.σ ≤ Hk k t := fun k t ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ d.transform.nonneg _)
  have hacJH (k : ℕ) (hk : k < K) := R.path_ac hreg hψ (hw k hk)
    (fun s hs ↦ hwnn k hk s (by rwa [uIcc_of_le (hlt k).le] at hs)) (attendedMode_binary j)
    (hepos k) (hlt k).le ((emono (show k + 1 ≤ K by omega)).trans hK)
  have hlog (k : ℕ) (hk : k < K) := log_reserve_ac (hlt k).le d.activity.σ_pos hϑ hq1
    ((hacJH k hk).1 i) ((hacJH k hk).2 i) (hpos k hk) (fun t _ ↦ hHσ k t)
  have hread (k : ℕ) (s : ℝ) (hs : R.input s = w k s) : ℓ s = Gl k s ∧ target s = targetk k s := by
    have hr : read s = assembledInputs d (w k s) (attendedMode j) (st s) := by
      simp only [read, hs]
    refine ⟨?_, by simp only [target, targetk, hr]⟩
    change Real.log ((1 - ϑ) * read s i / (ϑ * (d.activity.σ +
      ∑ l ∈ Finset.univ.erase i, read s l))) =
      Real.log ((1 - ϑ) * R.pathUseful (w k) (attendedMode j) i s /
        (ϑ * R.pathRest (w k) (attendedMode j) i s))
    rw [hr]
    rfl
  have hagree : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), ℓ s = Gl k s :=
    fun k hk s hs ↦ (hread k s (world k hk s hs)).1
  have hacc := accumulated_identity e he0 hlt Gl ℓ (fun k hk ↦ (hlog k hk).1) hagree
  refine ⟨hacc.1, fun k hk ↦ ?_, fun k hk t ht ↦ ?_⟩
  · filter_upwards [((hacJH k hk).1 i).ae_differentiableAt,
      ((hacJH k hk).2 i).ae_differentiableAt] with s h1 h2 hs
    have hsI : s ∈ uIcc (e k) (e (k + 1)) := by
      rw [uIcc_of_le (hlt k).le]; exact ⟨hs.1.le, hs.2.le⟩
    have hd := (hlog k hk).2.1 s ⟨hs.1.le, hs.2.le⟩ (h1 hsI) (h2 hsI)
    have heq : ℓ =ᶠ[𝓝 s] Gl k := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      exact hagree k hk r hr
    rw [heq.deriv_eq]
    exact hd.deriv
  · have hid : Gl k t = Lacc k t := hacc.2 k hk t ht
    refine ⟨hid, ?_, hread k t⟩
    rw [← hid]
    exact ((result_11_13_clause_6_general experiment (Γ := Unit) (fun _ _ ↦ w k t)
      (fun _ _ ↦ attendedMode j) (fun _ _ ↦ st t) i hn hq1).2.1 () t (hpos k hk t ht))

end
end MindFormal
