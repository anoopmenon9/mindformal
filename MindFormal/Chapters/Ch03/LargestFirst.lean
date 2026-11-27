import MindFormal.Run.ScoreCorridor
import MindFormal.Run.OwnCorridor
import MindFormal.Chapters.Ch03.ClauseProofs
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
03.12 (C2)–(C8): the largest target acts first, on the actual run, with the exact certificate (C8).
From a fixed start with every link zero (C2), the held targets a_j are constant; the comparison
z_j(t) = a_j(1 − e^{−νt}) reaches h + μ at H for the largest target and stays at most h − μ for
every rival (C3). Up to the first act the run reads the constant input, the box (C4) closes (RP7)
and the focus guard is negative on it (C5), so no focus pulse occurs; the sharp corridor of 02.20
with L_* = 0 then keeps every activity within d₀ + A₀ + A₁b < μ of its comparison (C6)–(C7), on the
event that every innovation stays within b, whose mass is at least (C8) by the per-coordinate
Gaussian bound. On it the rivals never qualify and the largest target qualifies by H.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- 03.12 (C1): the comparison from rest at a constant target a is a(1 − e^{−νt}). -/
theorem expConv_const_zero (ν a t : ℝ) (hν : 0 < ν) :
    expConv ν 0 (fun _ ↦ a) t = a * (1 - Real.exp (-ν * t)) := by
  rw [expConv_eq]
  have h := expKernel_integral hν t
  have : ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * a =
      (∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w))) * a := intervalIntegral.integral_mul_const _ _
  rw [this, mul_zero, zero_add, ← mul_assoc, h]
  ring

omit [Fintype T] [Fintype Λ] in
/-- 03.12 (C2): with every link of s₀ zero, the inputs at the held state do not depend on the
activities. -/
theorem assembledInputs_heldState_zeroLinks (d : MindDriftData (Fin N) n T Λ)
    (s₀ : MindState (Fin N) n T Λ) (hW : ∀ ℓ k, mindRelation s₀ ℓ k = 0) (u q x : Fin N → ℝ) :
    assembledInputs d u q (heldState s₀ x) = assembledInputs d u q s₀ := by
  funext j
  change d.transform.ψ (d.drive (u j) (q j) (mindValue s₀ j) + d.residue (mindTrace s₀ j) +
    ∑ k, mindRelation s₀ j k * x k) = _
  simp [assembledInputs, rawInput, hW]

/-- IV/V: if the first search defers, every later one does. -/
theorem nativeSchedule_all_none {guard score : ℝ → Fin N → ℝ} {H pause : ℝ}
    (S : NativeSchedule guard score H pause) (h0 : (S.search 0).event = none) :
    ∀ k, (S.search k).event = none := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih => exact S.terminal k ih

/-- IV/V: every event of a native schedule is at or after the first one, which is at or after 0. -/
theorem nativeSchedule_event_after_first {guard score : ℝ → Fin N → ℝ} {H pause : ℝ}
    (S : NativeSchedule guard score H pause) {m : ℕ} {s : ℝ} {i : Fin N}
    (hm : (S.search m).event = some (s, i)) :
    ∃ p : ℝ × Fin N, (S.search 0).event = some p ∧ 0 ≤ p.1 ∧ p.1 ≤ s := by
  cases h0 : (S.search 0).event with
  | none => rw [nativeSchedule_all_none S h0 m] at hm; cases hm
  | some p =>
    have hat := (S.search 0).attained p.1 p.2 h0
    rw [S.initial_release] at hat
    refine ⟨p, rfl, hat.1, ?_⟩
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · subst hm0
      rw [h0] at hm
      exact le_of_eq (Prod.ext_iff.mp (Option.some.inj hm)).1
    · have := native_event_separated S hm0 (show (S.search 0).event = some (p.1, p.2) from h0) hm
      linarith [S.positive_pause]

/-- 03.12 (C3): the margin μ is positive, the horizon H positive, the largest target's comparison
reaches h + μ at H, and every rival's comparison stays at most h − μ through H. -/
theorem c3_margins {ν aS h γ μ H : ℝ} (hν : 0 < ν) (hh : 0 < h) (hstar : h < aS) (hγ : 0 < γ)
    (hγle : γ ≤ aS) (hμ : μ = min (h * γ / (2 * aS - γ)) ((aS - h) / 2))
    (hH : H = Real.log (aS / (aS - h - μ)) / ν) :
    0 < μ ∧ 0 < H ∧ aS * (1 - Real.exp (-ν * H)) = h + μ ∧
      ∀ aj, 0 ≤ aj → aj ≤ aS - γ → ∀ t ∈ Icc 0 H, aj * (1 - Real.exp (-ν * t)) ≤ h - μ := by
  have haS : 0 < aS := by linarith
  have hμpos : 0 < μ := by
    rw [hμ]
    apply lt_min
    · apply div_pos (mul_pos hh hγ); linarith
    · linarith
  have hμle1 : μ ≤ h * γ / (2 * aS - γ) := by rw [hμ]; exact min_le_left _ _
  have hμle2 : μ ≤ (aS - h) / 2 := by rw [hμ]; exact min_le_right _ _
  have hden : 0 < aS - h - μ := by linarith
  have hratio : 1 < aS / (aS - h - μ) := by rw [one_lt_div hden]; linarith
  have hHpos : 0 < H := by rw [hH]; exact div_pos (Real.log_pos hratio) hν
  have hexpH : Real.exp (-ν * H) = (aS - h - μ) / aS := by
    rw [hH, show -ν * (Real.log (aS / (aS - h - μ)) / ν) = -Real.log (aS / (aS - h - μ)) by
      field_simp, Real.exp_neg, Real.exp_log (by positivity)]
    rw [inv_div]
  refine ⟨hμpos, hHpos, ?_, fun aj haj hajle t ht ↦ ?_⟩
  · rw [hexpH]; field_simp; ring
  · have he : Real.exp (-ν * H) ≤ Real.exp (-ν * t) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.2])
    have he1 : Real.exp (-ν * H) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := mul_pos hν hHpos; linarith only [this])
    have h1 : aj * (1 - Real.exp (-ν * t)) ≤ aj * (1 - Real.exp (-ν * H)) :=
      mul_le_mul_of_nonneg_left (by linarith) haj
    have h2 : aj * (1 - Real.exp (-ν * H)) ≤ (aS - γ) * (1 - Real.exp (-ν * H)) :=
      mul_le_mul_of_nonneg_right hajle (by linarith)
    have h3 : (aS - γ) * (1 - Real.exp (-ν * H)) = (aS - γ) * (h + μ) / aS := by
      rw [hexpH]; field_simp; ring
    have hk : μ * (2 * aS - γ) ≤ h * γ := by
      have := mul_le_mul_of_nonneg_right hμle1 (show (0 : ℝ) ≤ 2 * aS - γ by linarith)
      rwa [div_mul_cancel₀ _ (by linarith)] at this
    have h4 : (aS - γ) * (h + μ) / aS ≤ h - μ := by
      rw [div_le_iff₀ haS]
      nlinarith
    linarith

/-- 03.12 (C8): the union bound over the coordinates with a nonzero row is at least the certificate
over the coordinates with a nonzero norm bound. -/
theorem c8_certificate_le {D J' : Type*} [Fintype D] (M : D → J' → ℝ) [Fintype J']
    (G : D → ℝ) (hG : ∀ c, Real.sqrt (loadNormSq (M c)) ≤ G c) (b H : ℝ) :
    excursionCertificate b H G ≤ 1 - min 1 (0 + ∑ c ∈ Finset.univ.filter (fun c ↦ M c ≠ 0),
      2 * Real.exp (-(b ^ 2 / (2 * G c ^ 2 * H)))) := by
  classical
  have hsub : Finset.univ.filter (fun c ↦ M c ≠ 0) ⊆ Finset.univ.filter (fun c ↦ G c ≠ 0) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    intro hG0
    have hn : loadNormSq (M c) ≠ 0 := fun h0 ↦
      hc (funext fun j ↦ eq_zero_of_loadNormSq_eq_zero h0 j)
    have hp : 0 < Real.sqrt (loadNormSq (M c)) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (loadNormSq_nonneg _) (Ne.symm hn))
    linarith [hG c]
  have hsum : ∑ c ∈ Finset.univ.filter (fun c ↦ M c ≠ 0),
      2 * Real.exp (-(b ^ 2 / (2 * G c ^ 2 * H))) ≤
      2 * ∑ c ∈ Finset.univ.filter (fun c ↦ G c ≠ 0), Real.exp (-(b ^ 2 / (2 * G c ^ 2 * H))) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ ↦ (Real.exp_pos _).le) (by norm_num)
  unfold excursionCertificate
  rw [zero_add]
  rcases le_total 1 (∑ c ∈ Finset.univ.filter (fun c ↦ M c ≠ 0),
      2 * Real.exp (-(b ^ 2 / (2 * G c ^ 2 * H)))) with h1 | h1
  · rw [min_eq_left h1, sub_self]
    exact max_le le_rfl (by linarith)
  · rw [min_eq_right h1]
    exact max_le (by linarith) (by linarith)


/-- 03.12 (C8): the certificate over the coordinates with a nonzero norm bound is at most the mass
left by the union bound over the same coordinates. -/
theorem excursionCertificate_le_event {D : Type*} [Fintype D] (G : D → ℝ) (b H : ℝ) :
    excursionCertificate b H G ≤ 1 - min 1 (0 + ∑ c ∈ Finset.univ.filter (fun c ↦ G c ≠ 0),
      2 * Real.exp (-(b ^ 2 / (2 * G c ^ 2 * H)))) := by
  unfold excursionCertificate
  rw [zero_add, ← Finset.mul_sum]
  rcases le_total 1 (2 * ∑ c ∈ Finset.univ.filter (fun c ↦ G c ≠ 0),
      Real.exp (-(b ^ 2 / (2 * G c ^ 2 * H)))) with h1 | h1
  · rw [min_eq_left h1, sub_self]
    exact max_le le_rfl (by linarith)
  · rw [min_eq_right h1]
    exact max_le (by linarith) le_rfl

/-- 03.12, 03.19: the time of a run's first native act on the horizon, or the horizon when it does
not act by then. -/
def firstActTime (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) : ℝ :=
  match ((G.native H false).search 0).event with | some p => p.1 | none => (H : ℝ)

theorem firstActTime_mem (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) :
    firstActTime G H ∈ Icc (0 : ℝ) H := by
  unfold firstActTime
  cases he : ((G.native H false).search 0).event with
  | none => exact ⟨H.coe_nonneg, le_rfl⟩
  | some p =>
    have hat := ((G.native H false).search 0).attained p.1 p.2 he
    rw [(G.native H false).initial_release] at hat
    exact ⟨hat.1, hat.2.1⟩

theorem firstActTime_before (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (firstActTime G H)) :
    ∀ m s i, (((G.native H false).search m).event = some (s, i)) → t ≤ s := by
  intro m s i hm
  obtain ⟨p, hp0, -, hps⟩ := nativeSchedule_event_after_first (G.native H false) hm
  have : t ≤ p.1 := by simp only [firstActTime, hp0] at ht; exact ht.2
  linarith

theorem firstActTime_of_event (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) {t : ℝ} {j : Fin N}
    (he : ((G.native H false).search 0).event = some (t, j)) : firstActTime G H = t := by
  simp only [firstActTime, he]

/-- 03.12 (C2)–(C8), THE LARGEST TARGET ACTS FIRST ON AN EVENT, for any case of noise. With the
conditions of `largest_first_C8`, on any event on which every coordinate's innovation stays below
b through H, the first native act is j* by H. -/
theorem largest_first_C8_of_event {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
    (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (s0 : PhysicalState N n T Λ) (hstart : ∀ z, experiment.start.state z = s0)
    (u : Fin N → ℝ) (jstar : Fin N) {H : ℝ≥0} {h γ μ d0 KW Kv LD LR Lψ R lam b A0 A1 : ℝ}
    (a : Fin N → ℝ)
    (hW0 : ∀ ℓ k, mindRelation s0.val ℓ k = 0)
    (ha : ∀ j, a j = normalizedTarget experiment.data.toPhysicalNoiseData.data.activity.σ
      experiment.data.toPhysicalNoiseData.data.activity.g
      (assembledInputs experiment.data.toPhysicalNoiseData.data u 0 s0.val) j)
    (hμ : μ = min (h * γ / (2 * a jstar - γ)) ((a jstar - h) / 2))
    (hH : (H : ℝ) = Real.log (a jstar / (a jstar - h - μ)) /
      experiment.data.toPhysicalNoiseData.data.activity.ν)
    (hinput : ∀ z, ∀ t ∈ Icc (0 : ℝ) H, (∀ m s i,
      (((experiment.data.toPhysicalNoiseData.globalData z).native H false).search m).event =
        some (s, i) → t ≤ s) →
      (experiment.data.toPhysicalNoiseData.globalData z).input t = u)
    (hout : experiment.data.toPhysicalNoiseData.reads.outputs jstar = true)
    (hstar : h < a jstar) (hγ : 0 < γ) (hγle : γ ≤ a jstar)
    (hgap : ∀ j, j ≠ jstar → experiment.data.toPhysicalNoiseData.reads.outputs j = true →
      a j ≤ a jstar - γ)
    (hx0 : ∀ i, mindActivity s0.val i ≤ d0) (hd0h : d0 < h)
    (hR1 : 1 ≤ R) (hr0 : ∀ i l, mindTrace s0.val i l ≤ R)
    (hread : ∀ y : PhysicalState N n T Λ, InCorridorBox s0.val 1 R 1 1 y.val → ∀ i,
      (0 ≤ experiment.data.toPhysicalNoiseData.reads.guards false y i ↔
        experiment.data.toPhysicalNoiseData.reads.outputs i = true ∧
          h ≤ mindActivity y.val i))
    (hC5 : ∀ y : PhysicalState N n T Λ, InCorridorBox s0.val 1 R 1 1 y.val → ∀ i,
      experiment.data.toPhysicalNoiseData.reads.attention (physicalReadState i y) <
        experiment.data.toPhysicalNoiseData.reads.attentionBar)
    (hKW0 : 0 ≤ KW) (hKv0 : 0 ≤ Kv)
    (hKW : ∀ s, InCorridorBox s0.val 1 R 1 1 s → ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i j, |assembledDrift experiment.data.toPhysicalNoiseData.data u q s (.inl (i, j))| ≤ KW)
    (hKv : ∀ s, InCorridorBox s0.val 1 R 1 1 s → ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i b τ, |assembledDrift experiment.data.toPhysicalNoiseData.data u q s
        (.inr (.inr (.inl (i, b, τ))))| ≤ Kv)
    (hKWH : KW * H ≤ 1 / 2) (hKvH : Kv * H ≤ 1 / 2)
    (hLD : ∀ (ℓ : Fin N) (v : Fin n → T → ℝ), (∀ b τ, |v b τ - mindValue s0.val ℓ b τ| ≤ 1) →
      |experiment.data.toPhysicalNoiseData.data.drive (u ℓ) 0 v -
        experiment.data.toPhysicalNoiseData.data.drive (u ℓ) 0 (mindValue s0.val ℓ)| ≤
        LD * ‖v - mindValue s0.val ℓ‖)
    (hLR : ∀ (ℓ : Fin N) (r : Λ → ℝ), (∀ l, 0 ≤ r l ∧ r l ≤ R) →
      |experiment.data.toPhysicalNoiseData.data.residue r -
        experiment.data.toPhysicalNoiseData.data.residue (mindTrace s0.val ℓ)| ≤
        LR * ‖r - mindTrace s0.val ℓ‖)
    (hLψ : ∀ s s' (q q' : Fin N → ℝ), InCorridorBox s0.val 1 R 1 1 s →
      InCorridorBox s0.val 1 R 1 1 s' → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      (∀ i, q' i ∈ ({0, 1} : Set ℝ)) → ∀ ℓ,
      |experiment.data.toPhysicalNoiseData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalNoiseData.data u q s ℓ) -
        experiment.data.toPhysicalNoiseData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalNoiseData.data u q' s' ℓ)| ≤
        Lψ * |corridorRaw experiment.data.toPhysicalNoiseData.data u q s ℓ -
          corridorRaw experiment.data.toPhysicalNoiseData.data u q' s' ℓ|)
    (hLD0 : 0 ≤ LD) (hLR0 : 0 ≤ LR) (hLψ0 : 0 ≤ Lψ)
    (hlam0 : 0 ≤ lam) (hlam : ∀ l, experiment.data.toPhysicalNoiseData.data.rate l ≤ lam)
    (hA0 : A0 = (Fintype.card (Fin N) : ℝ) * Lψ /
      experiment.data.toPhysicalNoiseData.data.activity.σ * H *
        (LD * Kv + LR * lam * R + (Fintype.card (Fin N) : ℝ) * KW))
    (hA1 : A1 = 2 + (Fintype.card (Fin N) : ℝ) * Lψ /
      experiment.data.toPhysicalNoiseData.data.activity.σ *
        (LD + (Fintype.card (Fin N) : ℝ)))
    (hC6 : d0 + A0 < μ) (hb : 0 < b)
    (hbg : b ≤ experiment.data.toPhysicalNoiseData.data.activity.g / 4)
    (hbμ : b ≤ (μ - d0 - A0) / (2 * A1))
    (good : Set Ω) (hgξ : ∀ z ∈ good,
      ∀ s ∈ Icc (0 : ℝ) (firstActTime (experiment.data.toPhysicalNoiseData.globalData z) H), ∀ c,
        |(experiment.data.toPhysicalNoiseData.globalData z).driver s.toNNReal c| < b) :
    ∀ z ∈ good, ∃ t ≤ (H : ℝ),
        (((experiment.data.toPhysicalNoiseData.globalData z).native H false).search 0).event =
          some (t, jstar) := by
  set S := experiment.data.toPhysicalNoiseData with hSdef
  set d := S.data with hd
  set ν := d.activity.ν with hνdef
  set g := d.activity.g with hgdef
  have hν : 0 < ν := d.activity.ν_pos
  have hastar1 : a jstar < 1 - g := by rw [ha]; exact (assembledTarget_bounds _ _ _ _ _).2
  have ha0 (j : Fin N) : 0 ≤ a j := by rw [ha]; exact (assembledTarget_bounds _ _ _ _ _).1
  have hx0nn (i : Fin N) : 0 ≤ mindActivity s0.val i := s0.property.1 i
  have hh0 : 0 < h := lt_of_le_of_lt (hx0nn jstar) ((hx0 jstar).trans_lt hd0h)
  obtain ⟨hμpos, hHpos, hwin, hriv⟩ := c3_margins hν hh0 hstar hγ hγle hμ hH
  intro z hz
  -- one realization
  set G := S.globalData z with hGdef
  have h0 : G.state 0 = s0.val := by
    rw [physicalGlobal_state_zero]
    change (experiment.start.state z).val = s0.val
    rw [hstart z]
  set Y := G.native H false with hY
  -- the first act's time
  set t1 : ℝ := match (Y.search 0).event with | some p => p.1 | none => (H : ℝ) with ht1def
  have ht1 : t1 ∈ Icc (0 : ℝ) H := by
    simp only [ht1def]
    cases he : (Y.search 0).event with
    | none => exact ⟨H.coe_nonneg, le_rfl⟩
    | some p =>
      have hat := (Y.search 0).attained p.1 p.2 he
      rw [Y.initial_release] at hat
      exact ⟨hat.1, hat.2.1⟩
  have hbefore (t : ℝ) (ht : t ∈ Icc (0 : ℝ) t1) :
      ∀ m s i, (Y.search m).event = some (s, i) → t ≤ s := by
    intro m s i hm
    obtain ⟨p, hp0, -, hps⟩ := nativeSchedule_event_after_first Y hm
    have : t ≤ p.1 := by simp only [ht1def, hp0] at ht; exact ht.2
    linarith
  have hinp : ∀ t ∈ Icc (0 : ℝ) t1, G.input t ∈ ({u} : Set (Fin N → ℝ)) := fun t ht ↦
    hinput z t ⟨ht.1, ht.2.trans ht1.2⟩ (hbefore t ht)
  have hξ : ∀ s ∈ Icc (0 : ℝ) t1, ∀ c, |G.driver s.toNNReal c| ≤ b :=
    fun s hs c ↦ (hgξ z hz s hs c).le
  have hcx : ∀ i, max (mindActivity (G.state 0) i) (1 - g) + 2 * b ≤ 1 := by
    intro i
    have hxi : mindActivity (G.state 0) i ≤ 1 - g := by
      rw [h0]; linarith [hx0 i]
    rw [max_eq_right hxi]
    linarith
  have hbox0 : ∀ s, InCorridorBox (G.state 0) 1 R 1 1 s → InCorridorBox s0.val 1 R 1 1 s := by
    intro s hs; rwa [h0] at hs
  have hKW' : ∀ s, InCorridorBox (G.state 0) 1 R 1 1 s → ∀ u' q : Fin N → ℝ, 0 ≤ u' →
      u' ∈ ({u} : Set (Fin N → ℝ)) → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i j, |assembledDrift G.data u' q s (.inl (i, j))| ≤ KW := by
    intro s hs u' q _ hu' hq
    rw [Set.mem_singleton_iff.mp hu']
    exact hKW s (hbox0 s hs) q hq
  have hKv' : ∀ s, InCorridorBox (G.state 0) 1 R 1 1 s → ∀ u' q : Fin N → ℝ, 0 ≤ u' →
      u' ∈ ({u} : Set (Fin N → ℝ)) → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i b τ, |assembledDrift G.data u' q s (.inr (.inr (.inl (i, b, τ))))| ≤ Kv := by
    intro s hs u' q _ hu' hq
    rw [Set.mem_singleton_iff.mp hu']
    exact hKv s (hbox0 s hs) q hq
  have hcW : KW * H + b < 1 := by linarith
  have hcv : Kv * H + b < 1 := by linarith
  have hr0' : ∀ i l, mindTrace (G.state 0) i l ≤ R := by rw [h0]; exact hr0
  have hbox := G.box_closure (t1 := t1) (H := H) ht1.2 hR1 hr0' hlam hKW0 hKv0
    hinp hKW' hKv' (fun s hs i ↦ hξ s hs _) (fun s hs i j ↦ hξ s hs _)
    (fun s hs i b τ ↦ hξ s hs _) hcW hcv hcx
  -- no focus pulse before the first act
  have hpulse : ∀ t ∈ Icc (0 : ℝ) t1, G.pulse t = 0 := by
    intro t ht
    funext i
    rw [physicalGlobal_native_focus_field G H t ⟨ht.1, ht.2.trans ht1.2⟩ i]
    unfold nativeFocusPulse
    split_ifs with hP
    swap
    · rfl
    exfalso
    obtain ⟨m, s, hm, hst, -⟩ := hP
    have hat := ((G.native H true).search m).attained s i hm
    obtain ⟨p, -, hp0, hps⟩ := nativeSchedule_event_after_first (G.native H true) hm
    have hbs := (hbox s ⟨hp0.trans hps, hst.trans ht.2⟩).1
    have hC := hC5 (G.realPath s) (hbox0 _ hbs) i
    have hg := hat.2.2
    change 0 ≤ min (mindActivity (G.realPath s).val i - S.reads.awarenessBar)
      (S.reads.attention (physicalReadState i (G.realPath s)) - S.reads.attentionBar) at hg
    have := min_le_right (mindActivity (G.realPath s).val i - S.reads.awarenessBar)
      (S.reads.attention (physicalReadState i (G.realPath s)) - S.reads.attentionBar)
    linarith
  -- the comparison from rest and the corridor up to the first act
  have hu0 : 0 ≤ u := by
    have := hinp 0 ⟨le_rfl, ht1.1⟩
    rw [Set.mem_singleton_iff] at this
    rw [← this]; exact G.input_nonneg 0
  set xb : ℝ → Fin N → ℝ := fun t j ↦ a j * (1 - Real.exp (-ν * t)) with hxbdef
  have hheldT (j : Fin N) : G.heldTarget (fun _ ↦ u) (fun _ ↦ 0) xb j = fun _ ↦ a j := by
    funext w
    unfold PhysicalGlobalData.heldTarget
    rw [h0, assembledInputs_heldState_zeroLinks _ s0.val hW0, ha]
    rfl
  have hzero_on (f : ℝ → ℝ) (hf : ∀ w ∈ Icc (0 : ℝ) t1, f w = 0) :
      IntervalIntegrable f volume 0 t1 := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr ?_
    rw [uIoc_of_le ht1.1]
    intro w hw
    exact (hf w ⟨hw.1.le, hw.2⟩).symm
  have hui0 (w : ℝ) (hw : w ∈ Icc (0 : ℝ) t1) : ‖G.input w - u‖ = 0 := by
    rw [Set.mem_singleton_iff.mp (hinp w hw), sub_self, norm_zero]
  have hqi0 (w : ℝ) (hw : w ∈ Icc (0 : ℝ) t1) : ‖G.pulse w - 0‖ = 0 := by
    rw [hpulse w hw, sub_self, norm_zero]
  have hΔ0 (f : ℝ → ℝ) (hf : ∀ w ∈ Icc (0 : ℝ) t1, f w = 0) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) t1) :
      ν * ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * f w ≤ 0 := by
    have : ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * f w = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun w hw ↦ by
        rw [uIcc_of_le ht.1] at hw
        simp only [hf w ⟨hw.1, hw.2.trans ht.2⟩, mul_zero])]
      simp
    rw [this, mul_zero]
  have hcorr := G.sharp_corridor (t1 := t1) (H := H) (Ureg := {u}) (Lu := 0) (Lq := 0)
    (Lv := LD) (LR := LR) (Lψ := Lψ) (Δu := 0) (Δq := 0) (d0 := d0) (ϖx := b) (ϖW := b) (ϖv := b)
    (ht1H := ht1.2) (hXr := hR1) (hr0 := hr0') (hlam0 := hlam0) (hlam := hlam) (hKW0 := hKW0)
    (hKv0 := hKv0) (hϖx0 := hb.le) (hϖW0 := hb.le) (hϖv0 := hb.le) (hU := hinp) (hKW := hKW')
    (hKv := hKv') (hξx := fun s hs i ↦ hξ s hs _) (hξW := fun s hs i j ↦ hξ s hs _)
    (hξv := fun s hs i b τ ↦ hξ s hs _) (hcW := hcW) (hcv := hcv) (hcx := hcx)
    (ub := fun _ ↦ u) (qb := fun _ ↦ 0) (xb0 := 0) (xb := xb)
    (hub := fun _ _ ↦ ⟨hu0, rfl⟩) (hqb := fun _ _ _ ↦ by simp)
    (hxb0 := fun _ ↦ ⟨le_rfl, by
      change max (0 : ℝ) (1 - g) ≤ 1
      rw [max_le_iff]; constructor <;> linarith [d.activity.g_pos]⟩)
    (hTbi := fun j ↦ by rw [hheldT j]; exact intervalIntegrable_const)
    (hxb := fun t ht j ↦ by
      rw [hheldT j]
      change a j * (1 - Real.exp (-ν * t)) = expConv ν 0 (fun _ ↦ a j) t
      rw [expConv_const_zero ν (a j) t hν])
    (hd0 := fun i ↦ by
      rw [h0]; change |mindActivity s0.val i - 0| ≤ d0
      rw [sub_zero, abs_of_nonneg (hx0nn i)]; exact hx0 i)
    (hLD := fun w hw ℓ v hv ↦ by
      rw [Set.mem_singleton_iff.mp (hinp w hw), hpulse w hw]
      simp only [Pi.zero_apply, sub_self, abs_zero, mul_zero, zero_add]
      rw [h0] at hv ⊢
      exact hLD ℓ v hv)
    (hLR := fun ℓ r hr ↦ by rw [h0]; exact hLR ℓ r hr)
    (hLψ := fun s s' u1 u2 q q' hs hs' _ hu1 _ hu2 hq hq' ℓ ↦ by
      rw [Set.mem_singleton_iff.mp hu1, Set.mem_singleton_iff.mp hu2]
      exact hLψ s s' q q' (hbox0 s hs) (hbox0 s' hs') hq hq' ℓ)
    (hLu0 := le_rfl) (hLq0 := le_rfl) (hLv0 := hLD0) (hLR0 := hLR0) (hLψ0 := hLψ0)
    (hui := hzero_on _ hui0) (hqi := hzero_on _ hqi0) (hΔu := hΔ0 _ hui0) (hΔq := hΔ0 _ hqi0)
  -- the corridor's error is below μ
  have hNc : (0 : ℝ) ≤ (Fintype.card (Fin N) : ℝ) := Nat.cast_nonneg _
  have hσ : 0 < d.activity.σ := d.activity.σ_pos
  have hLT0 : 0 ≤ (Fintype.card (Fin N) : ℝ) * Lψ / d.activity.σ := by positivity
  have hHnn : (0 : ℝ) ≤ H := H.coe_nonneg
  have hR0 : 0 ≤ R := by linarith
  have he1 : Real.exp (-ν * H) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := mul_nonneg hν.le hHnn; linarith only [this])
  have he0 : 0 ≤ 1 - Real.exp (-ν * H) := by linarith
  have hP0 : 0 ≤ LD * (Kv * H + b) + LR * min R (lam * R * H) +
      (Fintype.card (Fin N) : ℝ) * (KW * H + b) := by
    have : 0 ≤ min R (lam * R * H) := le_min hR0 (by positivity)
    positivity
  have hPle : (LD * (Kv * H + b) + LR * min R (lam * R * H) +
      (Fintype.card (Fin N) : ℝ) * (KW * H + b)) * (1 - Real.exp (-ν * H)) ≤
      (LD * Kv + LR * lam * R + (Fintype.card (Fin N) : ℝ) * KW) * H +
        (LD + (Fintype.card (Fin N) : ℝ)) * b := by
    have hmin : LR * min R (lam * R * H) ≤ LR * (lam * R * H) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hLR0
    have h1 := mul_le_mul_of_nonneg_left
      (show 1 - Real.exp (-ν * H) ≤ 1 by linarith only [Real.exp_pos (-ν * H)]) hP0
    linarith only [h1, hmin]
  have hA1pos : 0 < A1 := by rw [hA1]; positivity
  have hA1b : A1 * b ≤ (μ - d0 - A0) / 2 :=
    calc A1 * b ≤ A1 * ((μ - d0 - A0) / (2 * A1)) := mul_le_mul_of_nonneg_left hbμ hA1pos.le
      _ = (μ - d0 - A0) / 2 := by field_simp
  have hbound : ∀ t ∈ Icc (0 : ℝ) t1, ∀ i, |mindActivity (G.state t) i - xb t i| < μ := by
    intro t ht i
    refine lt_of_le_of_lt (hcorr t ht i) ?_
    simp only [h0, hW0, abs_zero, Finset.sum_const_zero, mul_zero, mul_one, add_zero, zero_mul,
      Real.exp_zero]
    change d0 + 2 * b + (Fintype.card (Fin N) : ℝ) * Lψ / d.activity.σ *
      ((LD * (Kv * H + b) + LR * min R (lam * R * H) + (Fintype.card (Fin N) : ℝ) * (KW * H + b)) *
        (1 - Real.exp (-ν * H))) < μ
    have hT : (Fintype.card (Fin N) : ℝ) * Lψ / d.activity.σ * ((LD * (Kv * H + b) +
        LR * min R (lam * R * H) + (Fintype.card (Fin N) : ℝ) * (KW * H + b)) *
          (1 - Real.exp (-ν * H))) ≤ A0 + (A1 - 2) * b := by
      have := mul_le_mul_of_nonneg_left hPle hLT0
      rw [hA0, hA1]
      linarith only [this]
    linarith only [hT, hA1b, hC6]
  -- the act
  have hwinH : xb H jstar = h + μ := hwin
  have hrivals : ∀ t ∈ Icc (0 : ℝ) t1, ∀ j, j ≠ jstar → S.reads.outputs j = true →
      mindActivity (G.state t) j < h := by
    intro t ht j hj hoj
    have h1 := hriv (a j) (ha0 j) (hgap j hj hoj) t ⟨ht.1, ht.2.trans ht1.2⟩
    have h2 := (abs_lt.mp (hbound t ht j)).2
    change mindActivity (G.state t) j - a j * (1 - Real.exp (-ν * t)) < μ at h2
    linarith
  cases he : (Y.search 0).event with
  | none =>
    exfalso
    have ht1H : t1 = H := by simp only [ht1def, he]
    have hH1 : (H : ℝ) ∈ Icc (0 : ℝ) t1 := ⟨hHnn, ht1H.ge⟩
    have hxH := (abs_lt.mp (hbound H hH1 jstar)).1
    have hq : 0 ≤ S.reads.guards false (G.realPath H) jstar := by
      refine (hread (G.realPath H) (hbox0 _ (hbox H hH1).1) jstar).mpr ⟨hout, ?_⟩
      change h ≤ mindActivity (G.state H) jstar
      rw [hwinH] at hxH
      linarith
    obtain ⟨s, j, hsj, -⟩ := native_qualified_by (Y.search 0)
      (by rw [Y.initial_release]; exact ⟨hHnn, le_rfl⟩) jstar hq
    rw [he] at hsj
    cases hsj
  | some p =>
    have hat := (Y.search 0).attained p.1 p.2 he
    rw [Y.initial_release] at hat
    have ht1p : t1 = p.1 := by simp only [ht1def, he]
    have hpI : p.1 ∈ Icc (0 : ℝ) t1 := ⟨hat.1, ht1p.ge⟩
    have hq := (hread (G.realPath p.1) (hbox0 _ (hbox p.1 hpI).1) p.2).mp hat.2.2
    have hj : p.2 = jstar := by
      by_contra hne
      have h1 := hrivals p.1 hpI p.2 hne hq.1
      have h2 : h ≤ mindActivity (G.state p.1) p.2 := hq.2
      linarith only [h1, h2]
    refine ⟨p.1, hat.2.1, ?_⟩
    rw [← hj]


/-- 03.12 (C2)–(C8), THE LARGEST TARGET ACTS FIRST, on the actual run with the exact certificate.
See the module header; `a` are the held targets, `μ` the margin of (C3), `A0` and `A1` the
constants of (C6). -/
theorem largest_first_C8 (experiment : AdmittedExperiment Ω N n T Λ J)
    (s0 : PhysicalState N n T Λ) (hstart : ∀ z, experiment.start.state z = s0)
    (u : Fin N → ℝ) (jstar : Fin N) {H : ℝ≥0} {h γ μ d0 KW Kv LD LR Lψ R lam b A0 A1 : ℝ}
    (a : Fin N → ℝ) (Gd : CoordinateIndex (Fin N) n T Λ → ℝ)
    (hGd : ∀ c, Real.sqrt (loadNormSq (experiment.constant.matrix c)) ≤ Gd c)
    (hW0 : ∀ ℓ k, mindRelation s0.val ℓ k = 0)
    (ha : ∀ j, a j = normalizedTarget experiment.data.toPhysicalBrownianData.data.activity.σ
      experiment.data.toPhysicalBrownianData.data.activity.g
      (assembledInputs experiment.data.toPhysicalBrownianData.data u 0 s0.val) j)
    (hμ : μ = min (h * γ / (2 * a jstar - γ)) ((a jstar - h) / 2))
    (hH : (H : ℝ) = Real.log (a jstar / (a jstar - h - μ)) /
      experiment.data.toPhysicalBrownianData.data.activity.ν)
    (hinput : ∀ z, ∀ t ∈ Icc (0 : ℝ) H, (∀ m s i,
      (((experiment.data.toPhysicalBrownianData.globalData z).native H false).search m).event =
        some (s, i) → t ≤ s) →
      (experiment.data.toPhysicalBrownianData.globalData z).input t = u)
    (hout : experiment.data.toPhysicalBrownianData.reads.outputs jstar = true)
    (hstar : h < a jstar) (hγ : 0 < γ) (hγle : γ ≤ a jstar)
    (hgap : ∀ j, j ≠ jstar → experiment.data.toPhysicalBrownianData.reads.outputs j = true →
      a j ≤ a jstar - γ)
    (hx0 : ∀ i, mindActivity s0.val i ≤ d0) (hd0h : d0 < h)
    (hR1 : 1 ≤ R) (hr0 : ∀ i l, mindTrace s0.val i l ≤ R)
    (hread : ∀ y : PhysicalState N n T Λ, InCorridorBox s0.val 1 R 1 1 y.val → ∀ i,
      (0 ≤ experiment.data.toPhysicalBrownianData.reads.guards false y i ↔
        experiment.data.toPhysicalBrownianData.reads.outputs i = true ∧
          h ≤ mindActivity y.val i))
    (hC5 : ∀ y : PhysicalState N n T Λ, InCorridorBox s0.val 1 R 1 1 y.val → ∀ i,
      experiment.data.toPhysicalBrownianData.reads.attention (physicalReadState i y) <
        experiment.data.toPhysicalBrownianData.reads.attentionBar)
    (hKW0 : 0 ≤ KW) (hKv0 : 0 ≤ Kv)
    (hKW : ∀ s, InCorridorBox s0.val 1 R 1 1 s → ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i j, |assembledDrift experiment.data.toPhysicalBrownianData.data u q s (.inl (i, j))| ≤ KW)
    (hKv : ∀ s, InCorridorBox s0.val 1 R 1 1 s → ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i b τ, |assembledDrift experiment.data.toPhysicalBrownianData.data u q s
        (.inr (.inr (.inl (i, b, τ))))| ≤ Kv)
    (hKWH : KW * H ≤ 1 / 2) (hKvH : Kv * H ≤ 1 / 2)
    (hLD : ∀ (ℓ : Fin N) (v : Fin n → T → ℝ), (∀ b τ, |v b τ - mindValue s0.val ℓ b τ| ≤ 1) →
      |experiment.data.toPhysicalBrownianData.data.drive (u ℓ) 0 v -
        experiment.data.toPhysicalBrownianData.data.drive (u ℓ) 0 (mindValue s0.val ℓ)| ≤
        LD * ‖v - mindValue s0.val ℓ‖)
    (hLR : ∀ (ℓ : Fin N) (r : Λ → ℝ), (∀ l, 0 ≤ r l ∧ r l ≤ R) →
      |experiment.data.toPhysicalBrownianData.data.residue r -
        experiment.data.toPhysicalBrownianData.data.residue (mindTrace s0.val ℓ)| ≤
        LR * ‖r - mindTrace s0.val ℓ‖)
    (hLψ : ∀ s s' (q q' : Fin N → ℝ), InCorridorBox s0.val 1 R 1 1 s →
      InCorridorBox s0.val 1 R 1 1 s' → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      (∀ i, q' i ∈ ({0, 1} : Set ℝ)) → ∀ ℓ,
      |experiment.data.toPhysicalBrownianData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalBrownianData.data u q s ℓ) -
        experiment.data.toPhysicalBrownianData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalBrownianData.data u q' s' ℓ)| ≤
        Lψ * |corridorRaw experiment.data.toPhysicalBrownianData.data u q s ℓ -
          corridorRaw experiment.data.toPhysicalBrownianData.data u q' s' ℓ|)
    (hLD0 : 0 ≤ LD) (hLR0 : 0 ≤ LR) (hLψ0 : 0 ≤ Lψ)
    (hlam0 : 0 ≤ lam) (hlam : ∀ l, experiment.data.toPhysicalBrownianData.data.rate l ≤ lam)
    (hA0 : A0 = (Fintype.card (Fin N) : ℝ) * Lψ /
      experiment.data.toPhysicalBrownianData.data.activity.σ * H *
        (LD * Kv + LR * lam * R + (Fintype.card (Fin N) : ℝ) * KW))
    (hA1 : A1 = 2 + (Fintype.card (Fin N) : ℝ) * Lψ /
      experiment.data.toPhysicalBrownianData.data.activity.σ *
        (LD + (Fintype.card (Fin N) : ℝ)))
    (hC6 : d0 + A0 < μ) (hb : 0 < b)
    (hbg : b ≤ experiment.data.toPhysicalBrownianData.data.activity.g / 4)
    (hbμ : b ≤ (μ - d0 - A0) / (2 * A1)) :
    ∃ good : Set Ω, MeasurableSet good ∧
      excursionCertificate b H Gd ≤ experiment.ground.μ.real good ∧
      ∀ z ∈ good, ∃ t ≤ (H : ℝ),
        (((experiment.data.toPhysicalBrownianData.globalData z).native H false).search 0).event =
          some (t, jstar) := by
  have hν : 0 < experiment.data.toPhysicalBrownianData.data.activity.ν :=
    experiment.data.toPhysicalBrownianData.data.activity.ν_pos
  have hh0 : 0 < h := lt_of_le_of_lt (s0.property.1 jstar) ((hx0 jstar).trans_lt hd0h)
  obtain ⟨-, hHpos, -, -⟩ := c3_margins hν hh0 hstar hγ hγle hμ hH
  obtain ⟨good, hgm, -, hgμ, hgξ⟩ := admitted_allowance_event experiment (H := H) hHpos
    (fun _ ↦ b) Gd (fun _ ↦ hb) hGd Set.univ MeasurableSet.univ (εu := 0)
    (by have := experiment.ground.probability; simp)
  exact ⟨good, hgm, (c8_certificate_le experiment.constant.matrix Gd hGd b H).trans hgμ,
    largest_first_C8_of_event experiment.toNoise s0 hstart u jstar a hW0 ha hμ hH hinput hout hstar
      hγ hγle hgap hx0 hd0h hR1 hr0 hread hC5 hKW0 hKv0 hKW hKv hKWH hKvH hLD hLR hLψ hLD0 hLR0
      hLψ0 hlam0 hlam hA0 hA1 hC6 hb hbg hbμ good fun z hz s hs c ↦
        hgξ z hz s ⟨hs.1, hs.2.trans (firstActTime_mem _ H).2⟩ c⟩

/-- 03.12 (C8) on the mind's own noise, with the Claim's loading bound on the box at input u: on an
event of probability at least the certificate, the first native action search records j* at a time
at most H, and up to it the run is on its own noise. -/
theorem largest_first_C8_own (experiment : StateExperiment Ω N n T Λ J)
    (s0 : PhysicalState N n T Λ) (hstart : ∀ z, experiment.start.state z = s0)
    (u : Fin N → ℝ) (jstar : Fin N) {H : ℝ≥0} {h γ μ d0 KW Kv LD LR Lψ R lam b A0 A1 : ℝ}
    (a : Fin N → ℝ) (Gd : CoordinateIndex (Fin N) n T Λ → ℝ)
    (hW0 : ∀ ℓ k, mindRelation s0.val ℓ k = 0)
    (ha : ∀ j, a j = normalizedTarget experiment.data.toPhysicalNoiseData.data.activity.σ
      experiment.data.toPhysicalNoiseData.data.activity.g
      (assembledInputs experiment.data.toPhysicalNoiseData.data u 0 s0.val) j)
    (hμ : μ = min (h * γ / (2 * a jstar - γ)) ((a jstar - h) / 2))
    (hH : (H : ℝ) = Real.log (a jstar / (a jstar - h - μ)) /
      experiment.data.toPhysicalNoiseData.data.activity.ν)
    (hinput : ∀ z, ∀ t ∈ Icc (0 : ℝ) H, (∀ m s i,
      (((experiment.data.toPhysicalNoiseData.globalData z).native H false).search m).event =
        some (s, i) → t ≤ s) →
      (experiment.data.toPhysicalNoiseData.globalData z).input t = u)
    (hout : experiment.data.toPhysicalNoiseData.reads.outputs jstar = true)
    (hstar : h < a jstar) (hγ : 0 < γ) (hγle : γ ≤ a jstar)
    (hgap : ∀ j, j ≠ jstar → experiment.data.toPhysicalNoiseData.reads.outputs j = true →
      a j ≤ a jstar - γ)
    (hx0 : ∀ i, mindActivity s0.val i ≤ d0) (hd0h : d0 < h)
    (hR1 : 1 ≤ R) (hr0 : ∀ i l, mindTrace s0.val i l ≤ R)
    (hread : ∀ y : PhysicalState N n T Λ, InCorridorBox s0.val 1 R 1 1 y.val → ∀ i,
      (0 ≤ experiment.data.toPhysicalNoiseData.reads.guards false y i ↔
        experiment.data.toPhysicalNoiseData.reads.outputs i = true ∧
          h ≤ mindActivity y.val i))
    (hC5 : ∀ y : PhysicalState N n T Λ, InCorridorBox s0.val 1 R 1 1 y.val → ∀ i,
      experiment.data.toPhysicalNoiseData.reads.attention (physicalReadState i y) <
        experiment.data.toPhysicalNoiseData.reads.attentionBar)
    (hKW0 : 0 ≤ KW) (hKv0 : 0 ≤ Kv)
    (hKW : ∀ s, InCorridorBox s0.val 1 R 1 1 s → ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i j, |assembledDrift experiment.data.toPhysicalNoiseData.data u q s (.inl (i, j))| ≤ KW)
    (hKv : ∀ s, InCorridorBox s0.val 1 R 1 1 s → ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i b τ, |assembledDrift experiment.data.toPhysicalNoiseData.data u q s
        (.inr (.inr (.inl (i, b, τ))))| ≤ Kv)
    (hKWH : KW * H ≤ 1 / 2) (hKvH : Kv * H ≤ 1 / 2)
    (hLD : ∀ (ℓ : Fin N) (v : Fin n → T → ℝ), (∀ b τ, |v b τ - mindValue s0.val ℓ b τ| ≤ 1) →
      |experiment.data.toPhysicalNoiseData.data.drive (u ℓ) 0 v -
        experiment.data.toPhysicalNoiseData.data.drive (u ℓ) 0 (mindValue s0.val ℓ)| ≤
        LD * ‖v - mindValue s0.val ℓ‖)
    (hLR : ∀ (ℓ : Fin N) (r : Λ → ℝ), (∀ l, 0 ≤ r l ∧ r l ≤ R) →
      |experiment.data.toPhysicalNoiseData.data.residue r -
        experiment.data.toPhysicalNoiseData.data.residue (mindTrace s0.val ℓ)| ≤
        LR * ‖r - mindTrace s0.val ℓ‖)
    (hLψ : ∀ s s' (q q' : Fin N → ℝ), InCorridorBox s0.val 1 R 1 1 s →
      InCorridorBox s0.val 1 R 1 1 s' → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      (∀ i, q' i ∈ ({0, 1} : Set ℝ)) → ∀ ℓ,
      |experiment.data.toPhysicalNoiseData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalNoiseData.data u q s ℓ) -
        experiment.data.toPhysicalNoiseData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalNoiseData.data u q' s' ℓ)| ≤
        Lψ * |corridorRaw experiment.data.toPhysicalNoiseData.data u q s ℓ -
          corridorRaw experiment.data.toPhysicalNoiseData.data u q' s' ℓ|)
    (hLD0 : 0 ≤ LD) (hLR0 : 0 ≤ LR) (hLψ0 : 0 ≤ Lψ)
    (hlam0 : 0 ≤ lam) (hlam : ∀ l, experiment.data.toPhysicalNoiseData.data.rate l ≤ lam)
    (hA0 : A0 = (Fintype.card (Fin N) : ℝ) * Lψ /
      experiment.data.toPhysicalNoiseData.data.activity.σ * H *
        (LD * Kv + LR * lam * R + (Fintype.card (Fin N) : ℝ) * KW))
    (hA1 : A1 = 2 + (Fintype.card (Fin N) : ℝ) * Lψ /
      experiment.data.toPhysicalNoiseData.data.activity.σ *
        (LD + (Fintype.card (Fin N) : ℝ)))
    (hC6 : d0 + A0 < μ) (hb : 0 < b)
    (hbg : b ≤ experiment.data.toPhysicalNoiseData.data.activity.g / 4)
    (hbμ : b ≤ (μ - d0 - A0) / (2 * A1))
    (hGd : ∀ c, ∀ x : MindState (Fin N) n T Λ, PhysicalMindState x →
      InCorridorBox s0.val 1 R 1 1 x → ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
        ∑ k, (experiment.mind.amplitude (x, u, q) c k) ^ 2 ≤ Gd c ^ 2)
    (hHE : H ≤ experiment.horizon)
    (hboxR : ∀ x, InCorridorBox s0.val 1 R 1 1 x → ‖x‖ < experiment.radius)
    (huR : ‖u‖ ≤ experiment.inputBound) :
    ∃ good : Set Ω, MeasurableSet good ∧
      excursionCertificate b H Gd ≤ experiment.ground.μ.real good ∧
      ∀ z ∈ good, ∃ t ≤ (H : ℝ),
        (((experiment.data.toPhysicalNoiseData.globalData z).native H false).search 0).event =
          some (t, jstar) ∧ experiment.OnOwnNoise z t.toNNReal := by
  set S := experiment.data.toPhysicalNoiseData
  have hg1 : S.data.activity.g < 1 := S.data.activity.g_lt_one
  have hastar1 : a jstar < 1 - S.data.activity.g := by
    rw [ha]; exact (assembledTarget_bounds _ _ _ _ _).2
  have hcx : ∀ i, max (mindActivity s0.val i) (1 - S.data.activity.g) + 2 * b ≤ 1 := by
    intro i
    rw [max_eq_right (by linarith [hx0 i])]
    linarith
  have hcW : KW * H + b < 1 := by linarith
  have hcv : Kv * H + b < 1 := by linarith
  have hKW' : ∀ s, InCorridorBox s0.val 1 R 1 1 s → ∀ u' q : Fin N → ℝ, 0 ≤ u' →
      u' ∈ ({u} : Set (Fin N → ℝ)) → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i j, |assembledDrift S.data u' q s (.inl (i, j))| ≤ KW := by
    intro s hs u' q _ hu' hq
    rw [Set.mem_singleton_iff.mp hu']
    exact hKW s hs q hq
  have hKv' : ∀ s, InCorridorBox s0.val 1 R 1 1 s → ∀ u' q : Fin N → ℝ, 0 ≤ u' →
      u' ∈ ({u} : Set (Fin N → ℝ)) → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i b τ, |assembledDrift S.data u' q s (.inr (.inr (.inl (i, b, τ))))| ≤ Kv := by
    intro s hs u' q _ hu' hq
    rw [Set.mem_singleton_iff.mp hu']
    exact hKv s hs q hq
  obtain ⟨good, hgm, -, hgμ, hown⟩ := experiment.corridor_own s0 hstart hHE (fun _ ↦ b) Gd
    (fun _ ↦ hb) (fun c x hx hbx u' _ hu' q hq ↦ by
      rw [Set.mem_singleton_iff.mp hu']; exact hGd c x hx hbx q hq)
    (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) hR1 hr0 hlam hKW0 hKv0 hKW' hKv'
    hcW hcv hcx hboxR (fun u' hu' ↦ by rw [Set.mem_singleton_iff.mp hu']; exact huR)
    (fun z ↦ firstActTime (S.globalData z) H) (fun z ↦ firstActTime_mem _ H) Set.univ
    MeasurableSet.univ (εu := 0) (by have := experiment.ground.probability; simp)
    (fun z _ t ht ↦ hinput z t ⟨ht.1, ht.2.trans (firstActTime_mem _ H).2⟩
      (firstActTime_before _ H ht))
  refine ⟨good, hgm, (excursionCertificate_le_event Gd b H).trans hgμ, fun z hz ↦ ?_⟩
  obtain ⟨t, htH, he⟩ := largest_first_C8_of_event experiment.toNoise s0 hstart u jstar a hW0 ha
    hμ hH hinput hout hstar hγ hγle hgap hx0 hd0h hR1 hr0 hread hC5 hKW0 hKv0 hKW hKv hKWH hKvH
    hLD hLR hLψ hLD0 hLR0 hLψ0 hlam0 hlam hA0 hA1 hC6 hb hbg hbμ good
    (fun z hz ↦ (hown z hz).2) z hz
  have h := (hown z hz).1
  have hfa : firstActTime (S.globalData z) H = t := firstActTime_of_event _ H he
  rw [hfa] at h
  exact ⟨t, htH, he, h⟩

end
end MindFormal
