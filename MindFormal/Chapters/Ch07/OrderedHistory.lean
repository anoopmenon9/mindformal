import MindFormal.Chapters.Ch07.PairingHistory
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
12.28's ordered-experience comparison: activities prescribed block by block as explicit relaxing
profiles, the admitted mind's D4 and II solved exactly along them (every part held: constant gain,
a value-independent drive, no native event, the declared input), the carried traces in closed
form, and the noise-free constant-target probe read through a fixed population of awareness
thresholds. Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {N n : ℕ} {T Λ J : Type*} [Fintype Λ]

/-- 12.28 paragraphs 1–2: a held-activity comparison of the admitted instance I. Its activities are
a prescribed profile, not a solution of I; its relations and traces solve II and D4 exactly along
it, with a declared input (acts held: the world is the schedule, independent of actions) and no
native pulse (attention held). -/
structure HeldComparison (I : EquationInstance N n T Λ J) where
  path : ℝ → MindState (Fin N) n T Λ
  input : ℝ → Fin N → ℝ
  mode : ℝ → Fin N → ℝ
  attention_held : ∀ t, mode t = 0
  activity : ℝ → Fin N → ℝ
  activity_eq : ∀ t i, mindActivity (path t) i = activity t i
  relation_continuous : ∀ i j, ContinuousOn (fun t ↦ mindRelation (path t) i j) (Ici 0)
  trace_continuous : ∀ i l, ContinuousOn (fun t ↦ mindTrace (path t) i l) (Ici 0)
  relation_integrable : ∀ t, 0 ≤ t → ∀ i j, IntervalIntegrable
    (fun w ↦ assembledDrift I.drift (input w) (mode w) (path w) (.inl (i, j))) volume 0 t
  trace_integrable : ∀ t, 0 ≤ t → ∀ i l, IntervalIntegrable
    (fun w ↦ assembledDrift I.drift (input w) (mode w) (path w) (.inr (.inr (.inr (i, l)))))
      volume 0 t
  relation : ∀ t, 0 ≤ t → ∀ i j, mindRelation (path t) i j = mindRelation (path 0) i j +
    ∫ w in (0:ℝ)..t, assembledDrift I.drift (input w) (mode w) (path w) (.inl (i, j))
  trace : ∀ t, 0 ≤ t → ∀ i l, mindTrace (path t) i l = mindTrace (path 0) i l +
    ∫ w in (0:ℝ)..t, assembledDrift I.drift (input w) (mode w) (path w) (.inr (.inr (.inr (i, l))))

/-- 12.28 (RC8.2): 𝓔_{λ,ν}(w)=(e^{−νw}−e^{−λw})/(λ−ν), and we^{−νw} at coincident rates. -/
def relaxE (lam ν w : ℝ) : ℝ :=
  if lam = ν then w * Real.exp (-ν * w) else (Real.exp (-ν * w) - Real.exp (-lam * w)) / (lam - ν)

/-- 12.28 (RC8.2): e^{−λw}𝓔(λ−ν,w)=𝓔_{λ,ν}(w), the two branches included. -/
theorem relaxE_eq (lam ν w : ℝ) :
    Real.exp (-lam * w) * expQuotient (lam - ν) w = relaxE lam ν w := by
  unfold relaxE expQuotient
  by_cases h : lam = ν
  · subst h; simp [mul_comm]
  · have h' : lam - ν ≠ 0 := sub_ne_zero.2 h
    simp only [h', h, ↓reduceIte]
    rw [mul_div_assoc', mul_sub, ← Real.exp_add, mul_one]
    congr 2; ring_nf

namespace HeldComparison

variable {I : EquationInstance N n T Λ J}

theorem trace_segment (C : HeldComparison I) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (i : Fin N)
    (l : Λ) : mindTrace (C.path t) i l = mindTrace (C.path a) i l +
      ∫ w in a..t, assembledDrift I.drift (C.input w) (C.mode w) (C.path w)
        (.inr (.inr (.inr (i, l)))) := by
  have ht := C.trace_integrable t (ha.trans hat) i l
  rw [C.trace t (ha.trans hat), C.trace a ha, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals
      (ht.mono_set (by
        rw [uIcc_of_le ha, uIcc_of_le (ha.trans hat)]; exact Icc_subset_Icc le_rfl hat))
      (ht.mono_set (by
        rw [uIcc_of_le hat, uIcc_of_le (ha.trans hat)]; exact Icc_subset_Icc ha le_rfl))]

/-- 12.28 (RC8.1)–(RC8.2): on a block [a,a+L] on which content i's prescribed activity is the
relaxing profile x∞+(x⁰−x∞)e^{−ν(w−a)} (ν=I's activity rate), its trace at rate λ_l is, for
w ∈ [0,L], r(a+w)=x∞+(r(a)−x∞)e^{−λw}+λ(x⁰−x∞)𝓔_{λ,ν}(w), coincident rates included. -/
theorem block_trace (C : HeldComparison I) {a L x0 xinf : ℝ} (ha : 0 ≤ a) (i : Fin N) (l : Λ)
    (hx : ∀ w ∈ Ico a (a + L), C.activity w i =
      xinf + (x0 - xinf) * Real.exp (-I.activity.ν * (w - a)))
    {w : ℝ} (hw : w ∈ Icc 0 L) :
    mindTrace (C.path (a + w)) i l = xinf + (mindTrace (C.path a) i l - xinf) *
      Real.exp (-I.rate l * w) + I.rate l * (x0 - xinf) * relaxE (I.rate l) I.activity.ν w := by
  set lam := I.rate l
  set ν := I.activity.ν
  have key := segment_linear_local hw.1 (fun t ↦ mindTrace (C.path t) i l) (fun _ ↦ lam)
    (fun t ↦ lam * (xinf + (x0 - xinf) * Real.exp (-ν * (t - a))))
    ((C.trace_continuous i l).mono fun t ht ↦ (ha.trans ht.1 : (0:ℝ) ≤ t))
    intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _) (by
      intro t ht
      rw [C.trace_segment ha ht.1 i l]
      congr 1
      refine integral_congr_Ico ht.1 fun u hu ↦ ?_
      simp only [assembledDrift, Sum.elim_inr]
      change lam * (mindActivity (C.path u) i - mindTrace (C.path u) i l) = _
      rw [C.activity_eq, hx u ⟨hu.1, hu.2.trans_le (ht.2.trans (by linarith [hw.2]))⟩]
      ring)
  rw [key]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, add_sub_cancel_left]
  have hsplit : ∫ s in (0:ℝ)..w, Real.exp (s * lam) * (lam * (xinf + (x0 - xinf) *
      Real.exp (-ν * s))) = xinf * (Real.exp (lam * w) - 1) +
        lam * (x0 - xinf) * expQuotient (lam - ν) w := by
    rw [← integral_exp_mul_eq_expQuotient, ← intervalIntegral.integral_const_mul,
      ← integral_exp_mul_rate lam xinf w, ← intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [show (lam - ν) * s = s * lam + -ν * s by ring, Real.exp_add]
    ring
  rw [hsplit, ← relaxE_eq]
  have hexp : Real.exp (-(w * lam)) * Real.exp (lam * w) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  rw [show -I.rate l * w = -(w * lam) by ring]
  linear_combination xinf * hexp

end HeldComparison

/-! ### The noise-free constant-target probe and a fixed population of thresholds -/

/-- 12.28 (RC8.6): the held-target probe's deadline maximum m_*=max{x*,(1−Γ_H)x*+Γ_H𝒯*},
Γ_H=1−e^{−νH}. -/
def probeMax (ν H T x0 : ℝ) : ℝ := max x0 ((1 - (1 - Real.exp (-ν * H))) * x0 +
  (1 - Real.exp (-ν * H)) * T)

/-- 12.28 (RC8.6): along I's held-target profile x(t)=𝒯+(x*−𝒯)e^{−νt}, some time in [0,H] reaches
α exactly when α ≤ m_*: the profile lies between its two endpoint values. -/
theorem probe_reaches_iff {ν H T x0 α : ℝ} (hν : 0 < ν) (hH : 0 ≤ H) :
    (∃ t ∈ Icc 0 H, α ≤ referenceActivity ν T x0 t) ↔ α ≤ probeMax ν H T x0 := by
  have hend : referenceActivity ν T x0 H =
      (1 - (1 - Real.exp (-ν * H))) * x0 + (1 - Real.exp (-ν * H)) * T := by
    unfold referenceActivity; ring
  constructor
  · rintro ⟨t, ht, hα⟩
    unfold probeMax
    have e1 : Real.exp (-ν * H) ≤ Real.exp (-ν * t) := Real.exp_le_exp.2 (by nlinarith [ht.2])
    have e2 : Real.exp (-ν * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
    rw [← hend]
    unfold referenceActivity at hα ⊢
    rcases le_total x0 T with h | h
    · refine le_max_of_le_right ?_; nlinarith
    · refine le_max_of_le_left ?_; nlinarith
  · intro hα
    rcases le_total x0 ((1 - (1 - Real.exp (-ν * H))) * x0 + (1 - Real.exp (-ν * H)) * T)
      with h | h
    · refine ⟨H, ⟨hH, le_rfl⟩, ?_⟩
      rw [hend]; unfold probeMax at hα; rw [max_eq_right h] at hα; exact hα
    · refine ⟨0, ⟨le_rfl, hH⟩, ?_⟩
      rw [referenceActivity_zero]; unfold probeMax at hα; rw [max_eq_left h] at hα; exact hα

/-- 12.28 (RC8.7): the uniform part's CDF 𝒰(m), the support-threshold inversion explicit. -/
def thresholdU (Γ0 G0 g lo hi m : ℝ) : ℝ :=
  if m < Γ0 * (lo / (lo + G0) - g) then 0
  else if m < Γ0 * (hi / (hi + G0) - g) then
    (G0 * (g + m / Γ0) / (1 - g - m / Γ0) - lo) / (hi - lo)
  else 1

/-- 12.28 (RC8.7): the fixed cohort CDF 𝓕_α(m)=π₀1[m ≥ 0]+π₁𝒰(m)+(1−π₀−π₁)1[m ≥ α_∞]. -/
def thresholdF (π0 π1 Γ0 G0 g lo hi αinf m : ℝ) : ℝ :=
  π0 * (if 0 ≤ m then 1 else 0) + π1 * thresholdU Γ0 G0 g lo hi m +
    (1 - π0 - π1) * (if αinf ≤ m then 1 else 0)

/-- 12.28 (RC8.6): the cohort average of awareness: a fraction π₀ with α=0, a fraction π₁ with
support threshold Θ uniform on [Θ_lo,Θ_hi] and α=Γ₀[Θ/(Θ+𝒢₀)−g], the rest with α_∞, each aware
exactly when its α ≤ m. -/
def cohortAware (π0 π1 Γ0 G0 g lo hi αinf m : ℝ) : ℝ :=
  π0 * (if 0 ≤ m then 1 else 0) +
    π1 * ((∫ Θ in lo..hi, if Γ0 * (Θ / (Θ + G0) - g) ≤ m then (1:ℝ) else 0) / (hi - lo)) +
    (1 - π0 - π1) * (if αinf ≤ m then 1 else 0)

/-- 12.28 (RC8.6)–(RC8.7): averaging the awareness indicator over the fixed cohort gives the CDF
𝓕_α, its middle part inverted with no implicit solve. -/
theorem cohortAware_eq {π0 π1 Γ0 G0 g lo hi αinf m : ℝ} (hΓ0 : 0 < Γ0) (hG0 : 0 < G0)
    (hg : 0 < g) (hg1 : g < 1) (hlo : g * G0 / (1 - g) < lo) (hlohi : lo < hi) :
    cohortAware π0 π1 Γ0 G0 g lo hi αinf m = thresholdF π0 π1 Γ0 G0 g lo hi αinf m := by
  unfold cohortAware thresholdF
  congr 2
  have hlo0 : 0 < lo := lt_of_le_of_lt (by positivity) hlo
  have hhl : 0 < hi - lo := by linarith
  -- the support map is increasing on positive supports
  have hmono : ∀ a b, 0 < a → a ≤ b → Γ0 * (a / (a + G0) - g) ≤ Γ0 * (b / (b + G0) - g) := by
    intro a b ha hab
    apply mul_le_mul_of_nonneg_left _ hΓ0.le
    have : a / (a + G0) ≤ b / (b + G0) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    linarith
  unfold thresholdU
  split_ifs with h1 h2
  · -- below the lowest threshold: nobody in the uniform part is aware
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0:ℝ)) (fun Θ hΘ ↦ by
      rw [uIcc_of_le hlohi.le] at hΘ
      have := hmono lo Θ hlo0 hΘ.1
      simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_le]; linarith)]
    simp
  · -- inside: aware exactly up to the inverted support c
    set q := g + m / Γ0 with hqdef
    have hq1 : q < 1 := by
      have hm : m < (1 - g) * Γ0 := by
        have : hi / (hi + G0) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
        nlinarith
      have := (div_lt_iff₀ hΓ0).2 hm
      linarith
    have h1q : 0 < 1 - q := by linarith
    set c := G0 * q / (1 - q)
    have hiff : ∀ Θ, 0 < Θ → (Γ0 * (Θ / (Θ + G0) - g) ≤ m ↔ Θ ≤ c) := by
      intro Θ hΘ
      rw [← le_div_iff₀' hΓ0, sub_le_iff_le_add', ← hqdef, div_le_iff₀ (by linarith),
        le_div_iff₀ h1q]
      constructor <;> intro h <;> nlinarith
    have hc_lo : lo ≤ c := (hiff lo hlo0).1 (not_lt.1 h1)
    have hc_hi : c < hi := by
      by_contra hc
      exact absurd ((hiff hi (by linarith)).2 (not_lt.1 hc)) (not_le.2 h2)
    have hind : IntervalIntegrable (fun Θ : ℝ ↦ if Θ ≤ c then (1:ℝ) else 0) volume lo hi :=
      (intervalIntegrable_const (c := (1:ℝ))).mono_fun'
        (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun Θ ↦ by dsimp only; split_ifs <;> simp)
    rw [intervalIntegral.integral_congr (g := fun Θ : ℝ ↦ if Θ ≤ c then (1:ℝ) else 0)
      (fun Θ hΘ ↦ by
        rw [uIcc_of_le hlohi.le] at hΘ
        simp only [hiff Θ (lt_of_lt_of_le hlo0 hΘ.1)])]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := c)
      (hind.mono_set (by rw [uIcc_of_le hc_lo, uIcc_of_le hlohi.le]
                         exact Icc_subset_Icc le_rfl hc_hi.le))
      (hind.mono_set (by rw [uIcc_of_le hc_hi.le, uIcc_of_le hlohi.le]
                         exact Icc_subset_Icc hc_lo le_rfl))]
    rw [intervalIntegral.integral_congr (a := lo) (b := c) (g := fun _ ↦ (1:ℝ)) (fun Θ hΘ ↦ by
        rw [uIcc_of_le hc_lo] at hΘ
        simp [hΘ.2]),
      intervalIntegral.integral_congr_ae (a := c) (b := hi) (g := fun _ ↦ (0:ℝ))
        (Eventually.of_forall fun Θ hΘ ↦ by
          rw [uIoc_of_le hc_hi.le] at hΘ
          simp [not_le.2 hΘ.1])]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one,
      intervalIntegral.integral_zero, add_zero]
    congr 3
    simp only [c, hqdef]
    ring
  · -- above the highest threshold: everyone in the uniform part is aware
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (1:ℝ)) (fun Θ hΘ ↦ by
      rw [uIcc_of_le hlohi.le] at hΘ
      have := hmono Θ hi (lt_of_lt_of_le hlo0 hΘ.1) hΘ.2
      simp only [ite_eq_left_iff, not_le, zero_ne_one, imp_false, not_lt]; linarith)]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    field_simp

/-- 12.28 (RC8.6): the cohort's reference recall by the deadline H along I's held-target profile:
each member, with its fixed threshold, is aware when some time in [0,H] reaches it. -/
def cohortRecall (ν H T x0 π0 π1 Γ0 G0 g lo hi αinf : ℝ) : ℝ :=
  π0 * (if ∃ t ∈ Icc 0 H, (0:ℝ) ≤ referenceActivity ν T x0 t then 1 else 0) +
    π1 * ((∫ Θ in lo..hi, if ∃ t ∈ Icc 0 H, Γ0 * (Θ / (Θ + G0) - g) ≤ referenceActivity ν T x0 t
      then (1:ℝ) else 0) / (hi - lo)) +
    (1 - π0 - π1) * (if ∃ t ∈ Icc 0 H, αinf ≤ referenceActivity ν T x0 t then 1 else 0)

/-- 12.28 (RC8.6)–(RC8.7): the cohort's reference recall is 𝓕_α(m_*). -/
theorem cohortRecall_eq {ν H T x0 π0 π1 Γ0 G0 g lo hi αinf : ℝ} (hν : 0 < ν) (hH : 0 ≤ H)
    (hΓ0 : 0 < Γ0) (hG0 : 0 < G0) (hg : 0 < g) (hg1 : g < 1) (hlo : g * G0 / (1 - g) < lo)
    (hlohi : lo < hi) :
    cohortRecall ν H T x0 π0 π1 Γ0 G0 g lo hi αinf =
      thresholdF π0 π1 Γ0 G0 g lo hi αinf (probeMax ν H T x0) := by
  rw [← cohortAware_eq hΓ0 hG0 hg hg1 hlo hlohi]
  unfold cohortRecall cohortAware
  simp only [probe_reaches_iff hν hH]

/-- 12.28 (RC8.8): the linear-read corner. At the calibration deadline (Γ₀=1−e^{−νH}), from rest,
with complete other load 𝒢₀ and sought support S ∈ [Θ_lo,Θ_hi]: the held target is S/(S+𝒢₀)−g>0 and
the cohort recall is π₀+π₁(S−Θ_lo)/(Θ_hi−Θ_lo). -/
theorem linear_read_corner {ν H π0 π1 G0 g lo hi αinf S : ℝ} (hν : 0 < ν) (hH : 0 < H)
    (hG0 : 0 < G0) (hg : 0 < g) (hg1 : g < 1) (hlo : g * G0 / (1 - g) < lo) (hlohi : lo < hi)
    (hαinf : (1 - Real.exp (-ν * H)) * (1 - g) < αinf) (hS : S ∈ Icc lo hi) :
    0 < S / (S + G0) - g ∧
    thresholdF π0 π1 (1 - Real.exp (-ν * H)) G0 g lo hi αinf
      (probeMax ν H (S / (S + G0) - g) 0) = π0 + π1 * ((S - lo) / (hi - lo)) := by
  set Γ := 1 - Real.exp (-ν * H)
  have hΓ : 0 < Γ := by
    have : Real.exp (-ν * H) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    simp only [Γ]; linarith
  have hlo0 : 0 < lo := lt_of_le_of_lt (by positivity) hlo
  have hS0 : 0 < S := lt_of_lt_of_le hlo0 hS.1
  have hSG : 0 < S + G0 := by linarith
  have hT : 0 < S / (S + G0) - g := by
    have h1 : g * G0 < lo * (1 - g) := by rwa [div_lt_iff₀ (by linarith)] at hlo
    have : g < S / (S + G0) := by rw [lt_div_iff₀ hSG]; nlinarith [hS.1]
    linarith
  have hT1 : S / (S + G0) - g < 1 - g := by
    have : S / (S + G0) < 1 := (div_lt_one hSG).2 (by linarith)
    linarith
  have hmax : probeMax ν H (S / (S + G0) - g) 0 = Γ * (S / (S + G0) - g) := by
    unfold probeMax; simp only [mul_zero, zero_add]
    exact max_eq_right (by positivity)
  refine ⟨hT, ?_⟩
  rw [hmax]
  unfold thresholdF thresholdU
  have hm0 : 0 ≤ Γ * (S / (S + G0) - g) := by positivity
  have hmono : lo / (lo + G0) ≤ S / (S + G0) := by
    rw [div_le_div_iff₀ (by linarith) hSG]; nlinarith [hS.1]
  have hlow : ¬ Γ * (S / (S + G0) - g) < Γ * (lo / (lo + G0) - g) := by
    push Not; exact mul_le_mul_of_nonneg_left (by linarith) hΓ.le
  have hinf : ¬ αinf ≤ Γ * (S / (S + G0) - g) := by
    push Not; nlinarith
  simp only [hm0, hlow, hinf, ↓reduceIte, mul_one, mul_zero, add_zero]
  split_ifs with hhi
  · congr 2
    have hinv : G0 * (g + Γ * (S / (S + G0) - g) / Γ) /
        (1 - g - Γ * (S / (S + G0) - g) / Γ) = S := by
      rw [mul_div_cancel_left₀ _ hΓ.ne']
      field_simp
      ring_nf
      field_simp
    rw [hinv]
  · have : S = hi := by
      rcases eq_or_lt_of_le hS.2 with h | h
      · exact h
      · exfalso; apply hhi
        apply mul_lt_mul_of_pos_left _ hΓ
        have : S / (S + G0) < hi / (hi + G0) := by
          rw [div_lt_div_iff₀ hSG (by linarith)]; nlinarith
        linarith
    rw [this, div_self (by linarith)]

omit [Fintype Λ] in
/-- 12.28 (RC8.4), (RC8.8): the sought content's target reads its support S=ψ(𝓘_i) against the
complete other load 𝒢=σ+Σ_{j≠i}ψ(𝓘_j): 𝒯_i=[S/(S+𝒢)−g]₊. -/
theorem target_other_load (σ g : ℝ) (Jv : Fin N → ℝ) (i : Fin N) :
    normalizedTarget σ g Jv i =
      max (Jv i / (Jv i + (σ + ∑ j ∈ Finset.univ.erase i, Jv j)) - g) 0 := by
  unfold normalizedTarget pool
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring_nf

namespace HeldComparison

variable {I : EquationInstance N n T Λ J}

theorem relation_segment (C : HeldComparison I) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (i j : Fin N) : mindRelation (C.path t) i j = mindRelation (C.path a) i j +
      ∫ w in a..t, assembledDrift I.drift (C.input w) (C.mode w) (C.path w) (.inl (i, j)) := by
  have ht := C.relation_integrable t (ha.trans hat) i j
  rw [C.relation t (ha.trans hat), C.relation a ha, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals
      (ht.mono_set (by
        rw [uIcc_of_le ha, uIcc_of_le (ha.trans hat)]; exact Icc_subset_Icc le_rfl hat))
      (ht.mono_set (by
        rw [uIcc_of_le hat, uIcc_of_le (ha.trans hat)]; exact Icc_subset_Icc ha le_rfl))]

/-- 12.28 (RC8.9): across a blank block (content i inactive) every trace of i decays as
r(a+d)=r(a)e^{−λd}. -/
theorem blank_trace (C : HeldComparison I) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (i : Fin N)
    (l : Λ) (hx : ∀ w ∈ Ico a (a + d), C.activity w i = 0) :
    mindTrace (C.path (a + d)) i l = mindTrace (C.path a) i l * Real.exp (-I.rate l * d) := by
  have := C.block_trace (x0 := 0) (xinf := 0) ha i l (fun w hw ↦ by rw [hx w hw]; ring)
    ⟨hd, le_rfl⟩
  rw [this]; ring

/-- 12.28 (RC8.10): steady practice. On a block [a,a+τ] with every activity held at x, every trace
entering at its activity, constant input, the held gain M, the value-independent drive D=u+q and a
receiver row entering parallel to the presence column 𝒞 (W_i(a)=z₀𝒞), both terms of II keep the row
parallel: W_i(a+t)=W_i^∞+(W_i(a)−W_i^∞)e^{−Ω_it} with Ω_i=M{βx_i+(1−β)x^T𝒞} and
W_i^∞=[(1−β)e_i+βx_i]/[βx_i+(1−β)x^T𝒞]·𝒞. -/
theorem steady_row (C : HeldComparison I) {M : ℝ} (gain_held : ∀ z, I.gain z = M)
    (value_held : ∀ u q v, I.drive u q v = u + q) {a τ : ℝ} (ha : 0 ≤ a)
    (x u : Fin N → ℝ) (hx : ∀ w ∈ Icc a (a + τ), C.activity w = x)
    (hu : ∀ w ∈ Icc a (a + τ), C.input w = u)
    (hr : ∀ j l, mindTrace (C.path a) j l = x j) (i : Fin N) (z0 : ℝ)
    (hpar : ∀ j, mindRelation (C.path a) i j = z0 * I.presence (fun _ ↦ x j)) {t : ℝ}
    (ht : t ∈ Icc 0 τ) :
    let Cv : Fin N → ℝ := fun j ↦ I.presence (fun _ ↦ x j)
    let L := ∑ j, Cv j * x j
    let Ω := M * (I.β * x i + (1 - I.β) * L)
    let zinf := ((1 - I.β) * u i + I.β * x i) / (I.β * x i + (1 - I.β) * L)
    (I.β * x i + (1 - I.β) * L ≠ 0) →
    ∀ j, mindRelation (C.path (a + t)) i j =
      zinf * Cv j + (mindRelation (C.path a) i j - zinf * Cv j) * Real.exp (-Ω * t) := by
  intro Cv L Ω zinf hden
  have hz : zinf * (I.β * x i + (1 - I.β) * L) = (1 - I.β) * u i + I.β * x i := by
    simp only [zinf]; field_simp
  have hΩ : Ω = M * (I.β * x i + (1 - I.β) * L) := rfl
  have hLdef : L = ∑ j, Cv j * x j := rfl
  have hCv : ∀ j, Cv j = I.presence (fun _ ↦ x j) := fun _ ↦ rfl
  clear_value Cv L Ω zinf
  -- the traces stay at the activities, so the presences stay at 𝒞
  have htr : ∀ s ∈ Icc 0 τ, ∀ j l, mindTrace (C.path (a + s)) j l = x j := by
    intro s hs j l
    rw [C.block_trace (x0 := x j) (xinf := x j) ha j l (fun w hw ↦ by
      rw [hx w ⟨hw.1, hw.2.le⟩]; ring) hs, hr]
    ring
  have hpres : ∀ s ∈ Icc a (a + τ), ∀ j, I.presence (mindTrace (C.path s) j) = Cv j := by
    intro s hs j
    have := htr (s - a) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [add_sub_cancel] at this
    rw [hCv]
    exact congrArg I.presence (funext fun l ↦ this j l)
  -- the drift of the row inside the block
  have hdrift : ∀ s ∈ Icc a (a + τ), ∀ j, assembledDrift I.drift (C.input s) (C.mode s)
      (C.path s) (.inl (i, j)) = M * ((1 - I.β) * Cv j * (u i - ∑ l, mindRelation (C.path s) i l *
        x l) + I.β * x i * (Cv j - mindRelation (C.path s) i j)) := by
    intro s hs j
    rw [relation_drift_eq]
    simp only [currentGain, structuralBracket]
    change I.gain _ * ((1 - I.β) * I.presence (mindTrace (C.path s) j) *
      (I.drive (C.input s i) (C.mode s i) (mindValue (C.path s) i) -
        ∑ l, mindRelation (C.path s) i l * mindActivity (C.path s) l) +
      I.β * mindActivity (C.path s) i * (I.presence (mindTrace (C.path s) j) -
        mindRelation (C.path s) i j)) = _
    rw [gain_held, value_held, hpres s hs j, C.attention_held, hu s hs]
    simp only [C.activity_eq, hx s hs, Pi.zero_apply, add_zero]
  -- the candidate parallel row
  set V : ℝ → Fin N → ℝ := fun s j ↦
    zinf * Cv j + (z0 * Cv j - zinf * Cv j) * Real.exp (-Ω * (s - a)) with hV
  have hVsolves : ∀ s ∈ Icc a (a + τ), ∀ j, V s j = V a j + ∫ w in a..s,
      M * ((1 - I.β) * Cv j * (u i - ∑ l, V w l * x l) + I.β * x i * (Cv j - V w j)) := by
    intro s hs j
    have hd : ∀ w ∈ uIcc a s, HasDerivAt (fun w ↦ V w j)
        (M * ((1 - I.β) * Cv j * (u i - ∑ l, V w l * x l) + I.β * x i * (Cv j - V w j))) w := by
      intro w _
      have h1 := ((((hasDerivAt_id' w).sub_const a).const_mul (-Ω)).exp).const_mul
        (z0 * Cv j - zinf * Cv j)
      have h2 := h1.const_add (zinf * Cv j)
      convert h2 using 1
      simp only [hV]
      have hsum : ∑ l, (zinf * Cv l + (z0 * Cv l - zinf * Cv l) *
          Real.exp (-Ω * (w - a))) * x l = (zinf + (z0 - zinf) * Real.exp (-Ω * (w - a))) * L := by
        rw [hLdef, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hsum, hΩ]
      linear_combination (-(M * Cv j)) * hz
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable
      (by simp only [hV]; fun_prop) _ _)]
    ring
  -- the deviation from the candidate solves a homogeneous linear system and vanishes
  set D : ℝ → Fin N → ℝ := fun s j ↦ mindRelation (C.path s) i j - V s j with hD
  have hDeq : ∀ s ∈ Icc a (a + τ), ∀ j, D s j = D a j + ∫ w in a..s,
      (0 - M * (1 - I.β) * Cv j * ∑ l, D w l * x l - M * I.β * x i * D w j) := by
    intro s hs j
    have hint : IntervalIntegrable (fun w ↦ assembledDrift I.drift (C.input w) (C.mode w)
        (C.path w) (.inl (i, j))) volume a s :=
      (C.relation_integrable s (ha.trans hs.1) i j).mono_set
        (by rw [uIcc_of_le hs.1, uIcc_of_le (ha.trans hs.1)]; exact Icc_subset_Icc ha le_rfl)
    have hVint : IntervalIntegrable (fun w ↦ M * ((1 - I.β) * Cv j * (u i - ∑ l, V w l * x l) +
        I.β * x i * (Cv j - V w j))) volume a s :=
      Continuous.intervalIntegrable (by simp only [hV]; fun_prop) _ _
    change mindRelation (C.path s) i j - V s j = (mindRelation (C.path a) i j - V a j) + _
    rw [C.relation_segment ha hs.1 i j, hVsolves s hs j]
    rw [show ∀ p q r t : ℝ, p + q - (r + t) = (p - r) + (q - t) from fun _ _ _ _ ↦ by ring,
      ← intervalIntegral.integral_sub hint hVint]
    have : ∫ w in a..s, (assembledDrift I.drift (C.input w) (C.mode w) (C.path w) (.inl (i, j)) -
        M * ((1 - I.β) * Cv j * (u i - ∑ l, V w l * x l) + I.β * x i * (Cv j - V w j))) =
        ∫ w in a..s, (0 - M * (1 - I.β) * Cv j * ∑ l, (mindRelation (C.path w) i l - V w l) * x l -
          M * I.β * x i * (mindRelation (C.path w) i j - V w j)) := by
      refine intervalIntegral.integral_congr fun w hw ↦ ?_
      rw [uIcc_of_le hs.1] at hw
      rw [hdrift w ⟨hw.1, hw.2.trans hs.2⟩ j]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [this]
  have hDcont : ∀ j, ContinuousOn (fun s ↦ D s j) (Icc a (a + τ)) := fun j ↦
    ((C.relation_continuous i j).mono fun s hs ↦ (ha.trans hs.1 : (0:ℝ) ≤ s)).sub
      (by simp only [hV]; fun_prop)
  have hD0 : ∀ j, D a j = 0 := by
    intro j; simp only [hD, hV, hpar j, ← hCv j, sub_self, mul_zero, Real.exp_zero, mul_one]
    ring
  -- first the prediction of the deviation, then each coordinate
  set K := M * (1 - I.β) * L + M * I.β * x i with hK
  have hcontQ : ContinuousOn (fun s ↦ ∑ l, D s l * x l) (Icc a (a + τ)) :=
    continuousOn_finsetSum _ fun l _ ↦ (hDcont l).mul continuousOn_const
  have hQ : ∀ s ∈ Icc a (a + τ), ∑ l, D s l * x l = 0 := by
    intro s hs
    have hsub : Icc a s ⊆ Icc a (a + τ) := Icc_subset_Icc le_rfl hs.2
    have h := segment_linear hs.1 (fun s ↦ ∑ l, D s l * x l) (fun _ ↦ K) (fun _ ↦ 0)
      (hcontQ.mono hsub) intervalIntegrable_const intervalIntegrable_const (by
        intro s' hs'
        have hs'' : s' ∈ Icc a (a + τ) := ⟨hs'.1, hs'.2.trans hs.2⟩
        have hi : ∀ l, IntervalIntegrable (fun w ↦ 0 - M * (1 - I.β) * Cv l *
            ∑ m, D w m * x m - M * I.β * x i * D w l) volume a s' := by
          intro l
          apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le hs'.1]
          exact ((continuousOn_const.sub (continuousOn_const.mul (hcontQ.mono
            (Icc_subset_Icc le_rfl hs''.2)))).sub (continuousOn_const.mul ((hDcont l).mono
            (Icc_subset_Icc le_rfl hs''.2))))
        calc ∑ l, D s' l * x l
            = ∑ l, (D a l + ∫ w in a..s', (0 - M * (1 - I.β) * Cv l *
                ∑ m, D w m * x m - M * I.β * x i * D w l)) * x l :=
              Finset.sum_congr rfl fun l _ ↦ by rw [← hDeq s' hs'' l]
          _ = ∑ l, D a l * x l + ∫ w in a..s', ∑ l, (0 - M * (1 - I.β) * Cv l *
                ∑ m, D w m * x m - M * I.β * x i * D w l) * x l := by
              rw [intervalIntegral.integral_finsetSum (fun l _ ↦ (hi l).mul_const _)]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [intervalIntegral.integral_mul_const]; ring
          _ = ∑ l, D a l * x l + ∫ w in a..s', ((0:ℝ) - K * ∑ l, D w l * x l) := by
              congr 1
              refine intervalIntegral.integral_congr fun w _ ↦ ?_
              calc ∑ l, (0 - M * (1 - I.β) * Cv l * ∑ m, D w m * x m - M * I.β * x i * D w l) * x l
                  = ∑ l, ((-(M * (1 - I.β) * ∑ m, D w m * x m)) * (Cv l * x l) -
                      (M * I.β * x i) * (D w l * x l)) := Finset.sum_congr rfl fun l _ ↦ by ring
                _ = (-(M * (1 - I.β) * ∑ m, D w m * x m)) * ∑ l, Cv l * x l -
                      (M * I.β * x i) * ∑ l, D w l * x l := by
                    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                _ = (0:ℝ) - K * ∑ l, D w l * x l := by rw [← hLdef, hK]; ring)
    rw [h, show ∑ l, D a l * x l = 0 by simp [hD0]]
    simp
  have hDz : ∀ s ∈ Icc a (a + τ), ∀ j, D s j = 0 := by
    intro s hs j
    have h := segment_linear hs.1 (fun s ↦ D s j) (fun _ ↦ M * I.β * x i) (fun _ ↦ 0)
      ((hDcont j).mono (Icc_subset_Icc le_rfl hs.2)) intervalIntegrable_const
      intervalIntegrable_const (by
        intro s' hs'
        have hs'' : s' ∈ Icc a (a + τ) := ⟨hs'.1, hs'.2.trans hs.2⟩
        rw [hDeq s' hs'' j]
        congr 1
        refine intervalIntegral.integral_congr fun w hw ↦ ?_
        rw [uIcc_of_le hs'.1] at hw
        rw [hQ w ⟨hw.1, hw.2.trans hs''.2⟩]
        ring)
    rw [h, hD0]; simp
  intro j
  have := hDz (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ j
  simp only [hD, hV, add_sub_cancel_left] at this
  rw [hpar j, ← hCv j]
  linarith

end HeldComparison

/-- 12.28 (RC8.9): exponential and finite-mixture retention. If the support after a blank delay d is
S=Θ_lo+Σ_lγ_l r_l e^{−λ_ld} with nonnegative read weights γ_lr_l summing to Θ_hi−Θ_lo, the
linear-read cohort recall is π₀+π₁Σ_l w_le^{−λ_ld}, w_l=γ_lr_l/(Θ_hi−Θ_lo), Σ_lw_l=1. -/
theorem blank_retention_read {ν H π0 π1 G0 g lo hi αinf d : ℝ} (hν : 0 < ν) (hH : 0 < H)
    (hG0 : 0 < G0) (hg : 0 < g) (hg1 : g < 1) (hlo : g * G0 / (1 - g) < lo) (hlohi : lo < hi)
    (hαinf : (1 - Real.exp (-ν * H)) * (1 - g) < αinf) (hd : 0 ≤ d) (rate γ r : Λ → ℝ)
    (hrate : ∀ l, 0 < rate l) (hw : ∀ l, 0 ≤ γ l * r l) (hsum : ∑ l, γ l * r l = hi - lo) :
    let S := lo + ∑ l, γ l * (r l * Real.exp (-rate l * d))
    thresholdF π0 π1 (1 - Real.exp (-ν * H)) G0 g lo hi αinf
        (probeMax ν H (S / (S + G0) - g) 0) =
      π0 + π1 * ∑ l, (γ l * r l / (hi - lo)) * Real.exp (-rate l * d) ∧
    ∑ l, γ l * r l / (hi - lo) = 1 := by
  intro S
  have hhl : 0 < hi - lo := by linarith
  have he : ∀ l, Real.exp (-rate l * d) ≤ 1 := fun l ↦
    Real.exp_le_one_iff.2 (by nlinarith [hrate l])
  have hS0 : 0 ≤ ∑ l, γ l * (r l * Real.exp (-rate l * d)) :=
    Finset.sum_nonneg fun l _ ↦ by rw [← mul_assoc]; exact mul_nonneg (hw l) (Real.exp_pos _).le
  have hS1 : ∑ l, γ l * (r l * Real.exp (-rate l * d)) ≤ hi - lo := by
    rw [← hsum]
    exact Finset.sum_le_sum fun l _ ↦ by
      rw [← mul_assoc]; exact mul_le_of_le_one_right (hw l) (he l)
  have hcorner := (linear_read_corner (π0 := π0) (π1 := π1) hν hH hG0 hg hg1 hlo hlohi hαinf
    (S := S) ⟨by simp only [S]; linarith, by simp only [S]; linarith⟩).2
  refine ⟨?_, ?_⟩
  · rw [hcorner]
    congr 2
    simp only [S, add_sub_cancel_left, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  · rw [← Finset.sum_div, hsum, div_self hhl.ne']

/-- 12.28 (RC8.10): the exponential acquisition deficit. With the support varying only through the
tested link from a positive cue, S(t)=S₀+x_c(W(t)−W(0)), W(t)=W^∞+(W(0)−W^∞)e^{−Ωt} increasing, and
the thresholds Θ_lo=S(0), Θ_hi=S(∞), the linear-read cohort recall after N exposures of length L is
π₀+π₁(1−e^{−ΩLN}). -/
theorem acquisition_read {ν H π0 π1 G0 g αinf S0 xc W0 Winf Ω : ℝ} (hν : 0 < ν) (hH : 0 < H)
    (hG0 : 0 < G0) (hg : 0 < g) (hg1 : g < 1) (hlo : g * G0 / (1 - g) < S0) (hxc : 0 < xc)
    (hinc : W0 < Winf) (hαinf : (1 - Real.exp (-ν * H)) * (1 - g) < αinf) (hΩ : 0 ≤ Ω)
    (t : ℝ) (ht : 0 ≤ t) :
    let S := S0 + xc * ((Winf + (W0 - Winf) * Real.exp (-Ω * t)) - W0)
    thresholdF π0 π1 (1 - Real.exp (-ν * H)) G0 g S0 (S0 + xc * (Winf - W0)) αinf
        (probeMax ν H (S / (S + G0) - g) 0) = π0 + π1 * (1 - Real.exp (-Ω * t)) := by
  intro S
  have hgap : 0 < xc * (Winf - W0) := mul_pos hxc (by linarith)
  have he1 : Real.exp (-Ω * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have he0 := (Real.exp_pos (-Ω * t)).le
  have hSeq : S = S0 + xc * (Winf - W0) * (1 - Real.exp (-Ω * t)) := by simp only [S]; ring
  have hcorner := (linear_read_corner (π0 := π0) (π1 := π1) (lo := S0)
    (hi := S0 + xc * (Winf - W0)) hν hH hG0 hg hg1 hlo (by linarith) hαinf (S := S)
    ⟨by rw [hSeq]; nlinarith, by rw [hSeq]; nlinarith⟩).2
  rw [hcorner, hSeq]
  congr 2
  rw [add_sub_cancel_left, add_sub_cancel_left, mul_div_cancel_left₀ _ hgap.ne']

namespace HeldComparison

variable {I : EquationInstance N n T Λ J}

/-- 12.28 (RC8.9): across a delay with every activity and every input zero, II is exactly zero
although traces linger: every link keeps its value. -/
theorem blank_rows (C : HeldComparison I) {M : ℝ} (gain_held : ∀ z, I.gain z = M)
    (value_held : ∀ u q v, I.drive u q v = u + q) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hx : ∀ w ∈ Ico a (a + d), C.activity w = 0) (hu : ∀ w ∈ Ico a (a + d), C.input w = 0)
    (i j : Fin N) : mindRelation (C.path (a + d)) i j = mindRelation (C.path a) i j := by
  rw [C.relation_segment ha (by linarith) i j, integral_congr_Ico (by linarith) (g := fun _ ↦ 0)
    (fun w hw ↦ by
      rw [relation_drift_eq]
      simp only [currentGain, structuralBracket]
      change I.gain _ * ((1 - I.β) * I.presence (mindTrace (C.path w) j) *
        (I.drive (C.input w i) (C.mode w i) (mindValue (C.path w) i) -
          ∑ l, mindRelation (C.path w) i l * mindActivity (C.path w) l) +
        I.β * mindActivity (C.path w) i * (I.presence (mindTrace (C.path w) j) -
          mindRelation (C.path w) i j)) = 0
      simp [gain_held, value_held, C.attention_held, hu w hw, C.activity_eq, hx w hw])]
  simp

end HeldComparison

end
end MindFormal
