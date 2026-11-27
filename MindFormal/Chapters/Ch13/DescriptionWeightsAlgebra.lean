import MindFormal.Chapters.Ch13.DescriptionWeightsAlgebra.Comparisons
import MindFormal.Chapters.Ch13.DescriptionWeightsAlgebra.Forecast
import MindTag
set_option linter.style.header false

/-! ORDER L522: full conditional clauses at their printed hypotheses.
The fields contain every transformed support; all units and protocols stay fixed.
These tags are candidates for independent reading, not confirmations. -/
namespace MindFormal.DescriptionWeights
noncomputable section
open DescriptionWeightsAlgebra Set Filter Topology
open scoped BigOperators
variable {C : Type*} [Fintype C] {σ : ℝ}

/-- 16.22.4, DW2.3–5. P: the finite content set C, fixed floor σ,
likelihood unit χ, cutoff g, benchmark pool P, increments K,d, interval S and
identified content i. E: F gives the entire complete-field family, including
nonnegative remaining supports and the own/total equalities at every p in S;
hχ,hP,hPK give positive units and pools. U: none. The theorem derives the
rectified intercept/slope, the unique crossing and its signs on (0,1), the
one-third/two-thirds iff, clipping when the intercept is nonpositive and no
underweighting when it is large, K=0's active constant difference and K<0's
slope above one. The crossing/third tests apply to the actual family where
those probabilities belong to S. These are instantaneous moving-field
identities, not an assertion that descriptions acquire this family or a
universal inverse-S curve; native reads retain their carrier/error conditions. -/
@[clause "16.22" 4]
theorem dw2_full_affine {χ g P K d : ℝ} {S : Set ℝ} {i : C}
    (F : AffineFamily (σ := σ) χ g P K d S i)
    (hχ : 0 < χ) (hP : 0 < P) (hPK : 0 < P + K) :
    (∀ p ∈ S, (F.field p).weight χ g i =
      max (intercept χ g P K d + slope P K * p) 0) ∧
    (0 < K →
      0 < slope P K ∧ slope P K < 1 ∧
      intercept χ g P K d / (1 - slope P K) = crossing χ g K d ∧
      (0 < intercept χ g P K d ∧ intercept χ g P K d < 1 - slope P K →
        0 < crossing χ g K d ∧ crossing χ g K d < 1 ∧
        (∀ p : ℝ, 0 < p → p < 1 →
          max (intercept χ g P K d + slope P K * p) 0 =
            intercept χ g P K d + slope P K * p ∧
          0 < intercept χ g P K d + slope P K * p ∧
          intercept χ g P K d + slope P K * p < 1 ∧
          max (intercept χ g P K d + slope P K * p) 0 - p =
            (1 - slope P K) * (crossing χ g K d - p) ∧
          (max (intercept χ g P K d + slope P K * p) 0 = p ↔ p = crossing χ g K d) ∧
          (p < max (intercept χ g P K d + slope P K * p) 0 ↔ p < crossing χ g K d) ∧
          (max (intercept χ g P K d + slope P K * p) 0 < p ↔ crossing χ g K d < p)) ∧
        ((max (intercept χ g P K d + slope P K * (1 / 3 : ℝ)) 0 < 1 / 3 ∧
          max (intercept χ g P K d + slope P K * (2 / 3 : ℝ)) 0 < 2 / 3) ↔
          crossing χ g K d < 1 / 3)) ∧
      (intercept χ g P K d ≤ 0 →
        (∀ p : ℝ, 0 < p → max (intercept χ g P K d + slope P K * p) 0 < p) ∧
        ∀ p : ℝ, p ≤ -intercept χ g P K d / slope P K →
          max (intercept χ g P K d + slope P K * p) 0 = 0) ∧
      (1 - slope P K ≤ intercept χ g P K d → ∀ p : ℝ, 0 < p → p < 1 →
        p ≤ max (intercept χ g P K d + slope P K * p) 0)) ∧
    (K = 0 → ∀ p ∈ S, 0 ≤ ((F.field p).z i) / (F.field p).total - g →
      (F.field p).weight χ g i - p = d / (χ * P)) ∧
    (K < 0 → 1 < slope P K) :=
  full_affine F hχ hP hPK

/-- 16.23.2, DW3.1–2. P: complete uncertain/certain fields U,S in
one fixed unit χ and with the same positive floor σ and cutoff g. E: hσ,hχ,hg
are the floor/unit positivity and nonnegative cutoff. Active-branch premises
remain conditional in the conclusion, as do the measured removed load K,
matched own support, positive own support and loss comparison. U: none.
The full field difference, matched-support positive gain, clipped monotonicity,
strictness iff the sure share is above cutoff, joint-zero case and exact
own-support-loss reversal are all retained. Every support and load contributes;
no alternative is assumed absent. A target gain in separate episodes needs
carrier/retention and a finite read certificate before it reaches joint choice. -/
@[clause "16.23" 2]
theorem dw3_complete_comparison (U S : Field C σ) (i : C) {χ g : ℝ}
    (hσ : 0 < σ) (hχ : 0 < χ) (hg : 0 ≤ g) :
    (0 ≤ U.z i / U.total - g → 0 ≤ S.z i / S.total - g →
      S.weight χ g i - U.weight χ g i =
        (U.total * (S.z i - U.z i) - U.z i * (S.total - U.total)) /
          (χ * U.total * S.total) ∧
      (S.weight χ g i < U.weight χ g i ↔
        U.total * (S.z i - U.z i) < U.z i * (S.total - U.total))) ∧
    (∀ K : ℝ, 0 < K → U.total = S.total + K → S.z i = U.z i →
      U.weight χ g i ≤ S.weight χ g i ∧
      (U.weight χ g i < S.weight χ g i ↔ g < S.z i / S.total) ∧
      (S.z i / S.total ≤ g → U.weight χ g i = 0 ∧ S.weight χ g i = 0) ∧
      (0 < S.z i → 0 ≤ S.z i / S.total - g → 0 ≤ U.z i / U.total - g →
        S.weight χ g i - U.weight χ g i =
          S.z i * K / (χ * S.total * (S.total + K)) ∧
        0 < S.weight χ g i - U.weight χ g i)) :=
  full_comparison U S i hσ hχ hg

/-- 16.23.3. P: complete before/after fields F,G and simultaneous
contents i,j in fixed likelihood units χ and cutoff g. E: hσ,hχ give positive
floor/unit, hi,hj keep both own supports unchanged, and hactive retains all
four active branches. U: none. The theorem gives the exact initial difference,
rescales by the ratio of the two complete pools, preserves positive/negative
sign and equality, and keeps equal own supports equal. Removal of only outside
load is a special case; each instant uses one pool for both contents. DW3.2
compares complete episodes, whose advantage needs its later trace/learning
carrier and response margin; it cannot give one simultaneous option a private
pool. At χ=1 these are exactly the unscaled target differences in the source. -/
@[clause "16.23" 3]
theorem dw3_common_pool (F G : Field C σ) (i j : C) {χ g : ℝ}
    (hσ : 0 < σ) (hχ : 0 < χ)
    (hi : G.z i = F.z i) (hj : G.z j = F.z j)
    (hactive : 0 ≤ F.z i / F.total - g ∧ 0 ≤ F.z j / F.total - g ∧
      0 ≤ G.z i / G.total - g ∧ 0 ≤ G.z j / G.total - g) :
    F.weight χ g i - F.weight χ g j = (F.z i - F.z j) / (χ * F.total) ∧
    G.weight χ g i - G.weight χ g j =
      (F.total / G.total) * (F.weight χ g i - F.weight χ g j) ∧
    ((0 < G.weight χ g i - G.weight χ g j) ↔ 0 < F.weight χ g i - F.weight χ g j) ∧
    ((G.weight χ g i = G.weight χ g j) ↔ F.weight χ g i = F.weight χ g j) ∧
    ((G.weight χ g i - G.weight χ g j < 0) ↔ F.weight χ g i - F.weight χ g j < 0) ∧
    (F.z i = F.z j → G.weight χ g i = G.weight χ g j) :=
  common_pool F G i j hσ hχ hi hj hactive

/-- 16.23.7. P: F is the outcome-value curve in the independently calibrated
response's fixed value/stake units; a,b are two tested stakes, δ is one
stake-independent coefficient advantage and γ one additive certainty premium.
E: hδ is nonzero advantage, hF gives distinct outcome reads (hence a
nonconstant curve on the tested stakes). U: none. One fixed premium cannot
equal both coefficient-times-value changes. This is the source's conditional
response calculation, not a rule ordering acts by the global forecast. -/
@[clause "16.23" 7]
theorem dw3_fixed_premium {S : Type*} (F : S → ℝ) (a b : S) (δ γ : ℝ)
    (hδ : δ ≠ 0) (hF : F a ≠ F b) : ¬(γ = δ * F a ∧ γ = δ * F b) :=
  fixed_premium F a b δ γ hδ hF

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- 16.21.2, DW1.1. P: E is the installed admitted continuation on its
original own noise, ω and t select its moving state, χ is the fixed likelihood
unit and i the identified outcome. E: hχ is positive. The run supplies the
positive floor, every actual nonnegative transformed support and the complete
pool. Positive-p calibration, the zero-p cutoff and the necessary partition
capacity/pool identity are proved; the partition has injective labels,
positive probabilities of total one and positive complete remaining load.
Actual likelihood is only compared to target under its stated dynamical
activity-error allowance, scaled by χ. U: none; no zero-noise hold or clipping
at one is imposed and no acquisition of a calibrated partition is asserted. -/
@[clause "16.21" 2]
theorem dw1_native_calibration (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (t χ : ℝ) (i : Fin N) (hχ : 0 < χ) :
    let G := E.supportHistory ω
    let F := runField E ω t
    F.weight χ G.data.activity.g i = read χ G.data.activity.g (F.z i) F.total ∧
    (∀ p : ℝ, 0 < p → (F.weight χ G.data.activity.g i = p ↔
      F.z i = F.total * (G.data.activity.g + χ * p))) ∧
    (F.weight χ G.data.activity.g i = 0 ↔ F.z i ≤ G.data.activity.g * F.total) ∧
    (∀ (A : Type) [Fintype A] (label : A ↪ Fin N) (p : A → ℝ) (L : ℝ),
      0 < L → (∀ a, 0 < p a) → (∑ a, p a) = 1 →
      F.total = L + ∑ a, F.z (label a) →
      (∀ a, F.weight χ G.data.activity.g (label a) = p a) →
      (Fintype.card A : ℝ) * G.data.activity.g + χ < 1 ∧
      F.total = L / (1 - (Fintype.card A : ℝ) * G.data.activity.g - χ)) ∧
    (∀ error : ℝ, |G.x t i - G.target i t| ≤ error →
      |G.x t i / χ - F.weight χ G.data.activity.g i| ≤ error / χ) :=
  calibration_on_run E ω t χ i hχ

omit [Fintype Λ] [Fintype J] in
/-- 16.21.3, DW1.2–3. P: admitted I, actual moving state s, fixed linear
projection, identified outcomes E, fixed positive reference presence unit,
proposed coefficients and fixed outcome reads. E: hunit is positive; every
other valued content stays in E's complement. U: none. The forecast is III's
actual sum, with complete coefficient/value/context residual and its absolute
bound. Grouped codes retain their value residual and their explicit
overlap/coverage correction; only common consequence values permit summing
presences into one coefficient. All values and coefficients use the same
identities, projection and units. No equilibrium, probability identification,
context cancellation or forecast-to-act order is assumed. -/
@[clause "16.21" 3]
theorem dw1_actual_forecast (I : EquationInstance N n T Λ J)
    (projection : T → Fin n → ℝ) (s : MindState (Fin N) n T Λ)
    (E : Finset (Fin N)) (unit : ℝ) (hunit : 0 < unit) (proposed V₀ : Fin N → ℝ) :
    let c := fun j ↦ I.presence (mindTrace s j)
    let V := valueRead projection s
    Prospect.projectedForecast I projection s / unit =
      (∑ j ∈ E, c j / unit * V j) + (∑ j ∈ Eᶜ, c j * V j) / unit ∧
    Prospect.projectedForecast I projection s / unit - (∑ j ∈ E, proposed j * V₀ j) =
      (∑ j ∈ E, (c j / unit - proposed j) * V₀ j) +
      (∑ j ∈ E, c j / unit * (V j - V₀ j)) + (∑ j ∈ Eᶜ, c j * V j) / unit ∧
    |Prospect.projectedForecast I projection s / unit - (∑ j ∈ E, proposed j * V₀ j)| ≤
      (∑ j ∈ E, |c j / unit - proposed j| * |V₀ j|) +
      (∑ j ∈ E, |c j / unit| * |V j - V₀ j|) + (∑ j ∈ Eᶜ, |c j * V j / unit|) ∧
    (∀ S : Finset (Fin N), ∀ v : ℝ, (∀ j ∈ S, V j = v) →
      (∑ j ∈ S, c j / unit * V j) = (∑ j ∈ S, c j / unit) * v) ∧
    (∀ (A : Type) [Fintype A] (codes : A → Finset (Fin N)) (value : A → ℝ),
      Prospect.projectedForecast I projection s / unit -
        (∑ a, (∑ j ∈ codes a, c j / unit) * value a) =
      (∑ j ∈ Eᶜ, c j * V j) / unit +
        (∑ a, ∑ j ∈ codes a, c j / unit * (V j - value a)) +
        ((∑ j ∈ E, c j / unit * V j) - (∑ a, ∑ j ∈ codes a, c j / unit * V j))) ∧
    ∀ j, c j / unit * unit = c j := by
  intro c V
  have h := actual_forecast I projection s E unit proposed V₀
  refine ⟨h.1, h.2.1, h.2.2, ?_, ?_, ?_⟩
  · exact fun S v hv ↦ common_value_group S c V v unit hv
  · intro A _ codes value
    have hg := grouped_forecast codes c V value unit
    rw [h.1]
    linarith
  · intro j
    exact div_mul_cancel₀ _ hunit.ne'

/-- 16.22.2, DW2.1. P: complete benchmark/current fields F₀,F, identified i,
fixed χ,g and probability p. E: hσ,hχ are positive floor/unit; hcal is the
source's cutoff-active calibrated benchmark, including its chosen p=0
member. U: none. All transformed support increments, including every drive,
residue and signed-relation/activity contribution, enter the same-floor pool
increment. The exact clipped residual, both strict tests at positive p and
the separate positive/equal-zero tests at p=0 are retained. Actual activity
or presence reads require their stated total dynamical/carrier error; the
last implication is the finite margin transfer, not an asserted small error. -/
@[clause "16.22" 2]
theorem dw2_complete_residual (F₀ F : Field C σ) {χ g p : ℝ} (i : C)
    (hσ : 0 < σ) (hχ : 0 < χ) (hcal : F₀.z i = F₀.total * (g + χ * p)) :
    F.total - F₀.total = ∑ j, (F.z j - F₀.z j) ∧
    F.weight χ g i =
      max (χ * p + ((F.z i - F₀.z i) - (g + χ * p) * (F.total - F₀.total)) /
        F.total) 0 / χ ∧
    (0 < p →
      (p < F.weight χ g i ↔ (g + χ * p) * (F.total - F₀.total) < F.z i - F₀.z i) ∧
      (F.weight χ g i < p ↔ F.z i - F₀.z i < (g + χ * p) * (F.total - F₀.total))) ∧
    (p = 0 →
      (0 < F.weight χ g i ↔ g * (F.total - F₀.total) < F.z i - F₀.z i) ∧
      (F.weight χ g i = 0 ↔ F.z i - F₀.z i ≤ g * (F.total - F₀.total))) ∧
    (∀ actual error : ℝ, |actual - F.weight χ g i| ≤ error →
      (error < F.weight χ g i - p → p < actual) ∧
      (error < p - F.weight χ g i → actual < p)) := by
  have h := complete_residual F₀ F i hσ hχ hcal
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun _ _ he ↦ read_margin he⟩

/-- 16.22.3, DW2.2. P: the two same-floor complete fields and one probability
inside the declared range, lower own increment d, upper total increment K
and upper pool Pmax, in fixed χ,g. E: hσ,hχ,hg, calibrated hcal, hbounds
(d>0,K>0,d>gK), measured hdi,hds,hmax and the strict small-p bound. U: none.
The residual is positive, its explicit divided lower bound prices the target
gap, and an actual read retains it when its total error is below that bound.
The final own-only control raises every calibrated share below one; thus
own mention alone supplies no middle-underweighting conclusion. -/
@[clause "16.22" 3]
theorem dw2_small_probability (F₀ F : Field C σ) (i : C) {χ g p d K Pmax : ℝ}
    (hσ : 0 < σ) (hχ : 0 < χ) (hg : 0 ≤ g)
    (hcal : F₀.z i = F₀.total * (g + χ * p))
    (hbounds : 0 < d ∧ 0 < K ∧ g * K < d)
    (hdi : d ≤ F.z i - F₀.z i) (hds : F.total - F₀.total ≤ K)
    (hp : 0 < p) (hprange : p < (d / K - g) / χ) (hmax : F.total ≤ Pmax) :
    0 < d - (g + χ * p) * K ∧
    (d - (g + χ * p) * K) / (χ * Pmax) ≤ F.weight χ g i - p ∧
    p < F.weight χ g i ∧
    (∀ actual error : ℝ, |actual - F.weight χ g i| ≤ error →
      error < (d - (g + χ * p) * K) / (χ * Pmax) → p < actual) ∧
    (∀ own : ℝ, 0 < own → g + χ * p < 1 →
      p < read χ g (F₀.z i + own) (F₀.total + own)) := by
  have hP : 0 < F₀.total + (F.total - F₀.total) := by simpa using F.total_pos hσ
  have h := small_probability hχ hg hP hcal hbounds.2.1 hbounds.2.2 hdi hds hp hprange
    (by simpa using hmax)
  have ht : 0 < d - (g + χ * p) * K ∧
      (d - (g + χ * p) * K) / (χ * Pmax) ≤ F.weight χ g i - p ∧
      p < F.weight χ g i := by simpa [Field.weight_eq] using h
  refine ⟨ht.1, ht.2.1, ht.2.2, ?_, ?_⟩
  · intro actual error he hm
    exact (read_margin he).1 (hm.trans_le ht.2.1)
  · intro own ho hs
    exact own_only hχ (F₀.total_pos hσ) ho hcal hp.le hs

/-- 16.22.5, DW2.6–7. P: one complete field F, distinct simultaneous codes
i,j, fixed χ,g, calibrated benchmark pool P and all increments K,d₁,d₂ at p
and its complement. E: hσ,hχ,hP, measured hi,hj and ht give the two own
supports and their single complete pool. U: none. The first equality retains
separate rectified terms for unequal increments or clipping. Equal increments
and active branches give the exact affine sum/deficit and crossing-half iff.
The independent whole-pool test keeps the positive floor, every unreported
support and two cutoff charges. Separate episodes have their own complete
fields and are not substituted in this simultaneous-outcome sum. -/
@[clause "16.22" 5]
theorem dw2_complements [DecidableEq C] (F : Field C σ) (i j : C) (hij : i ≠ j)
    {χ g P K d₁ d₂ p : ℝ} (hσ : 0 < σ) (hχ : 0 < χ) (hP : 0 < P)
    (hi : F.z i = P * (g + χ * p) + d₁)
    (hj : F.z j = P * (g + χ * (1 - p)) + d₂) (ht : F.total = P + K) :
    F.weight χ g i + F.weight χ g j =
      max (intercept χ g P K d₁ + slope P K * p) 0 +
      max (intercept χ g P K d₂ + slope P K * (1 - p)) 0 ∧
    (d₂ = d₁ →
      0 ≤ intercept χ g P K d₁ + slope P K * p →
      0 ≤ intercept χ g P K d₁ + slope P K * (1 - p) →
      F.weight χ g i + F.weight χ g j = 2 * intercept χ g P K d₁ + slope P K ∧
      1 - 2 * intercept χ g P K d₁ - slope P K =
        ((2 * g + χ) * K - 2 * d₁) / (χ * (P + K)) ∧
      (0 < K → (F.weight χ g i + F.weight χ g j < 1 ↔ crossing χ g K d₁ < 1 / 2))) ∧
    (0 ≤ F.z i / F.total - g → 0 ≤ F.z j / F.total - g →
      let L := σ + ∑ k ∈ ({i, j} : Finset C)ᶜ, F.z k
      F.weight χ g i + F.weight χ g j = (1 - L / F.total - 2 * g) / χ ∧
      (F.weight χ g i + F.weight χ g j < 1 ↔ L / F.total > 1 - 2 * g - χ)) := by
  have hPK : 0 < P + K := by rw [← ht]; exact F.total_pos hσ
  have he := unequal_complement F i j hχ hPK.ne' hi hj ht
  refine ⟨he, ?_, fun ha hb ↦ actual_complement F i j hij hσ hχ ha hb⟩
  intro hd ha hb
  subst d₂
  have hc := complement_affine hχ.ne' hPK.ne' ha hb
  refine ⟨he.trans hc.1, hc.2, ?_⟩
  intro hK
  rw [he, hc.1, ← crossing_formula (g := g) (d := d₁) hχ.ne' hK.ne' hPK.ne']
  exact complement_crossing (slope_bounds hP hK).2

/-- 16.22.6, DW2.10. P: one complete binary affine description field F,
codes i,j, fixed likelihood/cutoff units χ,g, positive calibrated pool P,
positive own increments d and nonnegative measured outside load H. E:
hχ,hg,hP,hd,hH,hcap and hi,hj,ht are exactly the calibrated binary affine
premises; ha,hb retain the active branches. U: none. The three exact strict
outside-load thresholds, their strict ordering and a positive nonempty range
are proved. With only the two own increments, every probability pair in
[0,1] has sum above one. Numeral/task/context/response support must be part
of H; the theorem asserts no automatic recruitment of that load. -/
@[clause "16.22" 6]
theorem dw2_outside_load (F : Field C σ) (i j : C)
    {χ g P d H p : ℝ} (hχ : 0 < χ) (hg : 0 < g) (hP : 0 < P) (hd : 0 < d)
    (hH : 0 ≤ H) (hcap : 2 * g + χ < 1)
    (hi : F.z i = P * (g + χ * p) + d)
    (hj : F.z j = P * (g + χ * (1 - p)) + d) (ht : F.total = P + (2 * d + H))
    (ha : 0 ≤ intercept χ g P (2 * d + H) d + slope P (2 * d + H) * p)
    (hb : 0 ≤ intercept χ g P (2 * d + H) d + slope P (2 * d + H) * (1 - p)) :
    (F.weight χ g i + F.weight χ g j < 1 ↔
      2 * d * (1 - 2 * g - χ) / (2 * g + χ) < H) ∧
    (crossing χ g (2 * d + H) d < 1 / 3 ↔ d / (g + χ / 3) - 2 * d < H) ∧
    (0 < intercept χ g P (2 * d + H) d ↔ H < d / g - 2 * d) ∧
    d / (g + χ / 3) - 2 * d < d / g - 2 * d ∧
    (∃ H' : ℝ, 0 < H' ∧ d / (g + χ / 3) - 2 * d < H' ∧ H' < d / g - 2 * d) ∧
    (∀ q ∈ Icc (0 : ℝ) 1,
      1 < max (intercept χ g P (2 * d) d + slope P (2 * d) * q) 0 +
        max (intercept χ g P (2 * d) d + slope P (2 * d) * (1 - q)) 0) := by
  have h := outside_thresholds hχ hg hP hd hH hcap ha hb
  have hPK : 0 < P + (2 * d + H) := by positivity
  have he := unequal_complement F i j hχ hPK.ne' hi hj ht
  refine ⟨by rw [he]; exact h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
  intro q hq
  have hA : 0 < intercept χ g P (2 * d) d := by
    unfold intercept
    exact div_pos (by nlinarith) (by positivity)
  have hB := (slope_bounds hP (by positivity : 0 < 2 * d)).1
  apply h.2.2.2.2.2 q
  · nlinarith [mul_nonneg hB.le hq.1]
  · nlinarith [mul_nonneg hB.le (sub_nonneg.mpr hq.2)]

/-- 16.22.7, DW2.8. P: F is the complete interior affine field family in
the same units at every probability; the actual endpoint fields are separate
impossible/sure cue protocols, not a continuous extension of that interior.
E: hχ,hP,hK give the calibrated units/pools, hA gives 0<J0<1-J1,
hend separately calibrates endpoint reads to 0 and 1, and hε,hp,hpε fix
equal increments within the interior. U: none. All three increments, both
endpoint-minus-interior advantages and strict comparisons, and certainty
greater than possibility iff the actual interior complement sum is below
one are retained. No universal smooth prospect curve or endpoint jump from
a continuous matched input family is inferred. -/
@[clause "16.22" 7]
theorem dw2_differently_cued_endpoints {χ g P K d ε p : ℝ} {i : C}
    (F : AffineFamily (σ := σ) χ g P K d (Ioo 0 1) i)
    (hχ : 0 < χ) (hP : 0 < P) (hK : 0 < K)
    (hA : 0 < intercept χ g P K d ∧ intercept χ g P K d < 1 - slope P K)
    (hend : (F.field 0).weight χ g i = 0 ∧ (F.field 1).weight χ g i = 1)
    (hε : 0 < ε) (hp : 0 < p) (hpε : p + ε < 1) :
    let w := fun q ↦ (F.field q).weight χ g i
    w ε - w 0 = intercept χ g P K d + slope P K * ε ∧
    w (p + ε) - w p = slope P K * ε ∧
    w 1 - w (1 - ε) = 1 - intercept χ g P K d - slope P K + slope P K * ε ∧
    (w ε - w 0) - (w (p + ε) - w p) = intercept χ g P K d ∧
    (w 1 - w (1 - ε)) - (w (p + ε) - w p) = 1 - intercept χ g P K d - slope P K ∧
    w (p + ε) - w p < w ε - w 0 ∧ w (p + ε) - w p < w 1 - w (1 - ε) ∧
    (w ε - w 0 < w 1 - w (1 - ε) ↔ w p + w (1 - p) < 1) := by
  have hPK : P + K ≠ 0 := ne_of_gt (by positivity)
  have hint : ∀ q : ℝ, 0 < q → q < 1 →
      (F.field q).weight χ g i = intercept χ g P K d + slope P K * q := by
    intro q hq hq'
    rw [family_read F hχ hPK q ⟨hq, hq'⟩, max_eq_left]
    nlinarith [(slope_bounds hP hK).1, mul_pos (slope_bounds hP hK).1 hq]
  exact endpoint_increments _ hend hint hA.1 hA.2 hε hp hpε

/-- 16.22.8, DW2.9. P: complete field family F, identified outcome i,
fixed χ,g and point x, with their actual own support z and whole pool P.
E: hσ,hχ give positive floor/unit, hz,hP are first derivatives and hactive
is strict activity. U: none. The first derivative is the full quotient rule.
The second conclusion explicitly requires a neighborhood of first derivatives
dz,dP and their derivatives ddz,ddP at x; it differentiates the actual target
read, not a surrogate curve. C1 is not promoted to twice differentiability,
and no first- or second-derivative sign is asserted. Clipped boundaries are
excluded from these differentiable active-branch conclusions. -/
@[clause "16.22" 8]
theorem dw2_active_derivatives (F : ℝ → Field C σ) (i : C) {χ g x a b : ℝ}
    (hσ : 0 < σ) (hχ : 0 < χ)
    (hz : HasDerivAt (fun t ↦ (F t).z i) a x)
    (hP : HasDerivAt (fun t ↦ (F t).total) b x)
    (hactive : g < (F x).z i / (F x).total) :
    HasDerivAt (fun t ↦ (F t).weight χ g i)
      ((a * (F x).total - (F x).z i * b) / (χ * (F x).total ^ 2)) x ∧
    (∀ (dz dP : ℝ → ℝ) (ddz ddP : ℝ),
      (∀ᶠ t in 𝓝 x, HasDerivAt (fun t ↦ (F t).z i) (dz t) t ∧
        HasDerivAt (fun t ↦ (F t).total) (dP t) t) →
      HasDerivAt dz ddz x → HasDerivAt dP ddP x →
      HasDerivAt (deriv (fun t ↦ (F t).weight χ g i))
        ((ddz * (F x).total ^ 2 - (F x).z i * ddP * (F x).total -
          2 * dz x * (F x).total * dP x + 2 * (F x).z i * dP x ^ 2) /
          (χ * (F x).total ^ 3)) x) := by
  refine ⟨read_derivative hz hP ((F x).total_pos hσ) hactive, ?_⟩
  intro dz dP ddz ddP hfirst hdz hdP
  exact (read_second_derivative hχ.ne' hfirst hdz hdP ((F x).total_pos hσ) hactive).2

end
end MindFormal.DescriptionWeights
