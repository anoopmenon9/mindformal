import MindFormal.Chapters.Ch07Concepts.CoholdingNativeBox
import MindFormal.Chapters.Ch07Concepts.CoholdingHelpHarmBanks

set_option linter.style.header false

/-! 10.16's seed price on the homogeneous family at the printed box constant, for
any finite-energy comparison from the plain start, and the witness dose as (C2)'s
count. -/

namespace MindFormal.A798CoPresentRecruit
noncomputable section
open Set MeasureTheory CoholdingExample AccessibleOutcome CoholdingCertificate
open scoped NNReal BigOperators

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- (C6) on the homogeneous family at its printed box constant L_K: from the plain
start, a finite-energy activity-only driving path whose comparison solves the full
reflected equations prices the certified coholding event, both native clocks quiet
and the whole state in the corridor, by the two-term killed-Brownian product
squared times exp(-energy). Every original relation and value source is charged. -/
theorem source_corridor_price (H : ℝ≥0) (hH : 0 < H) (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N)) (hG : CompletedEquationGround G)
    (U : Fin N → ℝ) (hU : ∀ i, 0 ≤ U i) (h : Sources N → ℝ → ℝ)
    (hac : ∀ j, AbsolutelyContinuousOnInterval (h j) 0 (H : ℝ))
    (h₀ : ∀ j, h j 0 = 0)
    (hc : ∀ j, MemLp (deriv (h j)) 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    (activity : Finset (Sources N)) (hzero : ∀ j, j ∉ activity → h j = fun _ ↦ 0)
    (y : C(HorizonTime H, CoholdingExample.State N))
    {Ub X K V δ b : ℝ} (hX : 0 ≤ X) (hK : 0 ≤ K) (hX₂ : X < 2)
    (hδ : 0 < δ) (hb : 0 < b) (hUb : ∀ i, |U i| ≤ Ub)
    (hy : ∀ t, ConceptPreparation.InFormationInterior X K V δ (y t))
    (hy₀ : y ⟨0, le_rfl, H.coe_nonneg⟩ = 0)
    (href : ∀ t : HorizonTime H,
      referenceInnovation (setting H N P he G hG U hU).deterministic y
        (fun t ↦ (hy t).1) t = noisyInclusion (fun j ↦ h j t))
    (hclose : 2 * b * Real.exp (2 * ConceptPreparation.sourceLK N P Ub X K V * H) < δ) :
    let p₀ := ∏ _ : Sources N, BrownianAbsorption.lowerFactor
      (Real.pi ^ 2 * e ^ 2 * (H : ℝ) / (8 * b ^ 2))
    let energy := ∑ j ∈ activity, ∫ t in Ioc (0 : ℝ) (H : ℝ), (deriv (h j) t) ^ 2 / e ^ 2
    0 < p₀ ^ 2 * Real.exp (-energy) ∧
      p₀ ^ 2 * Real.exp (-energy) ≤
        G.μ.real (nativeCorridor (setting H N P he G hG U hU) y δ) := by
  let := G.probability
  have hp := DeterministicBrownianShift.Joint.ct1_scaled_tube_price
    (groundFiltration G) hH (fun _ ↦ e) (fun _ ↦ he) h hac h₀ hc activity hzero hb
  refine ⟨hp.1, hp.2.trans ?_⟩
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae
    (ConceptPreparation.source_rawTube_native H P he G hG U hU h y hX hK hX₂ hδ hb hUb hy
      hy₀ href hclose))

/-- Certificates to recruitment on every admitted constant-noise mind with
independent positive constant innovations: a finite-energy activity-only driving
path whose comparison solves the full reflected equations, closes the box test and
keeps both native guards negative, and whose links at the end of formation clear
l and whose reads clear the bar α by the corridor width, gives the actual mind
those links above l and those reads above α, both native clocks empty, with chance
at least the explicit product squared times exp(-energy). -/
theorem certified_recruitment {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ] {H : ℝ≥0}
    (C : ConstantSetting H Ω N n T Λ) (hH : 0 < H)
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hdiag : ∀ v j, C.loading v j = s j * v j)
    (h : Noisy N n T → ℝ → ℝ)
    (hac : ∀ j, AbsolutelyContinuousOnInterval (h j) 0 (H : ℝ))
    (h₀ : ∀ j, h j 0 = 0)
    (hc : ∀ j, MemLp (deriv (h j)) 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    (activity : Finset (Noisy N n T)) (hzero : ∀ j, j ∉ activity → h j = fun _ ↦ 0)
    (y : C(HorizonTime H, MindState (Fin N) n T Λ))
    (hy : ∀ t, PhysicalMindState (y t))
    (hy₀ : y ⟨0, le_rfl, H.coe_nonneg⟩ = C.start.val)
    (href : ∀ t : HorizonTime H, referenceInnovation C.deterministic y hy t =
      noisyInclusion (fun j ↦ h j t))
    {B δ b : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) (hb : 0 < b)
    (hbound : ∀ t, ‖y t‖ ≤ B)
    (hclose : 2 * b * Real.exp
      (2 * (fullBoxLipschitz C.deterministic.data C.deterministic.regular
        C.inputBound (B + δ) : ℝ) * H) < δ)
    (hguard : ∀ t : HorizonTime H, ∀ z : PhysicalState N n T Λ,
      ‖z.val - y t‖ < δ → ∀ c j, C.deterministic.guard c z j < 0)
    (formed : HorizonTime H) (links : Finset (Fin N × Fin N)) {l : ℝ}
    (hlinks : ∀ ij ∈ links, l + δ ≤ mindRelation (y formed) ij.1 ij.2)
    (reads : Finset (HorizonTime H × Fin N)) {α : ℝ}
    (hreads : ∀ ti ∈ reads, α + δ ≤ mindActivity (y ti.1) ti.2) :
    let p₀ := ∏ j, BrownianAbsorption.lowerFactor
      (Real.pi ^ 2 * (s j) ^ 2 * (H : ℝ) / (8 * b ^ 2))
    let energy := ∑ j ∈ activity, ∫ t in Ioc (0 : ℝ) (H : ℝ), (deriv (h j) t) ^ 2 / (s j) ^ 2
    0 < p₀ ^ 2 * Real.exp (-energy) ∧
      p₀ ^ 2 * Real.exp (-energy) ≤ C.ground.μ.real
        {ω | (∀ c k, (((C.actual ω).native H c).search k).event = none) ∧
          (∀ ij ∈ links, l < mindRelation ((C.actual ω).state formed) ij.1 ij.2) ∧
          ∀ ti ∈ reads, α < mindActivity ((C.actual ω).state ti.1) ti.2} := by
  let := C.ground.probability
  have hp := rawTube_native_price C hH s hs hdiag h hac h₀ hc activity hzero y hy hy₀ href
    hB hδ hb hbound hclose hguard
  refine ⟨hp.1, hp.2.trans (measureReal_mono ?_ (measure_ne_top _ _))⟩
  intro ω hω
  obtain ⟨hnone, hnear⟩ := hω
  have hcoord (t : HorizonTime H) (c : CoordinateIndex (Fin N) n T Λ) :
      |(C.actual ω).state t c - y t c| < δ :=
    (norm_le_pi_norm ((C.actual ω).state t - y t) c).trans_lt (hnear t t.property)
  refine ⟨hnone, fun ij hij ↦ ?_, fun ti hti ↦ ?_⟩
  · have h1 := (abs_lt.mp (hcoord formed (.inl ij))).1
    have h2 := hlinks ij hij
    simp only [mindRelation] at h2 ⊢
    linarith
  · have h1 := (abs_lt.mp (hcoord ti.1 (.inr (.inl ti.2)))).1
    have h2 := hreads ti hti
    simp only [mindActivity] at h2 ⊢
    linarith

/-- The witness's coholding dose is (C2)'s count for one uninterrupted
episode: with three contents coheld at 1/5, binding fraction 9/10, unit gain and
zero drive, d = 24/125 and the limit link is 3/16, and the episode ends exactly at
the required level 1/10. -/
theorem help_dose_count :
    let a : Fin 3 → ℝ := ConceptPreparation.helpActivity
    let d := (1 - 9 / 10) * ∑ l, a l ^ 2 + 9 / 10 * a 0
    let Winf := a 1 * ((9 / 10) * a 0 / d)
    d = 24 / 125 ∧ Winf = 3 / 16 ∧
      Winf * (1 - Real.exp (-(1 * d * ConceptPreparation.helpDose))) = 1 / 10 ∧
      ⌈Real.log (Winf / (Winf - 1 / 10)) / (1 * d * ConceptPreparation.helpDose)⌉₊ = 1 := by
  intro a d Winf
  have hd : d = 24 / 125 := by
    simp only [d, a, ConceptPreparation.helpActivity, Fin.sum_univ_three]; norm_num
  have hW : Winf = 3 / 16 := by
    simp only [Winf, hd, a, ConceptPreparation.helpActivity]; norm_num
  have hlog : 0 < Real.log (15 / 7) := Real.log_pos (by norm_num)
  have hdose : 1 * d * ConceptPreparation.helpDose = Real.log (15 / 7) := by
    rw [hd, ConceptPreparation.helpDose]; field_simp
  refine ⟨hd, hW, ?_, ?_⟩
  · rw [hdose, hW, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  · rw [hdose, hW]
    have h1 : Real.log (3 / 16 / (3 / 16 - 1 / 10)) / Real.log (15 / 7) = 1 := by
      rw [show (3 / 16 : ℝ) / (3 / 16 - 1 / 10) = 15 / 7 by norm_num, div_self hlog.ne']
    rw [h1]; simp

end
end MindFormal.A798CoPresentRecruit
