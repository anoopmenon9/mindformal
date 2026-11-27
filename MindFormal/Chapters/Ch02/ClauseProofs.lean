import MindFormal.Chapters.Ch02.ReferenceWindows
import MindFormal.Chapters.Ch02.Proofs
import MindFormal.Equations.CreditCompletion
import MindFormal.Run.ChapterBundles
import MindFormal.Run.PhysicalCoupledUniqueness
import MindFormal.Example.RankTwoInstance
import MindFormal.Run.CoupledAssembly
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
The general forms of chapter 2's clause theorems of ORDER O04, each for any case of noise
meeting the interface, and the lemmas they use; `Chapters/Ch02` applies each at constant noise.
Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

omit [Fintype T] [Fintype Λ] in
/-- 02.9: changing one value coordinate (content j, element b, horizon τ) of a full state
changes exactly that value read and no other. -/
theorem mindValue_update_value {C : Type*} (s : MindState C n T Λ) (j : C)
    (b : Fin n) (τ : T) (r : ℝ) (k : C) (c : Fin n) (a : T) :
    mindValue (Function.update s (.inr (.inr (.inl (j, b, τ)))) r) k c a =
      if k = j ∧ c = b ∧ a = τ then r else mindValue s k c a := by
  unfold mindValue
  rw [Function.update_apply]
  congr 1
  simp

omit [Fintype T] [Fintype Λ] in
/-- 02.9: changing one value coordinate leaves every trace read unchanged. -/
theorem mindTrace_update_value {C : Type*} (s : MindState C n T Λ) (j : C)
    (b : Fin n) (τ : T) (r : ℝ) :
    mindTrace (Function.update s (.inr (.inr (.inl (j, b, τ)))) r) = mindTrace s := by
  funext k l
  unfold mindTrace
  rw [Function.update_of_ne]
  simp

omit [Fintype T] [Fintype Λ] in
/-- 02.9: changing one value coordinate leaves every activity read unchanged. -/
theorem mindActivity_update_value {C : Type*} (s : MindState C n T Λ) (j : C)
    (b : Fin n) (τ : T) (r : ℝ) :
    mindActivity (Function.update s (.inr (.inr (.inl (j, b, τ)))) r) = mindActivity s := by
  funext k
  unfold mindActivity
  rw [Function.update_of_ne]
  simp

omit [Fintype T] in
/-- 02.9: changing content j's value element b at horizon τ from its value to r changes III's
complete surprise at τ only in element b, by (χ_j−p_j/τ)(r−v_jb(τ)); presences and their rates
read traces and activity, which do not change. -/
theorem assembledResidual_update_value {C : Type*} [Fintype C]
    (d : MindDriftData C n T Λ) (u : C → ℝ) (s : MindState C n T Λ) (j : C) (b : Fin n)
    (τ : T) (r : ℝ) :
    assembledResidual d u (Function.update s (.inr (.inr (.inl (j, b, τ)))) r) τ =
      Function.update (assembledResidual d u s τ) b (assembledResidual d u s τ b +
        (assembledPresenceRate d s j - d.presence (mindTrace s j) / d.τ τ) *
          (r - mindValue s j b τ)) := by
  have hc : ∀ k, assembledPresenceRate d (Function.update s (.inr (.inr (.inl (j, b, τ)))) r) k =
      assembledPresenceRate d s k := by
    intro k
    simp only [assembledPresenceRate, mindTrace_update_value, mindActivity_update_value]
  funext c
  by_cases hcb : c = b
  · subst hcb
    rw [Function.update_self]
    simp only [assembledResidual, hc, mindTrace_update_value]
    have hv : (fun k ↦ mindValue (Function.update s (.inr (.inr (.inl (j, c, τ)))) r) k c τ) =
        Function.update (fun k ↦ mindValue s k c τ) j r := by
      funext k
      rw [mindValue_update_value, Function.update_apply]
      by_cases hk : k = j <;> simp [hk]
    have h := complete_surprise_update (fun k ↦ d.presence (mindTrace s k))
      (fun k ↦ assembledPresenceRate d s k) (fun k ↦ mindValue s k c τ) (d.reward u c) (d.τ τ) j r
    rw [← hv] at h
    rw [add_assoc] at h ⊢
    simpa using h
  · rw [Function.update_of_ne hcb]
    simp only [assembledResidual, hc, mindTrace_update_value]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [mindValue_update_value]
    simp [hcb]

/-- 02.9, D4: on the constructed run, if a content's activity is zero throughout [t0,t], each of
its traces decays exactly as r(t0)e^{−λ(t−t0)}, so a positive trace stays positive. -/
theorem trace_zero_activity_decay (G : PhysicalGlobalData N n T Λ) {t0 t : ℝ} (h0 : 0 ≤ t0)
    (ht : t0 ≤ t) (i : Fin N) (hx : ∀ s ∈ Icc t0 t, mindActivity (G.state s) i = 0) (l : Λ) :
    mindTrace (G.state t) i l =
      mindTrace (G.state t0) i l * Real.exp (-(G.data.rate l) * (t - t0)) := by
  set κr := G.data.rate l
  let f : ℝ → ℝ := fun s ↦ mindTrace (G.state s) i l * Real.exp (κr * s)
  have hfc : ContinuousOn f (Icc t0 t) := by
    apply Continuous.continuousOn
    exact ((continuous_apply _).comp G.state.continuous).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hderiv : ∀ s ∈ Ico t0 t, HasDerivWithinAt f 0 (Ici s) s := by
    intro s hs
    have hs0 : 0 ≤ s := h0.trans hs.1
    have hr := (physicalGlobal_trace_derivative G s hs0 i l).mono (Ici_subset_Ici.mpr hs0)
    have he : HasDerivWithinAt (fun s ↦ Real.exp (κr * s)) (κr * Real.exp (κr * s)) (Ici s) s := by
      have := ((hasDerivAt_id s).const_mul κr).exp
      simpa [mul_comm] using this.hasDerivWithinAt
    have hp := hr.mul he
    convert hp using 1
    rw [hx s ⟨hs.1, hs.2.le⟩]
    ring
  have hconst := constant_of_has_deriv_right_zero hfc hderiv t ⟨ht, le_rfl⟩
  simp only [f] at hconst
  have hpos : Real.exp (κr * t) ≠ 0 := (Real.exp_pos _).ne'
  have he : Real.exp (-κr * (t - t0)) = Real.exp (κr * t0) / Real.exp (κr * t) := by
    rw [← Real.exp_sub]; ring_nf
  rw [he]
  field_simp
  linarith [hconst]

/-- 02.15 (15.1): D4's trace from zero, λ∫₀ᵗe^{−λ(t−s)}z(s)ds, driven by an integrable
comparison activity z at trace rate λ. -/
def pulseTrace (rate : ℝ) (z : ℝ → ℝ) (t : ℝ) : ℝ :=
  rate * ∫ s in (0 : ℝ)..t, Real.exp (-rate * (t - s)) * z s

/-- 02.18 (18.3): for positive gain a, other load plus floor K, level and duration d, with
g+level/F<1 where F=1−e^{−νd}, the held-target peak [aI/(K+aI)−g]_+F from rest reaches the
level exactly when I is at least (K/a)(g+level/F)/(1−g−level/F). -/
theorem visibility_boundary {ν g level a K d I : ℝ} (hν : 0 < ν) (ha : 0 < a) (hK : 0 < K)
    (hl : 0 < level) (hd : 0 < d) (hI : 0 ≤ I)
    (hrange : g + level / (1 - Real.exp (-ν * d)) < 1) :
    level ≤ referenceActivity ν (max (a * I / (K + a * I) - g) 0) 0 d ↔
      K / a * (g + level / (1 - Real.exp (-ν * d))) /
        (1 - g - level / (1 - Real.exp (-ν * d))) ≤ I := by
  set F := 1 - Real.exp (-ν * d) with hF
  have hFp : 0 < F := by
    have : Real.exp (-ν * d) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hpeak : referenceActivity ν (max (a * I / (K + a * I) - g) 0) 0 d =
      max (a * I / (K + a * I) - g) 0 * F := by
    simp only [referenceActivity, hF]; ring
  rw [hpeak]
  have hden : 0 < 1 - g - level / F := by linarith
  have hKa : 0 < K + a * I := by positivity
  have hrw : K / a * (g + level / F) / (1 - g - level / F) =
      K * (g + level / F) / (a * (1 - g - level / F)) := by
    field_simp
  rw [hrw, div_le_iff₀ (by positivity)]
  constructor
  · intro h
    have hpos : 0 < max (a * I / (K + a * I) - g) 0 := by
      by_contra hn
      push Not at hn
      have : max (a * I / (K + a * I) - g) 0 * F ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn hFp.le
      linarith
    have hmx : max (a * I / (K + a * I) - g) 0 = a * I / (K + a * I) - g := by
      rcases le_total (a * I / (K + a * I) - g) 0 with h0 | h0
      · rw [max_eq_right h0] at hpos; exact absurd hpos (lt_irrefl 0)
      · exact max_eq_left h0
    rw [hmx] at h
    have h1 : level / F ≤ a * I / (K + a * I) - g := by
      rw [div_le_iff₀ hFp]; linarith
    have h2 : g + level / F ≤ a * I / (K + a * I) := by linarith
    rw [le_div_iff₀ hKa] at h2
    nlinarith
  · intro h
    have h2 : g + level / F ≤ a * I / (K + a * I) := by
      rw [le_div_iff₀ hKa]; nlinarith
    have h3 : level / F ≤ max (a * I / (K + a * I) - g) 0 := le_max_of_le_left (by linarith)
    rwa [div_le_iff₀ hFp] at h3

/-- 02.18 (18.4)–(18.5): the boundary intensity's energy in units Kα/(aν) is
(νd/F)(1+gF/α)/(1−g−α/F), and under νd≤δt, gF/α≤δg, g+α/F≤δn<1 it lies between 1 and
e^{δt}(1+δg)/(1−δn). -/
theorem visibility_energy {ν g level d δt δg δn : ℝ} (hν : 0 < ν) (hl : 0 < level) (hd : 0 < d)
    (hg : 0 ≤ g) (hrange : g + level / (1 - Real.exp (-ν * d)) < 1)
    (hδt : ν * d ≤ δt) (hδg : g * (1 - Real.exp (-ν * d)) / level ≤ δg)
    (hδn : g + level / (1 - Real.exp (-ν * d)) ≤ δn) (hδn1 : δn < 1) (a K : ℝ) (ha : 0 < a)
    (hK : 0 < K) :
    let F := 1 - Real.exp (-ν * d)
    let I0 := K / a * (g + level / F) / (1 - g - level / F)
    I0 * d / (K * level / (a * ν)) = ν * d / F * ((1 + g * F / level) / (1 - g - level / F)) ∧
    1 ≤ I0 * d / (K * level / (a * ν)) ∧
    I0 * d / (K * level / (a * ν)) ≤ Real.exp δt * (1 + δg) / (1 - δn) := by
  intro F I0
  have hFp : 0 < F := by
    have : Real.exp (-ν * d) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    simp only [F]; linarith
  have hden : 0 < 1 - g - level / F := by simp only [F]; linarith
  have hid : I0 * d / (K * level / (a * ν)) =
      ν * d / F * ((1 + g * F / level) / (1 - g - level / F)) := by
    simp only [I0]
    field_simp
    ring
  have hFle : F ≤ ν * d := by
    have := Real.add_one_le_exp (-ν * d)
    simp only [F]; linarith
  have hlow : 1 ≤ ν * d / F := (one_le_div hFp).mpr hFle
  have hup : ν * d / F ≤ Real.exp (ν * d) := by
    rw [div_le_iff₀ hFp]
    have h1 := Real.add_one_le_exp (ν * d)
    have h2 : Real.exp (ν * d) * F = Real.exp (ν * d) - 1 := by
      simp only [F]
      rw [mul_sub, mul_one, ← Real.exp_add]
      simp
    rw [h2]; linarith
  have hnum : 1 ≤ 1 + g * F / level := by
    have : 0 ≤ g * F / level := by positivity
    linarith
  have hfrac1 : 1 ≤ (1 + g * F / level) / (1 - g - level / F) := by
    rw [le_div_iff₀ hden]
    have : 0 ≤ g + level / F := by positivity
    linarith
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ _ := mul_le_mul hlow hfrac1 zero_le_one (by positivity)
  · rw [hid]
    have hgF : g * F / level ≤ δg := by simpa [F] using hδg
    have h1n : 1 - δn ≤ 1 - g - level / F := by simp only [F]; linarith
    have hpos1n : 0 < 1 - δn := by linarith
    have hfrac : (1 + g * F / level) / (1 - g - level / F) ≤ (1 + δg) / (1 - δn) := by
      apply div_le_div₀ (by linarith [hnum]) (by linarith) hpos1n h1n
    have he : Real.exp (ν * d) ≤ Real.exp δt := Real.exp_le_exp.mpr hδt
    calc ν * d / F * ((1 + g * F / level) / (1 - g - level / F))
        ≤ Real.exp δt * ((1 + δg) / (1 - δn)) :=
          mul_le_mul (hup.trans he) hfrac (by positivity) (Real.exp_pos _).le
      _ = Real.exp δt * (1 + δg) / (1 - δn) := by ring

/-- 02.20 RP16: for a held target T with x0<ϑ−ε, ϑ+ε<T and ε≥0, the shifted passage times
differ from the reference one by ν⁻¹log(1+ε/(T−ϑ)) and −ν⁻¹log(1−ε/(T−ϑ)). -/
theorem shifted_passage_differences {ν Tr x0 θ ε : ℝ} (hε : 0 ≤ ε) (hlow : x0 < θ - ε)
    (hup : θ + ε < Tr) :
    passageTime ν Tr x0 θ - passageTime ν Tr x0 (θ - ε) = Real.log (1 + ε / (Tr - θ)) / ν ∧
    passageTime ν Tr x0 (θ + ε) - passageTime ν Tr x0 θ = -Real.log (1 - ε / (Tr - θ)) / ν := by
  have h1 : 0 < Tr - x0 := by linarith
  have h2 : 0 < Tr - θ := by linarith
  have h3 : 0 < Tr - (θ - ε) := by linarith
  have h4 : 0 < Tr - (θ + ε) := by linarith
  have e1 : 1 + ε / (Tr - θ) = (Tr - (θ - ε)) / (Tr - θ) := by field_simp; ring
  have e2 : 1 - ε / (Tr - θ) = (Tr - (θ + ε)) / (Tr - θ) := by field_simp; ring
  simp only [passageTime]
  rw [e1, e2, Real.log_div h1.ne' h2.ne', Real.log_div h1.ne' h3.ne', Real.log_div h1.ne' h4.ne',
    Real.log_div h3.ne' h2.ne', Real.log_div h4.ne' h2.ne']
  constructor <;> ring

/-- 02.16 (16.2): the accumulated feedback B(s,T) of a presence profile h at horizon τ. -/
def shockFeedback (τ : ℝ) (h : ℝ → ℝ) (Tt s : ℝ) : ℝ :=
  (h s ^ 2 - h Tt ^ 2) / 2 + (1 / τ) * ∫ u in s..Tt, h u ^ 2

/-- 02.16 (16.2): the learned factor z_Q(T) for total squared presence Q. -/
def learnedFactor (η τ : ℝ) (h R : ℝ → ℝ) (Tt Q : ℝ) : ℝ :=
  η * ∫ s in (0 : ℝ)..Tt, R s * (h s * Real.exp (-η * Q * shockFeedback τ h Tt s))

/-- 02.16 (16.2): for a continuous presence profile the accumulated feedback B(s,T) is
continuous in s; its integral term is a primitive of h². -/
theorem shockFeedback_continuous (τ : ℝ) {h : ℝ → ℝ} (hh : Continuous h) (Tt : ℝ) :
    Continuous (shockFeedback τ h Tt) := by
  unfold shockFeedback
  have hp : Continuous (fun s ↦ ∫ u in s..Tt, h u ^ 2) := by
    have := intervalIntegral.continuous_primitive (μ := volume) (f := fun u ↦ h u ^ 2)
      (fun a b ↦ (hh.pow 2).intervalIntegrable a b) Tt
    have he : (fun s ↦ ∫ u in s..Tt, h u ^ 2) = fun s ↦ -∫ u in Tt..s, h u ^ 2 := by
      funext s; exact intervalIntegral.integral_symm _ _
    rw [he]; exact this.neg
  exact (((hh.pow 2).sub continuous_const).div_const 2).add (continuous_const.mul hp)

/-- 02.16 (16.3): from the learned factor (16.2), the light's value gap between single and
compound training is at least the closed-form finite sum over disjoint shock intervals with
lower bounds on presence and delivery and bounds on the feedback, when delivery is zero off
the shocks and the feedback is positive on them. -/
theorem finite_shock_bound {η τ pL q QS Tt : ℝ} (hη : 0 < η) (hpL : 0 < pL) (hq : 0 < q)
    (hQS : 0 ≤ QS) (hT : 0 ≤ Tt) {h R : ℝ → ℝ} (hh : Continuous h)
    (hR : IntervalIntegrable R volume 0 Tt) (hRnn : ∀ s, 0 ≤ R s) (hhnn : ∀ s, 0 ≤ h s)
    {m : ℕ} (a len hj Rj Bminus Bplus : Fin m → ℝ) (hlen : ∀ j, 0 < len j)
    (hin : ∀ j, 0 ≤ a j ∧ a j + len j ≤ Tt)
    (hdisj : ∀ j k, j ≠ k → Disjoint (Icc (a j) (a j + len j)) (Icc (a k) (a k + len k)))
    (hoff : ∀ s ∈ Icc 0 Tt, (∀ j, s ∉ Icc (a j) (a j + len j)) → R s = 0)
    (hbounds : ∀ j, ∀ s ∈ Icc (a j) (a j + len j), hj j ≤ h s ∧ Rj j ≤ R s ∧
      Bminus j ≤ shockFeedback τ h Tt s ∧ shockFeedback τ h Tt s ≤ Bplus j)
    (hhj : ∀ j, 0 ≤ hj j) (hRj : ∀ j, 0 ≤ Rj j) (hB : ∀ j, 0 < Bminus j) :
    η * pL * ∑ j, len j * hj j * Rj j * Real.exp (-η * QS * Bplus j) *
        (1 - Real.exp (-η * q ^ 2 * Bminus j)) ≤
      pL * learnedFactor η τ h R Tt QS - pL * learnedFactor η τ h R Tt (QS + q ^ 2) := by
  set B := shockFeedback τ h Tt with hBdef
  have hBc : Continuous B := shockFeedback_continuous τ hh Tt
  let g : ℝ → ℝ := fun s ↦ h s * Real.exp (-η * QS * B s) * (1 - Real.exp (-η * q ^ 2 * B s))
  have hgc : Continuous g := by
    apply Continuous.mul (hh.mul (Real.continuous_exp.comp (continuous_const.mul hBc)))
    exact continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul hBc))
  have hiS : IntervalIntegrable (fun s ↦ R s * (h s * Real.exp (-η * QS * B s))) volume 0 Tt :=
    hR.mul_continuousOn ((hh.mul (Real.continuous_exp.comp
      (continuous_const.mul hBc))).continuousOn)
  have hiC : IntervalIntegrable (fun s ↦ R s * (h s * Real.exp (-η * (QS + q ^ 2) * B s)))
      volume 0 Tt :=
    hR.mul_continuousOn ((hh.mul (Real.continuous_exp.comp
      (continuous_const.mul hBc))).continuousOn)
  have hdiff : pL * learnedFactor η τ h R Tt QS - pL * learnedFactor η τ h R Tt (QS + q ^ 2) =
      η * pL * ∫ s in (0 : ℝ)..Tt, R s * g s := by
    unfold learnedFactor
    rw [← hBdef]
    have : (∫ s in (0 : ℝ)..Tt, R s * (h s * Real.exp (-η * QS * B s))) -
        (∫ s in (0 : ℝ)..Tt, R s * (h s * Real.exp (-η * (QS + q ^ 2) * B s))) =
        ∫ s in (0 : ℝ)..Tt, R s * g s := by
      rw [← intervalIntegral.integral_sub hiS hiC]
      congr 1
      funext s
      have he : Real.exp (-η * (QS + q ^ 2) * B s) =
          Real.exp (-η * QS * B s) * Real.exp (-η * q ^ 2 * B s) := by
        rw [← Real.exp_add]; ring_nf
      simp only [g, he]
      ring
    calc _ = η * pL * ((∫ s in (0 : ℝ)..Tt, R s * (h s * Real.exp (-η * QS * B s))) -
          (∫ s in (0 : ℝ)..Tt, R s * (h s * Real.exp (-η * (QS + q ^ 2) * B s)))) := by ring
      _ = _ := by rw [this]
  rw [hdiff]
  -- the piecewise lower function
  let c : Fin m → ℝ := fun j ↦ hj j * Rj j * Real.exp (-η * QS * Bplus j) *
    (1 - Real.exp (-η * q ^ 2 * Bminus j))
  let low : ℝ → ℝ := fun s ↦ ∑ j, (Ioc (a j) (a j + len j)).indicator (fun _ ↦ c j) s
  have hc0 (j : Fin m) : 0 ≤ c j := by
    have : 0 ≤ 1 - Real.exp (-η * q ^ 2 * Bminus j) := by
      have : Real.exp (-η * q ^ 2 * Bminus j) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hB j, sq_nonneg q, mul_pos hη (pow_pos hq 2)])
      linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (hhj j) (hRj j)) (Real.exp_pos _).le) this
  have hcle (j : Fin m) (s : ℝ) (hs : s ∈ Icc (a j) (a j + len j)) : c j ≤ R s * g s := by
    obtain ⟨h1, h2, h3, h4⟩ := hbounds j s hs
    have e1 : Real.exp (-η * QS * Bplus j) ≤ Real.exp (-η * QS * B s) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hη.le hQS])
    have e2 : 1 - Real.exp (-η * q ^ 2 * Bminus j) ≤ 1 - Real.exp (-η * q ^ 2 * B s) := by
      have : Real.exp (-η * q ^ 2 * B s) ≤ Real.exp (-η * q ^ 2 * Bminus j) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_pos hη (pow_pos hq 2)])
      linarith
    have e3 : 0 ≤ 1 - Real.exp (-η * q ^ 2 * Bminus j) := by
      have : Real.exp (-η * q ^ 2 * Bminus j) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hB j, mul_pos hη (pow_pos hq 2)])
      linarith
    simp only [c, g]
    calc hj j * Rj j * Real.exp (-η * QS * Bplus j) * (1 - Real.exp (-η * q ^ 2 * Bminus j))
        ≤ h s * R s * Real.exp (-η * QS * B s) * (1 - Real.exp (-η * q ^ 2 * B s)) := by
          have k1 : hj j * Rj j ≤ h s * R s := mul_le_mul h1 h2 (hRj j) (hhnn s)
          have k2 : hj j * Rj j * Real.exp (-η * QS * Bplus j) ≤
              h s * R s * Real.exp (-η * QS * B s) :=
            mul_le_mul k1 e1 (Real.exp_pos _).le (mul_nonneg (hhnn s) (hRnn s))
          exact mul_le_mul k2 e2 e3
            (mul_nonneg (mul_nonneg (hhnn s) (hRnn s)) (Real.exp_pos _).le)
      _ = R s * (h s * Real.exp (-η * QS * B s) * (1 - Real.exp (-η * q ^ 2 * B s))) := by ring
  have hlow_le : ∀ s ∈ Icc (0 : ℝ) Tt, low s ≤ R s * g s := by
    intro s hs
    by_cases hex : ∃ j, s ∈ Ioc (a j) (a j + len j)
    · obtain ⟨j, hjs⟩ := hex
      have hsum : low s = c j := by
        simp only [low]
        rw [Finset.sum_eq_single j]
        · simp [hjs]
        · intro k _ hk
          have hks : s ∉ Ioc (a k) (a k + len k) := by
            intro hk'
            exact (Set.disjoint_left.mp (hdisj j k (Ne.symm hk)) (Ioc_subset_Icc_self hjs))
              (Ioc_subset_Icc_self hk')
          simp [hks]
        · simp
      rw [hsum]
      exact hcle j s (Ioc_subset_Icc_self hjs)
    · push Not at hex
      have hsum : low s = 0 := by
        simp only [low]
        apply Finset.sum_eq_zero
        intro j _
        simp [hex j]
      rw [hsum]
      by_cases hin' : ∃ j, s ∈ Icc (a j) (a j + len j)
      · obtain ⟨j, hjs⟩ := hin'
        exact (hc0 j).trans (hcle j s hjs)
      · push Not at hin'
        rw [hoff s hs hin', zero_mul]
  have hind (j : Fin m) : IntervalIntegrable
      (fun s ↦ (Ioc (a j) (a j + len j)).indicator (fun _ ↦ c j) s) volume 0 Tt :=
    (intervalIntegrable_const (c := c j)).mono_fun'
      (aestronglyMeasurable_const.indicator measurableSet_Ioc) (by
        filter_upwards with s
        simp only [Set.indicator]
        split_ifs
        · simp [abs_of_nonneg (hc0 j)]
        · simpa using hc0 j)
  have hlowint : IntervalIntegrable low volume 0 Tt := by
    have he : low = ∑ j, fun s ↦ (Ioc (a j) (a j + len j)).indicator (fun _ ↦ c j) s := by
      funext s; simp [low, Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum Finset.univ (fun j _ ↦ hind j)
  have hone (j : Fin m) : (∫ s in (0 : ℝ)..Tt, (Ioc (a j) (a j + len j)).indicator
      (fun _ ↦ c j) s) = len j * c j := by
    rw [intervalIntegral.integral_of_le hT, setIntegral_indicator measurableSet_Ioc]
    have hsub : Ioc 0 Tt ∩ Ioc (a j) (a j + len j) = Ioc (a j) (a j + len j) := by
      apply inter_eq_right.mpr
      exact Ioc_subset_Ioc (hin j).1 (hin j).2
    rw [hsub, setIntegral_const, Real.volume_real_Ioc_of_le (by linarith [hlen j])]
    simp only [smul_eq_mul]
    ring
  have hint : (∫ s in (0 : ℝ)..Tt, low s) = ∑ j, len j * c j := by
    simp only [low]
    rw [intervalIntegral.integral_finsetSum (fun j _ ↦ hind j)]
    exact Finset.sum_congr rfl (fun j _ ↦ hone j)
  have hmono : (∫ s in (0 : ℝ)..Tt, low s) ≤ ∫ s in (0 : ℝ)..Tt, R s * g s :=
    intervalIntegral.integral_mono_on hT hlowint (hR.mul_continuousOn hgc.continuousOn) hlow_le
  rw [hint] at hmono
  have : ∑ j, len j * hj j * Rj j * Real.exp (-η * QS * Bplus j) *
      (1 - Real.exp (-η * q ^ 2 * Bminus j)) = ∑ j, len j * c j := by
    apply Finset.sum_congr rfl; intro j _; simp only [c]; ring
  rw [this]
  have hηp : 0 ≤ η * pL := by positivity
  calc η * pL * ∑ j, len j * c j ≤ η * pL * ∫ s in (0 : ℝ)..Tt, R s * g s :=
        mul_le_mul_of_nonneg_left hmono hηp

/-- 02.16 (16.1)–(16.2): the learned factor solves the scalar equation: at every T in (0,Tt)
where the delivery R is continuous, with h differentiable, z_Q(T) has derivative
ηh(T){R(T)+Q(h'(T)−h(T)/τ)z_Q(T)}; B(s,T) splits as φ(s)−φ(T) with φ=h²/2−(1/τ)∫₀h². -/
theorem learnedFactor_hasDerivAt {η τ Q Tt T : ℝ} {h h' R : ℝ → ℝ}
    (hh : ∀ t, HasDerivAt h (h' t) t) (hR : IntervalIntegrable R volume 0 Tt)
    (hT : T ∈ Ioo 0 Tt) (hRc : ContinuousAt R T) :
    HasDerivAt (fun t ↦ learnedFactor η τ h R t Q)
      (η * h T * (R T + Q * (h' T - h T / τ) * learnedFactor η τ h R T Q)) T := by
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun t ↦ (hh t).continuousAt
  have hc2 : Continuous (fun u ↦ h u ^ 2) := hc.pow 2
  let G : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, h u ^ 2
  let φ : ℝ → ℝ := fun x ↦ h x ^ 2 / 2 - (1 / τ) * G x
  have hB (t s : ℝ) : shockFeedback τ h t s = φ s - φ t := by
    simp only [shockFeedback, φ, G]
    rw [← intervalIntegral.integral_interval_sub_left (hc2.intervalIntegrable 0 t)
      (hc2.intervalIntegrable 0 s)]
    ring
  let g : ℝ → ℝ := fun s ↦ R s * (h s * Real.exp (-η * Q * φ s))
  have hform : (fun t ↦ learnedFactor η τ h R t Q) =
      fun t ↦ η * Real.exp (η * Q * φ t) * ∫ s in (0 : ℝ)..t, g s := by
    funext t
    simp only [learnedFactor, hB]
    rw [mul_assoc]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    simp only [g]
    rw [show -η * Q * (φ s - φ t) = η * Q * φ t + -η * Q * φ s by ring, Real.exp_add]
    ring
  have hφc : Continuous φ := by
    have hG : Continuous G := by
      have := intervalIntegral.continuous_primitive (μ := volume) (f := fun u ↦ h u ^ 2)
        (fun a b ↦ hc2.intervalIntegrable a b) 0
      exact this
    exact (hc2.div_const 2).sub (continuous_const.mul hG)
  have hφ : HasDerivAt φ (h T * h' T - (1 / τ) * h T ^ 2) T := by
    have h1 : HasDerivAt (fun x ↦ h x ^ 2 / 2) (h T * h' T) T := by
      have := ((hh T).pow 2).div_const 2
      convert this using 1
      simp
      ring
    have h2 : HasDerivAt G (h T ^ 2) T := (hc2.integral_hasStrictDerivAt 0 T).hasDerivAt
    exact h1.sub (h2.const_mul (1 / τ))
  have hgc : Continuous (fun s ↦ h s * Real.exp (-η * Q * φ s)) :=
    hc.mul (Real.continuous_exp.comp (continuous_const.mul hφc))
  have hgi : IntervalIntegrable g volume 0 T :=
    (hR.mono_set (by
      rw [uIcc_of_le hT.1.le, uIcc_of_le (hT.1.trans hT.2).le]
      exact Icc_subset_Icc le_rfl hT.2.le)).mul_continuousOn hgc.continuousOn
  have hgm : StronglyMeasurableAtFilter g (𝓝 T) := by
    have hm : AEStronglyMeasurable g (volume.restrict (Ioc 0 Tt)) :=
      (hR.1.aestronglyMeasurable).mul hgc.aestronglyMeasurable
    exact AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hm (Ioc_mem_nhds hT.1 hT.2)
  have hgT : ContinuousAt g T := hRc.mul hgc.continuousAt
  have hI := intervalIntegral.integral_hasDerivAt_right hgi hgm hgT
  have hE : HasDerivAt (fun t ↦ η * Real.exp (η * Q * φ t))
      (η * (Real.exp (η * Q * φ T) * (η * Q * (h T * h' T - (1 / τ) * h T ^ 2)))) T :=
    ((hφ.const_mul (η * Q)).exp).const_mul η
  rw [hform]
  convert hE.mul hI using 1
  simp only [g]
  have hz : learnedFactor η τ h R T Q = η * Real.exp (η * Q * φ T) * ∫ s in (0 : ℝ)..T, g s :=
    congrFun hform T
  rw [hz]
  have he : Real.exp (-η * Q * φ T) = (Real.exp (η * Q * φ T))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  have hpos := (Real.exp_pos (η * Q * φ T)).ne'
  simp only [g]
  rw [he]
  field_simp
  ring

omit [Fintype T] in
/-- 02.16 (16.1): with presences separable as γ_j h, presence rates γ_j h', values at the aversive
element γ_j z, delivery R and the response linear at that element, III's systematic change of
content i's value there is γ_i η h{R+Q(h'−h/τ)z} with Q=Σγ_j²: one scalar equation for z. -/
theorem separable_value_drift {C : Type*} [Fintype C] (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (b : Fin n) (τ : T) (γ : C → ℝ) {hv hd z R : ℝ}
    (hpres : ∀ j, d.presence (mindTrace s j) = γ j * hv)
    (hrate : ∀ j, assembledPresenceRate d s j = γ j * hd)
    (hvalue : ∀ j, mindValue s j b τ = γ j * z) (hreward : d.reward u b = R)
    (hlinear : d.response (assembledResidual d u s τ) b = assembledResidual d u s τ b) (i : C) :
    assembledDrift d u q s (.inr (.inr (.inl (i, b, τ)))) =
      γ i * (d.η b * hv * (R + (∑ j, γ j ^ 2) * (hd - hv / d.τ τ) * z)) := by
  simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl]
  rw [hlinear]
  simp only [assembledResidual, hpres, hrate, hvalue, hreward]
  rw [Finset.sum_mul, Finset.sum_mul]
  have : ∀ j, (γ j * hd - γ j * hv / d.τ τ) * (γ j * z) = γ j ^ 2 * (hd - hv / d.τ τ) * z := by
    intro j; ring
  simp only [this]
  ring

/-- 02.1: every recorded global event of either native clock satisfies that clock's guard
at its own time on the constructed path. -/
theorem physicalGlobal_event_guard (G : PhysicalGlobalData N n T Λ) (c : Bool) (j : ℕ)
    {t : ℝ} {i : Fin N} (he : G.event c j = some (t, i)) :
    0 ≤ G.reads.guards c (G.realPath t) i := by
  have ht0 : 0 ≤ t := physicalGlobal_event_nonneg G c j (t, i) he
  let H : ℝ≥0 := ⟨t, ht0⟩
  have hf : G.finiteEvent H c j = some (t, i) := by
    rw [physicalGlobal_event_eq, he]
    simp only [censorNativeEvent]
    split_ifs with hle
    · rfl
    · exact absurd (le_refl t) hle
  rw [← physicalGlobal_native_event] at hf
  exact (((G.native H c).search j).attained t i hf).2.2

/-- 02.1: the finite history with one focus on content i at time s and no other event. -/
def oneFocusHistory {C : Type*} (s : ℝ) (i : C) : FiniteActionHistory C :=
  ⟨fun k ↦ if k = 0 then (s, Sum.inl i) else emptyActionSlot C, ⟨1, fun k hk ↦ by
    simp [show k ≠ 0 by omega]⟩⟩

/-- 02.1: the attention pulse depends on the record, not on the time alone: at the same time
s, the empty record gives pulse 0 and a focus on i at s gives pulse 1, for any positive pause. -/
theorem historyPulse_witness {C : Type*} {ρ s : ℝ} (hρ : 0 < ρ) (i : C) :
    historyPulse ρ (emptyHistory C) s i = 0 ∧ historyPulse ρ (oneFocusHistory s i) s i = 1 := by
  constructor
  · unfold historyPulse
    split_ifs with hk
    · obtain ⟨k, hk, _⟩ := hk
      simp [emptyHistory, emptyActionSlot] at hk
    · rfl
  · unfold historyPulse
    split_ifs with hk
    · rfl
    · exact absurd ⟨0, by simp [oneFocusHistory], by simp [oneFocusHistory],
        by simp [oneFocusHistory]; linarith⟩ hk

/-- 02.1, built case: in the base instance at the zero state with zero input, the activity
drift with attention pulse 1 differs from that with pulse 0. -/
theorem base_pulse_drift :
    assembledDrift (baseInstance 1).drift 0 (fun _ ↦ 1) 0 (.inr (.inl 0)) ≠
      assembledDrift (baseInstance 1).drift 0 (fun _ ↦ 0) 0 (.inr (.inl 0)) := by
  simp [assembledDrift, normalizedTarget, pool, assembledInputs, rawInput, baseInstance,
    EquationInstance.drift, oneContentDriftData, mindActivity, mindRelation, mindTrace]
  norm_num

variable {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- For any case of noise. At the constant case this theorem is
`result_02_1_clause_4`. -/
theorem result_02_1_clause_4_general (E : NoiseExperiment Ω N n T Λ J 𝒩) (z : Ω) (t : ℝ≥0) :
    let G := E.data.toPhysicalNoiseData.globalData z
    (∀ i, i ∉ E.mind.sensed → G.input t i = 0) ∧ (∀ i, 0 ≤ G.input t i) ∧
    E.mind.primary ⊆ E.mind.sensed ∧
    ∀ u : Fin N → ℝ, G.data.reward u = E.mind.delivery (fun i ↦ u i.val) := by
  intro G
  let S := E.data.toPhysicalNoiseData
  refine ⟨?_, fun i ↦ (constructed_input_physical S).1 t z i, E.admission.primary_sensed,
    fun u ↦ rfl⟩
  intro i hi
  change (S.globalData z).input t i = 0
  rw [constructed_input_formula]
  split_ifs
  · exact E.world.off_sensed z _ (((S.globalData z).toFinite t).coupledHistory false).property
      t t.coe_nonneg i hi
  · rfl

/-- For any case of noise. At the constant case this theorem is
`result_02_1_clause_5`. -/
theorem result_02_1_clause_5_general (E : NoiseExperiment Ω N n T Λ J 𝒩) (z : Ω) (t : ℝ)
    (ht : 0 ≤ t) (i : Fin N) :
    let G := E.data.toPhysicalNoiseData.globalData z
    let I : ℝ → Fin N → ℝ := fun s j ↦ G.data.drive (G.input s j) (G.pulse s j)
      (mindValue (G.state s) j) + G.data.residue (mindTrace (G.state s) j) +
        ∑ l, mindRelation (G.state s) j l * mindActivity (G.state s) l
    mindActivity (G.state t) i = mindActivity (G.state 0) i +
      (∫ s in (0 : ℝ)..t, G.data.activity.ν *
        (max (G.data.transform.ψ (I s i) /
          (G.data.activity.σ + ∑ j, G.data.transform.ψ (I s j)) - G.data.activity.g) 0 -
          mindActivity (G.state s) i)) +
      G.driver t.toNNReal (.inr (.inl i)) + G.realPush t i := by
  intro G I
  have h := physicalGlobal_coordinate_equation G t ht (.inr (.inl i))
  simpa [assembledDrift, normalizedTarget, pool, assembledInputs, rawInput, mindActivity, I] using h
/-- For any case of noise. At the constant case this theorem is
`result_02_9_clause_1`. -/
theorem result_02_9_clause_1_general (E : NoiseExperiment Ω N n T Λ J 𝒩) (z : Ω) (t : ℝ)
    (ht : 0 ≤ t) :
    let G := E.data.toPhysicalNoiseData.globalData z
    let p : Fin N → ℝ := fun j ↦ G.data.presence (mindTrace (G.state t) j)
    let χ : Fin N → ℝ := fun j ↦ assembledPresenceRate G.data (G.state t) j
    (∀ j, HasDerivWithinAt (fun s ↦ G.data.presence (mindTrace (G.state s) j)) (χ j)
      (Ici 0) t) ∧
    ∀ i b a, assembledDrift G.data (G.input t) (G.pulse t) (G.state t)
      (.inr (.inr (.inl (i, b, a)))) =
      p i * (G.data.η b * G.data.response (fun c ↦ G.data.reward (G.input t) c +
        ∑ j, χ j * mindValue (G.state t) j c a -
          (∑ j, p j * mindValue (G.state t) j c a) / G.data.τ a) b) := by
  intro G p χ
  refine ⟨fun j ↦ physicalGlobal_presence_derivative G
    (canonicalPresence_hasFDeriv E.data.data E.data.presence_differentiable) t ht j, ?_⟩
  intro i b a
  have hr : assembledResidual G.data (G.input t) (G.state t) a = fun c ↦
      G.data.reward (G.input t) c + ∑ j, χ j * mindValue (G.state t) j c a -
        (∑ j, p j * mindValue (G.state t) j c a) / G.data.τ a := by
    funext c
    simp only [assembledResidual]
    rw [Finset.sum_div, add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [χ, p]
    ring
  simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, hr, p]
  ring

/-- For any case of noise. At the constant case this theorem is
`result_02_9_clause_4`. -/
theorem result_02_9_clause_4_general (E : NoiseExperiment Ω N n T Λ J 𝒩)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i j : Fin N) (a b : Fin n) (τ : T)
    {Dk : ℝ}
    (hk : HasDerivAt (fun r ↦ E.data.toPhysicalNoiseData.data.response (Function.update
      (assembledResidual E.data.toPhysicalNoiseData.data u s τ) b r) a) Dk
      (assembledResidual E.data.toPhysicalNoiseData.data u s τ b)) :
    let d := E.data.toPhysicalNoiseData.data
    let D := d.presence (mindTrace s i) * d.η a * Dk *
      (assembledPresenceRate d s j - d.presence (mindTrace s j) / d.τ τ)
    HasDerivAt (fun r ↦ assembledDrift d u q (Function.update s (.inr (.inr (.inl (j, b, τ)))) r)
        (.inr (.inr (.inl (i, a, τ))))) D (mindValue s j b τ) ∧
      (D ≠ 0 ↔ d.presence (mindTrace s i) ≠ 0 ∧ Dk ≠ 0 ∧
        assembledPresenceRate d s j ≠ d.presence (mindTrace s j) / d.τ τ) := by
  intro d D
  constructor
  · have hfun : (fun r ↦ assembledDrift d u q (Function.update s (.inr (.inr (.inl (j, b, τ)))) r)
        (.inr (.inr (.inl (i, a, τ))))) = fun r ↦ d.presence (mindTrace s i) * d.η a *
          d.response (Function.update (assembledResidual d u s τ) b
            (assembledResidual d u s τ b + (assembledPresenceRate d s j -
              d.presence (mindTrace s j) / d.τ τ) * (r - mindValue s j b τ))) a := by
      funext r
      simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, mindTrace_update_value,
        assembledResidual_update_value]
    rw [hfun]
    have hlin : HasDerivAt (fun r ↦ assembledResidual d u s τ b + (assembledPresenceRate d s j -
        d.presence (mindTrace s j) / d.τ τ) * (r - mindValue s j b τ))
        (assembledPresenceRate d s j - d.presence (mindTrace s j) / d.τ τ) (mindValue s j b τ) := by
      simpa using (((hasDerivAt_id (mindValue s j b τ)).sub_const (mindValue s j b τ)).const_mul
        (assembledPresenceRate d s j - d.presence (mindTrace s j) / d.τ τ)).const_add
          (assembledResidual d u s τ b)
    have hk' : HasDerivAt (fun r ↦ d.response (Function.update (assembledResidual d u s τ) b r) a)
        Dk (assembledResidual d u s τ b + (assembledPresenceRate d s j -
          d.presence (mindTrace s j) / d.τ τ) * (mindValue s j b τ - mindValue s j b τ)) := by
      simpa using hk
    have hc := (hk'.comp (mindValue s j b τ) hlin).const_mul (d.presence (mindTrace s i) * d.η a)
    convert hc using 1
    · simp only [Function.comp_def]
    · dsimp only [D]
      ring
  · have hη : d.η a ≠ 0 := (E.admission.learning_positive a).ne'
    simp only [D, ne_eq, mul_eq_zero, sub_eq_zero, hη, not_or]
    tauto

/-- For any case of noise. At the constant case this theorem is
`result_02_9_clause_5`. -/
theorem result_02_9_clause_5_general (E : NoiseExperiment Ω N n T Λ J 𝒩) (z : Ω) (t : ℝ)
    (τ : T) :
    let G := E.data.toPhysicalNoiseData.globalData z
    let d := G.data
    let δ := assembledResidual d (G.input t) (G.state t) τ
    ((δ = 0 → ∀ i b, assembledDrift d (G.input t) (G.pulse t) (G.state t)
      (.inr (.inr (.inl (i, b, τ)))) = 0) ∧
    ∀ i b, assembledDrift d (G.input t) (G.pulse t) (G.state t) (.inr (.inr (.inl (i, b, τ)))) =
        d.presence (mindTrace (G.state t) i) * d.η b * d.response δ b ∧
      (assembledDrift d (G.input t) (G.pulse t) (G.state t) (.inr (.inr (.inl (i, b, τ)))) ≠ 0 ↔
        d.presence (mindTrace (G.state t) i) ≠ 0 ∧ d.response δ b ≠ 0)) ∧
    ∀ (i : Fin N) (t0 t1 : ℝ), 0 ≤ t0 → t0 ≤ t1 →
      (∀ s ∈ Icc t0 t1, mindActivity (G.state s) i = 0) → ∀ l,
        mindTrace (G.state t1) i l =
          mindTrace (G.state t0) i l * Real.exp (-(d.rate l) * (t1 - t0)) := by
  intro G d δ
  have hd (i : Fin N) (b : Fin n) : assembledDrift d (G.input t) (G.pulse t) (G.state t)
      (.inr (.inr (.inl (i, b, τ)))) = d.presence (mindTrace (G.state t) i) * d.η b *
        d.response δ b := by
    simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, δ]
  refine ⟨⟨?_, fun i b ↦ ⟨hd i b, ?_⟩⟩,
    fun i t0 t1 h0 h01 hx l ↦ trace_zero_activity_decay G h0 h01 i hx l⟩
  · intro h0 i b
    rw [hd, h0]
    have hz : d.response 0 = 0 := E.admission.response_zero
    simp [hz]
  · have hη : d.η b ≠ 0 := (E.admission.learning_positive b).ne'
    rw [hd]
    simp only [ne_eq, mul_eq_zero, hη, or_false, not_or]

/-- For any case of noise. At the constant case this theorem is
`result_02_12_clause_4`. -/
theorem result_02_12_clause_4_general (E : NoiseExperiment Ω N n T Λ J 𝒩) (z : Ω) (H : ℝ≥0)
    (x : C(HorizonTime (H : ℝ), PhysicalState N n T Λ)) (h : ClockHistories N) (l r : Bool)
    (hrecords : ∀ c, (h c).val = nativeActionHistory
      (((E.data.toPhysicalNoiseData.globalData z).toFinite H).observe x c))
    (hequation : PhysicalFixedSolution
      ((E.data.toPhysicalNoiseData.globalData z).toFinite H).horizon_nonneg
      ((E.data.toPhysicalNoiseData.globalData z).toFinite H).data
      (((E.data.toPhysicalNoiseData.globalData z).toFinite H).world.input (h false).val)
      (nativeEndpointPulse (((E.data.toPhysicalNoiseData.globalData z).toFinite H).observe x true)
        l r)
      ((E.data.toPhysicalNoiseData.globalData z).toFinite H).start.val
      ((E.data.toPhysicalNoiseData.globalData z).toFinite H).driver (physicalPathValue x)) :
    let D := (E.data.toPhysicalNoiseData.globalData z).toFinite H
    x = D.coupledPath ∧ h = D.coupledHistory ∧ D.regulator h = D.regulator D.coupledHistory := by
  intro D
  have hu := physical_coupled_unique D x h
    (physical_endpoint_candidate D x h l r hrecords hequation)
  exact ⟨hu.2, hu.1, congrArg D.regulator hu.1⟩
/-- For any case of noise. At the constant case this theorem is
`result_02_15_clause_3`. -/
theorem result_02_15_clause_3_general (E : NoiseExperiment Ω N n T Λ J 𝒩) (l : Λ)
    (γ amplitude d : ℝ) :
    let zA : ℝ → ℝ := (Icc 0 d).indicator (fun _ ↦ amplitude)
    let zB : ℝ → ℝ := (Icc d (2 * d)).indicator (fun _ ↦ amplitude)
    let rB := pulseTrace (E.data.data.rate l) zB
    (∀ t ∈ Icc 0 d, rB t = 0) ∧ (∫ t in (0 : ℝ)..(2 * d), γ * zA t * rB t) = 0 := by
  intro zA zB rB
  have hzero : ∀ t ∈ Icc 0 d, rB t = 0 := by
    intro t ht
    simp only [rB, pulseTrace]
    have hi : (∫ s in (0 : ℝ)..t, Real.exp (-E.data.data.rate l * (t - s)) * zB s) =
        ∫ s in (0 : ℝ)..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le ht.1
      intro s hs
      have hs' : s ∉ Icc d (2 * d) := fun h ↦ by linarith [h.1, hs.2, ht.2]
      simp [zB, hs']
    rw [hi]
    simp
  refine ⟨hzero, ?_⟩
  have hpt : ∀ t, γ * zA t * rB t = 0 := by
    intro t
    by_cases ht : t ∈ Icc 0 d
    · rw [hzero t ht, mul_zero]
    · simp [zA, ht]
  simp [hpt]

/-- For any case of noise. At the constant case this theorem is
`result_02_19_clause_2`. -/
theorem result_02_19_clause_2_general (E : NoiseExperiment Ω N n T Λ J 𝒩)
    (JL JH : Fin N → ℝ) (f : Fin N) (hL : ∀ j, 0 ≤ JL j) (hf : JH f = JL f) (hA : 0 < JL f)
    (hQ : ∑ j, JL j < ∑ j, JH j) (x : ℝ) :
    let σ := E.data.data.activity.σ
    let g := E.data.data.activity.g
    let ν := E.data.data.activity.ν
    (∀ (e res : Fin N → ℝ) (W : Fin N → Fin N → ℝ) (y : Fin N → ℝ) (h c : Fin N),
      0 < W h c → 0 < y c → 0 < rawInput e res W y h →
        rawInput e res W y h =
          rawInput e res (Function.update W h (Function.update (W h) c 0)) y h +
          W h c * y c ∧
        E.data.data.transform.ψ
          (rawInput e res (Function.update W h (Function.update (W h) c 0)) y h) <
          E.data.data.transform.ψ (rawInput e res W y h)) ∧
    pool σ JH - pool σ JL = ∑ j, JH j - ∑ j, JL j ∧
    JL f / pool σ JL - JH f / pool σ JH =
      JL f * (∑ j, JH j - ∑ j, JL j) / (pool σ JL * pool σ JH) ∧
    0 < JL f / pool σ JL - JH f / pool σ JH ∧
    normalizedTarget σ g JH f ≤ normalizedTarget σ g JL f ∧
    (0 < normalizedTarget σ g JL f →
      normalizedTarget σ g JH f < normalizedTarget σ g JL f ∧
      ν * (normalizedTarget σ g JH f - x) < ν * (normalizedTarget σ g JL f - x)) := by
  intro σ g ν
  have hσ : 0 < σ := E.data.data.activity.σ_pos
  have hν : 0 < ν := E.data.data.activity.ν_pos
  have hsL : 0 ≤ ∑ j, JL j := Finset.sum_nonneg fun j _ ↦ hL j
  have hPL : 0 < pool σ JL := by simp only [pool]; linarith
  have hPH : 0 < pool σ JH := by simp only [pool]; linarith
  have hdiff : JL f / pool σ JL - JH f / pool σ JH =
      JL f * (∑ j, JH j - ∑ j, JL j) / (pool σ JL * pool σ JH) := by
    rw [hf]
    field_simp
    simp only [pool]
    ring
  have hpos : 0 < JL f / pool σ JL - JH f / pool σ JH := by
    rw [hdiff]
    apply div_pos (mul_pos hA (by linarith)) (mul_pos hPL hPH)
  refine ⟨?_, by simp only [pool]; ring, hdiff, hpos, ?_, ?_⟩
  · intro e res W y h c hW hy hr
    have hsplit : rawInput e res W y h = rawInput e res (Function.update W h
        (Function.update (W h) c 0)) y h + W h c * y c := by
      simp only [rawInput, Function.update_self]
      have hs : ∑ j, W h j * y j = ∑ j, Function.update (W h) c 0 j * y j + W h c * y c := by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ W h j * y j) (Finset.mem_univ c),
          ← Finset.add_sum_erase Finset.univ (fun j ↦ Function.update (W h) c 0 j * y j)
            (Finset.mem_univ c)]
        simp only [Function.update_self, zero_mul, zero_add]
        rw [add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (by simpa using hj)]
      rw [hs]
      ring
    refine ⟨hsplit, ?_⟩
    have hlt : rawInput e res (Function.update W h (Function.update (W h) c 0)) y h <
        rawInput e res W y h := by
      rw [hsplit]
      linarith [mul_pos hW hy]
    by_cases h0 : rawInput e res (Function.update W h (Function.update (W h) c 0)) y h ≤ 0
    · rw [E.data.data.transform.zero_of_nonpos _ h0]
      have hhalf := E.data.data.transform.increasing (show rawInput e res W y h / 2 ∈ Ioi 0 from
        by simp only [mem_Ioi]; linarith) (show rawInput e res W y h ∈ Ioi 0 from hr)
        (by linarith)
      linarith [E.data.data.transform.nonneg (rawInput e res W y h / 2)]
    · exact E.data.data.transform.increasing (show _ ∈ Ioi 0 from lt_of_not_ge h0) hr hlt
  · unfold normalizedTarget
    exact max_le_max (by linarith) le_rfl
  · intro hT
    have hTL : normalizedTarget σ g JL f = JL f / pool σ JL - g := by
      unfold normalizedTarget at hT ⊢
      rcases le_total (JL f / pool σ JL - g) 0 with h0 | h0
      · rw [max_eq_right h0] at hT; exact absurd hT (lt_irrefl 0)
      · exact max_eq_left h0
    have hlt : normalizedTarget σ g JH f < normalizedTarget σ g JL f := by
      rw [hTL]
      unfold normalizedTarget
      apply max_lt (by linarith)
      rw [hTL] at hT
      exact hT
    exact ⟨hlt, by nlinarith⟩

/-- For any case of noise. At the constant case this theorem is
`result_02_19_clause_3`. -/
theorem result_02_19_clause_3_general (E : NoiseExperiment Ω N n T Λ J 𝒩)
    {A K Q z b r d : ℝ} (hA : 0 < A) (hK : 0 < K) (hQ : 0 ≤ Q) (hzb : z < b)
    (hbT : b < A / (K + A + Q) - E.data.data.activity.g) :
    let ν := E.data.data.activity.ν
    let g := E.data.data.activity.g
    let P := K + A + Q
    let Tn := A / P - g
    ReferenceEquation ν Tn (referenceActivity ν Tn z) ∧ referenceActivity ν Tn z 0 = z ∧
    (∀ s, b ≤ referenceActivity ν Tn z s ↔ passageTime ν Tn z b ≤ s) ∧
    (∀ s, (d + r ≤ s ∧ b ≤ referenceActivity ν Tn z (s - d)) ↔
      d + max r (passageTime ν Tn z b) ≤ s) ∧
    HasDerivAt (fun T' ↦ passageTime ν T' z b) ((z - b) / (ν * (Tn - z) * (Tn - b))) Tn ∧
    (z - b) / (ν * (Tn - z) * (Tn - b)) < 0 ∧
    HasDerivAt (fun Q' ↦ passageTime ν (A / (K + A + Q') - g) z b)
      (A * (b - z) / (ν * P ^ 2 * (Tn - z) * (Tn - b))) Q ∧
    0 < A * (b - z) / (ν * P ^ 2 * (Tn - z) * (Tn - b)) := by
  intro ν g P Tn
  have hν : 0 < ν := E.data.data.activity.ν_pos
  have hP : 0 < P := by simp only [P]; linarith
  have hTz : 0 < Tn - z := by simp only [Tn, P]; linarith
  have hTb : 0 < Tn - b := by simp only [Tn, P]; linarith
  have hq := fun s ↦ qualification_iff (t := s) hν hzb (by simpa [Tn, P] using hbT)
  have hderT : HasDerivAt (fun T' ↦ passageTime ν T' z b)
      ((z - b) / (ν * (Tn - z) * (Tn - b))) Tn := by
    have h1 : HasDerivAt (fun T' ↦ (T' - z) / (T' - b)) ((z - b) / (Tn - b) ^ 2) Tn := by
      have := ((hasDerivAt_id' Tn).sub_const z).div ((hasDerivAt_id' Tn).sub_const b) hTb.ne'
      convert this using 1
      ring
    have h2 := (h1.log (div_pos hTz hTb).ne').div_const ν
    change HasDerivAt (fun T' ↦ Real.log ((T' - z) / (T' - b)) / ν) _ Tn
    convert h2 using 1
    field_simp
  refine ⟨referenceActivity_solves ν Tn z, referenceActivity_zero ν Tn z, hq, ?_, hderT,
    div_neg_of_neg_of_pos (by linarith) (by positivity), ?_, by positivity⟩
  · intro s
    rw [hq (s - d)]
    constructor
    · rintro ⟨h1, h2⟩
      rw [← le_sub_iff_add_le']
      exact max_le (by linarith) h2
    · intro h
      rw [← le_sub_iff_add_le'] at h
      exact ⟨by linarith [le_max_left r (passageTime ν Tn z b)],
        (le_max_right _ _).trans h⟩
  · have hKQ : HasDerivAt (fun Q' ↦ K + A + Q') 1 Q := (hasDerivAt_id' Q).const_add (K + A)
    have hTQ : HasDerivAt (fun Q' ↦ A / (K + A + Q') - g) (-A / P ^ 2) Q := by
      have := ((hasDerivAt_const Q A).div hKQ hP.ne').sub_const g
      convert this using 1
      simp only [P]
      ring
    have hc := HasDerivAt.comp Q (h₂ := fun T' ↦ passageTime ν T' z b) hderT hTQ
    refine hc.congr_deriv ?_
    have hPn := hP.ne'
    have hTzn := hTz.ne'
    have hTbn := hTb.ne'
    have hνn := hν.ne'
    field_simp
    ring

/-- For any case of noise. At the constant case this theorem is
`result_02_18_clause_4`. -/
theorem result_02_18_clause_4_general (C : NoiseFrozen Ω N n T Λ J 𝒩) (k : ℕ)
    (correct sensory : Fin N) {p U : ℝ} (W : TargetWindow C.run correct p U)
    (instructedRelease : ∀ z ∈ C.run.good,
      p ≤ (C.run.schedule z).release k ∧ (C.run.schedule z).release k ≤ U)
    (sensoryMargin : ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.reference.path.IccExtend C.run.horizon.coe_nonneg t (.inr (.inl sensory)) +
        C.run.control.error < C.run.data.reads.awarenessBar) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | z ∈ C.run.act k correct p U ∧
      ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
        (C.run.data.toPhysicalNoiseData.globalData z).state t (.inr (.inl sensory)) <
          C.run.data.reads.awarenessBar} :=
  live_02_18 C.run k correct sensory ⟨W.margins, instructedRelease⟩ sensoryMargin

/-- For any case of noise. At the constant case this theorem is
`result_02_18_clause_5`. -/
theorem result_02_18_clause_5_general (C : NoiseFrozen Ω N n T Λ J 𝒩) (k : ℕ)
    (correct sensory : Fin N) {p U : ℝ} (W : TargetWindow C.run correct p U)
    (instructedRelease : ∀ z ∈ C.run.good,
      p ≤ (C.run.schedule z).release k ∧ (C.run.schedule z).release k ≤ U)
    (sensoryMargin : ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.reference.path.IccExtend C.run.horizon.coe_nonneg t (.inr (.inl sensory)) +
        C.run.control.error < C.run.data.reads.awarenessBar)
    (hε : C.run.control.failure < 1/3) :
    let ε := C.run.control.failure
    let correctAct := C.run.act k correct p U
    let unseen := {z | ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      (C.run.data.toPhysicalNoiseData.globalData z).state t (.inr (.inl sensory)) <
        C.run.data.reads.awarenessBar}
    1 - ε ≤ C.run.data.μ.real correctAct ∧ 1/2 < C.run.data.μ.real correctAct ∧
      0 < C.run.data.μ.real unseen ∧
      1 - ε / (1 - ε) ≤ C.run.data.μ.real (correctAct ∩ unseen) / C.run.data.μ.real unseen ∧
      1/2 < C.run.data.μ.real (correctAct ∩ unseen) / C.run.data.μ.real unseen := by
  intro ε correctAct unseen
  have hj := result_02_18_clause_4_general C k correct sensory W instructedRelease sensoryMargin
  change 1 - ε ≤ C.run.data.μ.real (correctAct ∩ unseen) at hj
  have hε0 : 0 ≤ ε := measureReal_nonneg.trans (live_good_spec C.run).2.2
  have hA := measureReal_mono (μ := C.run.data.μ)
    (inter_subset_left : correctAct ∩ unseen ⊆ correctAct)
  have hU := measureReal_mono (μ := C.run.data.μ)
    (inter_subset_right : correctAct ∩ unseen ⊆ unseen)
  have hU1 : C.run.data.μ.real unseen ≤ 1 := measureReal_le_one
  have hUpos : 0 < C.run.data.μ.real unseen := by linarith
  have hratio : 1 - ε ≤ C.run.data.μ.real (correctAct ∩ unseen) / C.run.data.μ.real unseen := by
    rw [le_div_iff₀ hUpos]
    nlinarith
  have hεε : ε ≤ ε / (1 - ε) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hhalf : 1/2 < 1 - ε / (1 - ε) := by
    have : ε / (1 - ε) < 1/2 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    linarith
  refine ⟨hj.trans hA, by linarith, hUpos, by linarith, ?_⟩
  linarith

/-- For any case of noise. At the constant case this theorem is
`result_02_15_clause_1`. -/
theorem result_02_15_clause_1_general (CF CB : NoiseFrozen Ω N n T Λ J 𝒩)
    (kF kB : ℕ) (forward backward : Fin N) (hne : forward ≠ backward)
    (EF EB : Set Ω) (hEF : MeasurableSet EF) (hEB : MeasurableSet EB)
    {aF aB ε pF UF pB UB : ℝ}
    (hF : CF.run.data.μ.real EF = aF) (hB : CB.run.data.μ.real EB = aB)
    (hbadF : CF.run.data.μ.real (EF ∩ CF.run.goodᶜ) ≤ aF*ε)
    (hbadB : CB.run.data.μ.real (EB ∩ CB.run.goodᶜ) ≤ aB*ε)
    (opportunityMargin : 1 < (aF+aB)*(1-ε))
    (WF : TargetWindow CF.run forward pF UF) (WB : TargetWindow CB.run forward pB UB)
    (pauseF : ∀ z ∈ EF ∩ CF.run.good,
      pF ≤ (CF.run.schedule z).release kF ∧ (CF.run.schedule z).release kF ≤ UF)
    (pauseB : ∀ z ∈ EB ∩ CB.run.good,
      pB ≤ (CB.run.schedule z).release kB ∧ (CB.run.schedule z).release kB ≤ UB) :
    CB.run.data.μ.real (CB.run.label kB backward) <
      CF.run.data.μ.real (CF.run.label kF forward) := by
  have hgF : EF ∩ CF.run.good ⊆ CF.run.label kF forward := fun z hz ↦
    (live_window_at CF.run kF forward WF.margins hz.2 (pauseF z hz)).1
  have hgB : EB ∩ CB.run.good ⊆ CB.run.label kB forward := fun z hz ↦
    (live_window_at CB.run kB forward WB.margins hz.2 (pauseB z hz)).1
  have hf := (live_opportunity_of_subset CF.run kF forward backward hne EF hEF hF hbadF hgF).1
  have hb := (live_opportunity_of_subset CB.run kB forward backward hne EB hEB hB hbadB hgB).2
  nlinarith

/-- For any case of noise. At the constant case this theorem is
`result_02_20_clause_4`. -/
theorem result_02_20_clause_4_general (C : NoiseFrozen Ω N n T Λ J 𝒩) {ι : Type*}
    (F : ι → (ℝ → MindState (Fin N) n T Λ) → (Fin N → ℝ → ℝ) → (Fin N → ℝ → ℝ) → ℝ)
    (LS LY LO : ι → ℝ)
    (sensitivity : ∀ k x x' Y Y' O O' (eS eY eO : ℝ),
      (∀ t ∈ Icc 0 (C.run.horizon : ℝ), ∀ j, |x t j - x' t j| ≤ eS) →
      (∀ t ∈ Icc 0 (C.run.horizon : ℝ), ∀ i, |Y i t - Y' i t| ≤ eY) →
      (∀ t ∈ Icc 0 (C.run.horizon : ℝ), ∀ i, |O i t - O' i t| ≤ eO) →
      |F k x Y O - F k x' Y' O'| ≤ LS k * eS + LY k * eY + LO k * eO)
    (margin : ∀ k, LS k * C.run.control.error + LY k * C.run.control.scoreError
        C.run.data.reads.attention C.experiment.admission.attention_lipschitz +
        LO k * C.run.error <
      F k (fun t ↦ C.run.reference.path.IccExtend C.run.horizon.coe_nonneg t)
        (frozenScoreReference C.run.reference C.run.data.reads.attention)
        (frozenScoreReference C.run.reference C.run.data.reads.output)) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∀ k,
      0 < F k (fun t ↦ (C.run.data.toPhysicalNoiseData.globalData z).state t)
        (frozenScoreActual C.run.data.toPhysicalNoiseData C.run.data.reads.attention z)
        (frozenScoreActual C.run.data.toPhysicalNoiseData C.run.data.reads.output z)} := by
  refine (live_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz k
  have hs := sensitivity k
    (fun t ↦ (C.run.data.toPhysicalNoiseData.globalData z).state t)
    (fun t ↦ C.run.reference.path.IccExtend C.run.horizon.coe_nonneg t)
    (frozenScoreActual C.run.data.toPhysicalNoiseData C.run.data.reads.attention z)
    (frozenScoreReference C.run.reference C.run.data.reads.attention)
    (frozenScoreActual C.run.data.toPhysicalNoiseData C.run.data.reads.output z)
    (frozenScoreReference C.run.reference C.run.data.reads.output)
    C.run.control.error
    (C.run.control.scoreError C.run.data.reads.attention C.experiment.admission.attention_lipschitz)
    C.run.error
    (fun t ht j ↦ C.run.control.stateTube.distance z hz j t ht)
    (fun t ht i ↦ (C.run.control.scoreTube _ C.experiment.admission.attention_lipschitz).distance
      z hz i t ht)
    (fun t ht i ↦ (C.run.control.scoreTube _ C.run.output_regular).distance z hz i t ht)
  have hm := margin k
  have := (abs_le.mp hs).1
  linarith

/-- For any case of noise. At the constant case this theorem is
`result_02_20_clause_5_counts`. -/
theorem result_02_20_clause_5_counts_general (C : NoiseFrozen Ω N n T Λ J 𝒩)
    (items : Finset (Fin N))
    {level t0 t1 : ℝ} (hwindow : Icc t0 t1 ⊆ Icc 0 (C.run.horizon : ℝ)) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      (items.filter (fun i ↦ ∀ t ∈ Icc t0 t1,
          level + C.run.control.error ≤ C.run.refAct i t)).card ≤
        (items.filter (fun i ↦ ∀ t ∈ Icc t0 t1,
          level ≤ (C.run.data.toPhysicalNoiseData.globalData z).state t (.inr (.inl i)))).card ∧
      (items.filter (fun i ↦ ∀ t ∈ Icc t0 t1,
          level ≤ (C.run.data.toPhysicalNoiseData.globalData z).state t (.inr (.inl i)))).card ≤
        (items.filter (fun i ↦ ∀ t ∈ Icc t0 t1,
          level - C.run.control.error ≤ C.run.refAct i t)).card} := by
  refine (live_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz
  have hd (i : Fin N) (t : ℝ) (ht : t ∈ Icc t0 t1) := abs_le.mp
    (C.run.control.stateTube.distance z hz (.inr (.inl i)) t (hwindow ht))
  constructor
  · apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, fun t ht ↦ ?_⟩
    have := hi.2 t ht
    have := (hd i t ht).1
    simp only [LiveData.refAct] at *
    linarith
  · apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, fun t ht ↦ ?_⟩
    have := hi.2 t ht
    have := (hd i t ht).2
    simp only [LiveData.refAct] at *
    linarith

/-- For any case of noise. At the constant case this theorem is
`result_02_20_clause_5_lead`. -/
theorem result_02_20_clause_5_lead_general (C : NoiseFrozen Ω N n T Λ J 𝒩) (i j : Fin N) {s t : ℝ}
    (hs : s ∈ Icc 0 (C.run.horizon : ℝ)) (ht : t ∈ Icc 0 (C.run.horizon : ℝ))
    (hm : 4 * C.run.control.error <
      (C.run.refAct i t - C.run.refAct j t) - (C.run.refAct i s - C.run.refAct j s)) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      (C.run.data.toPhysicalNoiseData.globalData z).state s (.inr (.inl i)) -
          (C.run.data.toPhysicalNoiseData.globalData z).state s (.inr (.inl j)) <
        (C.run.data.toPhysicalNoiseData.globalData z).state t (.inr (.inl i)) -
          (C.run.data.toPhysicalNoiseData.globalData z).state t (.inr (.inl j))} :=
  (live_good_spec C.run).2.1.trans (measureReal_mono (fun z hz ↦
    frozen_lead_growth C.run.control (.inr (.inl i)) (.inr (.inl j)) hs ht hm z hz))

/-- For any case of noise. At the constant case this theorem is
`result_02_20_clause_5_first_action`. -/
theorem result_02_20_clause_5_first_action_general (C : NoiseFrozen Ω N n T Λ J 𝒩) (j : Fin N)
    (hout : C.run.data.reads.outputs j = true)
    (hwinner : C.run.data.reads.actionBar + C.run.error < C.run.score j C.run.horizon)
    (hrivals : ∀ k, k ≠ j → C.run.data.reads.outputs k = true → ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.score k t < C.run.data.reads.actionBar - C.run.error) :
    1 - C.run.control.failure ≤ C.run.data.μ.real (C.run.act 0 j 0 C.run.horizon) := by
  let m : LiveWindowMargins C.run j 0 C.run.horizon :=
    { phase := 0, phase_nonneg := le_rfl, phase_lower := le_rfl, lower_nonneg := le_rfl,
      ordered := C.run.horizon.coe_nonneg, within := le_rfl, output := hout,
      winner := hwinner.le,
      before := fun _ _ t ht ↦ absurd ht.2 (not_lt.mpr ht.1),
      rivals := hrivals }
  exact (live_first_window C.run j m rfl).2

/-- For any case of noise. At the constant case this theorem is
`result_02_20_clause_5_first_focus`. -/
theorem result_02_20_clause_5_first_focus_general (C : NoiseFrozen Ω N n T Λ J 𝒩) (j : Fin N)
    (hwinner : max C.run.control.error (C.run.control.scoreError C.run.data.reads.attention
        C.experiment.admission.attention_lipschitz) < C.run.refFocus j C.run.horizon)
    (hrivals : ∀ k, k ≠ j → ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.refFocus k t < -max C.run.control.error (C.run.control.scoreError
        C.run.data.reads.attention C.experiment.admission.attention_lipschitz)) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∃ t ∈ Icc 0 (C.run.horizon : ℝ),
      (((C.run.data.toPhysicalNoiseData.globalData z).native C.run.horizon true).search 0).event =
        some (t, j)} := by
  refine (live_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz
  let G := C.run.data.toPhysicalNoiseData.globalData z
  let eX := C.run.control.error
  let eY := C.run.control.scoreError C.run.data.reads.attention
    C.experiment.admission.attention_lipschitz
  have hH := C.run.horizon.coe_nonneg
  have hx (k : Fin N) (t : ℝ) (ht : t ∈ Icc 0 (C.run.horizon : ℝ)) :
      |G.state t (.inr (.inl k)) - C.run.refAct k t| ≤ eX :=
    C.run.control.stateTube.distance z hz (.inr (.inl k)) t ht
  have hy (k : Fin N) (t : ℝ) (ht : t ∈ Icc 0 (C.run.horizon : ℝ)) :
      |frozenScoreActual C.run.data.toPhysicalNoiseData C.run.data.reads.attention z k t -
        frozenScoreReference C.run.reference C.run.data.reads.attention k t| ≤ eY :=
    (C.run.control.scoreTube _ C.experiment.admission.attention_lipschitz).distance z hz k t ht
  have hguard (k : Fin N) (t : ℝ) : C.run.data.reads.guards true (G.realPath t) k =
      min (G.state t (.inr (.inl k)) - C.run.data.reads.awarenessBar)
        (frozenScoreActual C.run.data.toPhysicalNoiseData C.run.data.reads.attention z k t -
          C.run.data.reads.attentionBar) := rfl
  have hfocus (k : Fin N) (t : ℝ) : C.run.refFocus k t =
      min (C.run.refAct k t - C.run.data.reads.awarenessBar)
        (frozenScoreReference C.run.reference C.run.data.reads.attention k t -
          C.run.data.reads.attentionBar) := rfl
  let s := (G.native C.run.horizon true).search 0
  have hrel : (G.native C.run.horizon true).release 0 = 0 :=
    (G.native C.run.horizon true).initial_release
  have hq : 0 ≤ C.run.data.reads.guards true (G.realPath C.run.horizon) j := by
    rw [hguard]
    have h1 := (abs_le.mp (hx j C.run.horizon ⟨hH, le_rfl⟩)).1
    have h2 := (abs_le.mp (hy j C.run.horizon ⟨hH, le_rfl⟩)).1
    have hw := hwinner
    rw [hfocus, lt_min_iff, max_lt_iff, max_lt_iff] at hw
    apply le_min
    · linarith [hw.1.1]
    · linarith [hw.2.2]
  have hs : (G.native C.run.horizon true).release 0 ≤ C.run.horizon := by rw [hrel]; exact hH
  obtain ⟨t, k, he, htH⟩ := native_qualified_by s ⟨hs, le_rfl⟩ j hq
  have hat := s.attained t k he
  have ht0 : 0 ≤ t := by
    have := hat.1
    rw [hrel] at this
    exact this
  have hk : k = j := by
    by_contra hn
    have hr := hrivals k hn t ⟨ht0, htH⟩
    have ha := hat.2.2
    change 0 ≤ C.run.data.reads.guards true (G.realPath t) k at ha
    rw [hguard, le_min_iff] at ha
    have h1 := (abs_le.mp (hx k t ⟨ht0, htH⟩)).2
    have h2 := (abs_le.mp (hy k t ⟨ht0, htH⟩)).2
    rw [hfocus, min_lt_iff] at hr
    rcases hr with hr | hr
    · linarith [le_max_left eX eY]
    · linarith [le_max_right eX eY]
  exact ⟨t, ⟨ht0, htH⟩, hk ▸ he⟩

/-- For any case of noise. At the constant case this theorem is
`result_02_20_clause_5_arrival`. -/
theorem result_02_20_clause_5_arrival_general (C : NoiseFrozen Ω N n T Λ J 𝒩) (i : Fin N)
    {Tr ϑ : ℝ}
    (hconst : ∀ s ∈ Ioc 0 (C.run.horizon : ℝ), C.run.reference.target i s = Tr)
    (hlow : C.run.refAct i 0 < ϑ - C.run.control.error)
    (hup : ϑ + C.run.control.error < Tr)
    (hH : passageTime C.run.data.toPhysicalNoiseData.data.activity.ν Tr (C.run.refAct i 0)
      (ϑ + C.run.control.error) ≤ C.run.horizon) :
    let ν := C.run.data.toPhysicalNoiseData.data.activity.ν
    let E := C.run.control.error
    let x0 := C.run.refAct i 0
    let tm := passageTime ν Tr x0 (ϑ - E)
    let tp := passageTime ν Tr x0 (ϑ + E)
    let tr := passageTime ν Tr x0 ϑ
    tr - tm = Real.log (1 + E / (Tr - ϑ)) / ν ∧ tp - tr = -Real.log (1 - E / (Tr - ϑ)) / ν ∧
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      {t | t ∈ Icc 0 (C.run.horizon : ℝ) ∧
        ϑ ≤ (C.run.data.toPhysicalNoiseData.globalData z).state t (.inr (.inl i))}.Nonempty ∧
      tm ≤ sInf {t | t ∈ Icc 0 (C.run.horizon : ℝ) ∧
        ϑ ≤ (C.run.data.toPhysicalNoiseData.globalData z).state t (.inr (.inl i))} ∧
      sInf {t | t ∈ Icc 0 (C.run.horizon : ℝ) ∧
        ϑ ≤ (C.run.data.toPhysicalNoiseData.globalData z).state t (.inr (.inl i))} ≤ tp} := by
  intro ν E x0 tm tp tr
  have hν : 0 < ν := C.run.data.toPhysicalNoiseData.data.activity.ν_pos
  have hE : 0 ≤ E := C.run.control.stateTube.error_nonneg
  have hH0 := C.run.horizon.coe_nonneg
  have hrefc (t : ℝ) (ht : t ∈ Icc 0 (C.run.horizon : ℝ)) :
      C.run.refAct i t = referenceActivity ν Tr x0 t :=
    frozenReference_activity_const C.run.reference i ht.1 ht.2
      (fun s hs ↦ hconst s ⟨hs.1, hs.2.trans ht.2⟩)
  obtain ⟨h1, h2⟩ := shifted_passage_differences (ν := ν) hE hlow hup
  refine ⟨h1, h2, (live_good_spec C.run).2.1.trans (measureReal_mono ?_)⟩
  intro z hz
  have hb := tube_arrival_bracket _ C.run.control.stateTube z hz (.inr (.inl i)) ϑ
  have htp0 : 0 ≤ tp := (passageTime_pos hν (by linarith) hup).le
  have htpU : tp ∈ {t | t ∈ Icc 0 (C.run.horizon : ℝ) ∧ ϑ + C.run.control.error ≤
      C.run.reference.path.IccExtend C.run.horizon.coe_nonneg t (.inr (.inl i))} := by
    refine ⟨⟨htp0, hH⟩, ?_⟩
    change ϑ + E ≤ C.run.refAct i tp
    rw [hrefc tp ⟨htp0, hH⟩, referenceActivity_at_passage hν (by linarith) hup]
  have hne : {t | t ∈ Icc 0 (C.run.horizon : ℝ) ∧
      ϑ ≤ (C.run.data.toPhysicalNoiseData.globalData z).state t (.inr (.inl i))}.Nonempty :=
    ⟨tp, hb.2.1 htpU⟩
  refine ⟨hne, ?_, ?_⟩
  · apply le_csInf hne
    intro t ht
    have hl := hb.1 ht
    have hq : ϑ - E ≤ referenceActivity ν Tr x0 t := by
      rw [← hrefc t hl.1]; exact hl.2
    exact (qualification_iff hν hlow (by linarith)).mp hq
  · exact csInf_le ⟨0, fun t ht ↦ ht.1.1⟩ (hb.2.1 htpU)
/-- For any case of noise. At the constant case this theorem is
`result_02_18_clause_3`. -/
theorem result_02_18_clause_3_general (E : NoiseExperiment Ω N n T Λ J 𝒩) (load : Fin N → ℝ)
    (light : Fin N) (hload : ∀ j, 0 ≤ load j) {a level d δt δg δn : ℝ} (ha : 0 < a)
    (hl : 0 < level) (hd : 0 < d)
    (hrange : E.data.data.activity.g +
      level / (1 - Real.exp (-E.data.data.activity.ν * d)) < 1)
    (hδt : E.data.data.activity.ν * d ≤ δt)
    (hδg : E.data.data.activity.g * (1 - Real.exp (-E.data.data.activity.ν * d)) / level ≤ δg)
    (hδn : E.data.data.activity.g + level / (1 - Real.exp (-E.data.data.activity.ν * d)) ≤ δn)
    (hδn1 : δn < 1) :
    let ν := E.data.data.activity.ν
    let σ := E.data.data.activity.σ
    let g := E.data.data.activity.g
    let F := 1 - Real.exp (-ν * d)
    let K := σ + ∑ j ∈ Finset.univ \ {light}, load j
    let I0 := K / a * (g + level / F) / (1 - g - level / F)
    (∀ I, 0 ≤ I → (level ≤ referenceActivity ν
      (normalizedTarget σ g (Function.update load light (a * I)) light) 0 d ↔ I0 ≤ I)) ∧
    I0 * d / (K * level / (a * ν)) = ν * d / F * ((1 + g * F / level) / (1 - g - level / F)) ∧
    1 ≤ I0 * d / (K * level / (a * ν)) ∧
    I0 * d / (K * level / (a * ν)) ≤ Real.exp δt * (1 + δg) / (1 - δn) := by
  intro ν σ g F K I0
  have hσ : 0 < σ := E.data.data.activity.σ_pos
  have hK : 0 < K := by
    have : 0 ≤ ∑ j ∈ Finset.univ \ {light}, load j := Finset.sum_nonneg fun j _ ↦ hload j
    simp only [K]; linarith
  have hν : 0 < ν := E.data.data.activity.ν_pos
  have hg : 0 ≤ g := E.data.data.activity.g_pos.le
  have hE := visibility_energy hν hl hd hg hrange hδt hδg hδn hδn1 a K ha hK
  refine ⟨?_, hE⟩
  intro I hI
  have hpool : normalizedTarget σ g (Function.update load light (a * I)) light =
      max (a * I / (K + a * I) - g) 0 := by
    unfold normalizedTarget pool
    rw [Function.update_self, Finset.sum_update_of_mem (Finset.mem_univ light)]
    congr 3
    simp only [K]
    ring
  rw [hpool]
  exact visibility_boundary hν ha hK hl hd hI hrange

/-- For any case of noise. At the constant case this theorem is
`result_02_19_clause_4`. -/
theorem result_02_19_clause_4_general (CH CL : NoiseFrozen Ω N n T Λ J 𝒩) (kH kL : ℕ)
    (iH iL : Fin N) (WH : FanTargetWindow CH.run kH iH) (WL : FanTargetWindow CL.run kL iL)
    (correctH correctL : Set Ω) (hcH : MeasurableSet correctH) (hcL : MeasurableSet correctL)
    (hpH : 0 < CH.run.data.μ.real correctH) (hpL : 0 < CL.run.data.μ.real correctL)
    (scoredH : CH.run.act kH iH
      (WH.d + max WH.rminus (passageTime CH.run.data.toPhysicalNoiseData.data.activity.ν
        WH.target WH.start WH.bminus))
      (WH.d + max WH.rplus (passageTime CH.run.data.toPhysicalNoiseData.data.activity.ν
        WH.target WH.start WH.bplus)) ⊆ correctH)
    (scoredL : CL.run.act kL iL
      (WL.d + max WL.rminus (passageTime CL.run.data.toPhysicalNoiseData.data.activity.ν
        WL.target WL.start WL.bminus))
      (WL.d + max WL.rplus (passageTime CL.run.data.toPhysicalNoiseData.data.activity.ν
        WL.target WL.start WL.bplus)) ⊆ correctL)
    (tailH : MemLp (CH.run.latency kH) 2 (cond CH.run.data.μ correctH))
    (tailL : MemLp (CL.run.latency kL) 2 (cond CL.run.data.μ correctL))
    {MH ML : ℝ} (hMH : 0 ≤ MH) (hML : 0 ≤ ML)
    (momentH : (∫ z, CH.run.latency kH z ^ 2 ∂(cond CH.run.data.μ correctH)) ≤ MH ^ 2)
    (momentL : (∫ z, CL.run.latency kL z ^ 2 ∂(cond CL.run.data.μ correctL)) ≤ ML ^ 2) :
    let LH := WH.d + max WH.rminus (passageTime CH.run.data.toPhysicalNoiseData.data.activity.ν
      WH.target WH.start WH.bminus)
    let UH := WH.d + max WH.rplus (passageTime CH.run.data.toPhysicalNoiseData.data.activity.ν
      WH.target WH.start WH.bplus)
    let LL := WL.d + max WL.rminus (passageTime CL.run.data.toPhysicalNoiseData.data.activity.ν
      WL.target WL.start WL.bminus)
    let UL := WL.d + max WL.rplus (passageTime CL.run.data.toPhysicalNoiseData.data.activity.ν
      WL.target WL.start WL.bplus)
    let μH := ∫ z, CH.run.latency kH z ∂(cond CH.run.data.μ correctH)
    let μL := ∫ z, CL.run.latency kL z ∂(cond CL.run.data.μ correctL)
    (LH * (1 - CH.run.control.failure) ≤ μH ∧ μH ≤ UH + MH * Real.sqrt CH.run.control.failure) ∧
    (LL * (1 - CL.run.control.failure) ≤ μL ∧ μL ≤ UL + ML * Real.sqrt CL.run.control.failure) ∧
    (UL + ML * Real.sqrt CL.run.control.failure < LH * (1 - CH.run.control.failure) →
      μL < μH) := by
  intro LH UH LL UL μH μL
  have bH := result_02_19_live_mean_general CH kH iH WH.toLiveFanWindow correctH hcH hpH scoredH
    tailH hMH momentH
  have bL := result_02_19_live_mean_general CL kL iL WL.toLiveFanWindow correctL hcL hpL scoredL
    tailL hML momentL
  refine ⟨bH, bL, fun hm ↦ ?_⟩
  have h1 : LH * (1 - CH.run.control.failure) ≤ μH := bH.1
  have h2 : μL ≤ UL + ML * Real.sqrt CL.run.control.failure := bL.2
  linarith

/-- For any case of noise. At the constant case this theorem is
`result_02_19_clause_1`. -/
theorem result_02_19_clause_1_general (CH CL : NoiseFrozen Ω N n T Λ J 𝒩) (kH kL : ℕ)
    (iH iL : Fin N) (WH : FanTargetWindow CH.run kH iH) (WL : FanTargetWindow CL.run kL iL)
    {A K QH QL : ℝ} (hA : 0 < A) (hK : 0 < K) (hQL : 0 ≤ QL) (hQ : QL < QH)
    (hTH : WH.target = A / (K + A + QH) - CH.run.data.toPhysicalNoiseData.data.activity.g)
    (hTL : WL.target = A / (K + A + QL) - CL.run.data.toPhysicalNoiseData.data.activity.g)
    (hg : CH.run.data.toPhysicalNoiseData.data.activity.g =
      CL.run.data.toPhysicalNoiseData.data.activity.g)
    (correctH correctL : Set Ω) (hcH : MeasurableSet correctH) (hcL : MeasurableSet correctL)
    (hpH : 0 < CH.run.data.μ.real correctH) (hpL : 0 < CL.run.data.μ.real correctL)
    (scoredH : CH.run.act kH iH
      (WH.d + max WH.rminus (passageTime CH.run.data.toPhysicalNoiseData.data.activity.ν
        WH.target WH.start WH.bminus))
      (WH.d + max WH.rplus (passageTime CH.run.data.toPhysicalNoiseData.data.activity.ν
        WH.target WH.start WH.bplus)) ⊆ correctH)
    (scoredL : CL.run.act kL iL
      (WL.d + max WL.rminus (passageTime CL.run.data.toPhysicalNoiseData.data.activity.ν
        WL.target WL.start WL.bminus))
      (WL.d + max WL.rplus (passageTime CL.run.data.toPhysicalNoiseData.data.activity.ν
        WL.target WL.start WL.bplus)) ⊆ correctL)
    (tailH : MemLp (CH.run.latency kH) 2 (cond CH.run.data.μ correctH))
    (tailL : MemLp (CL.run.latency kL) 2 (cond CL.run.data.μ correctL))
    {MH ML : ℝ} (hMH : 0 ≤ MH) (hML : 0 ≤ ML)
    (momentH : (∫ z, CH.run.latency kH z ^ 2 ∂(cond CH.run.data.μ correctH)) ≤ MH ^ 2)
    (momentL : (∫ z, CL.run.latency kL z ^ 2 ∂(cond CL.run.data.μ correctL)) ≤ ML ^ 2)
    (meanMargin : WL.d + max WL.rplus (passageTime CL.run.data.toPhysicalNoiseData.data.activity.ν
        WL.target WL.start WL.bplus) + ML * Real.sqrt CL.run.control.failure <
      (WH.d + max WH.rminus (passageTime CH.run.data.toPhysicalNoiseData.data.activity.ν
        WH.target WH.start WH.bminus)) * (1 - CH.run.control.failure)) :
    WH.target < WL.target ∧
      (∫ z, CL.run.latency kL z ∂(cond CL.run.data.μ correctL)) <
        ∫ z, CH.run.latency kH z ∂(cond CH.run.data.μ correctH) := by
  refine ⟨?_, (result_02_19_clause_4_general CH CL kH kL iH iL WH WL correctH correctL hcH hcL
    hpH hpL scoredH scoredL tailH tailL hMH hML momentH momentL).2.2 meanMargin⟩
  rw [hTH, hTL, hg]
  have h1 : 0 < K + A + QL := by linarith
  have h2 : K + A + QL < K + A + QH := by linarith
  have := div_lt_div_of_pos_left hA h1 h2
  linarith

/-- For any case of noise. At the constant case this theorem is
`result_02_16_clause_2`. -/
theorem result_02_16_clause_2_general (E : NoiseExperiment Ω N n T Λ J 𝒩) (b : Fin n) (τ : T)
    {pL q QS Tt : ℝ} (hpL : 0 < pL) (hq : 0 < q) (hQS : 0 ≤ QS) (hT : 0 ≤ Tt)
    {h R : ℝ → ℝ} (hh : Continuous h) (hR : IntervalIntegrable R volume 0 Tt)
    (hRnn : ∀ s, 0 ≤ R s) (hhnn : ∀ s, 0 ≤ h s)
    {m : ℕ} (a len hj Rj Bminus Bplus : Fin m → ℝ) (hlen : ∀ j, 0 < len j)
    (hin : ∀ j, 0 ≤ a j ∧ a j + len j ≤ Tt)
    (hdisj : ∀ j k, j ≠ k → Disjoint (Icc (a j) (a j + len j)) (Icc (a k) (a k + len k)))
    (hoff : ∀ s ∈ Icc 0 Tt, (∀ j, s ∉ Icc (a j) (a j + len j)) → R s = 0)
    (hbounds : ∀ j, ∀ s ∈ Icc (a j) (a j + len j), hj j ≤ h s ∧ Rj j ≤ R s ∧
      Bminus j ≤ shockFeedback (E.data.data.τ τ) h Tt s ∧
        shockFeedback (E.data.data.τ τ) h Tt s ≤ Bplus j)
    (hhj : ∀ j, 0 < hj j) (hRj : ∀ j, 0 < Rj j) (hB : ∀ j, 0 < Bminus j) (hm : 0 < m) :
    let η := E.data.data.η b
    let Dv := η * pL * ∑ j, len j * hj j * Rj j * Real.exp (-η * QS * Bplus j) *
      (1 - Real.exp (-η * q ^ 2 * Bminus j))
    0 < Dv ∧ Dv ≤ pL * learnedFactor η (E.data.data.τ τ) h R Tt QS -
      pL * learnedFactor η (E.data.data.τ τ) h R Tt (QS + q ^ 2) := by
  intro η Dv
  have hη : 0 < η := E.admission.learning_positive b
  refine ⟨?_, finite_shock_bound hη hpL hq hQS hT hh hR hRnn hhnn a len hj Rj Bminus Bplus hlen
    hin hdisj hoff hbounds (fun j ↦ (hhj j).le) (fun j ↦ (hRj j).le) hB⟩
  have hterm (j : Fin m) : 0 < len j * hj j * Rj j * Real.exp (-η * QS * Bplus j) *
      (1 - Real.exp (-η * q ^ 2 * Bminus j)) := by
    have : Real.exp (-η * q ^ 2 * Bminus j) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [hB j, mul_pos hη (pow_pos hq 2)])
    have h1 : 0 < 1 - Real.exp (-η * q ^ 2 * Bminus j) := by linarith
    have := Real.exp_pos (-η * QS * Bplus j)
    have := hlen j; have := hhj j; have := hRj j
    positivity
  have hsum : 0 < ∑ j, len j * hj j * Rj j * Real.exp (-η * QS * Bplus j) *
      (1 - Real.exp (-η * q ^ 2 * Bminus j)) :=
    Finset.sum_pos (fun j _ ↦ hterm j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  exact mul_pos (mul_pos hη hpL) hsum

/-- For any case of noise. At the constant case this theorem is
`result_02_18_clause_2`. -/
theorem result_02_18_clause_2_general (CC CI : NoiseFrozen Ω N n T Λ J 𝒩) (iC iI : Fin N)
    (WC : FanTargetWindow CC.run 0 iC) (WI : FanTargetWindow CI.run 0 iI)
    (separation : WC.d + max WC.rplus (passageTime CC.run.data.toPhysicalNoiseData.data.activity.ν
        WC.target WC.start WC.bplus) <
      WI.d + max WI.rminus (passageTime CI.run.data.toPhysicalNoiseData.data.activity.ν
        WI.target WI.start WI.bminus))
    (correctC correctI : Set Ω) (hcC : MeasurableSet correctC) (hcI : MeasurableSet correctI)
    (hpC : 0 < CC.run.data.μ.real correctC) (hpI : 0 < CI.run.data.μ.real correctI)
    (scoredC : CC.run.act 0 iC
      (WC.d + max WC.rminus (passageTime CC.run.data.toPhysicalNoiseData.data.activity.ν
        WC.target WC.start WC.bminus))
      (WC.d + max WC.rplus (passageTime CC.run.data.toPhysicalNoiseData.data.activity.ν
        WC.target WC.start WC.bplus)) ⊆ correctC)
    (scoredI : CI.run.act 0 iI
      (WI.d + max WI.rminus (passageTime CI.run.data.toPhysicalNoiseData.data.activity.ν
        WI.target WI.start WI.bminus))
      (WI.d + max WI.rplus (passageTime CI.run.data.toPhysicalNoiseData.data.activity.ν
        WI.target WI.start WI.bplus)) ⊆ correctI)
    (tailC : MemLp (CC.run.latency 0) 2 (cond CC.run.data.μ correctC))
    (tailI : MemLp (CI.run.latency 0) 2 (cond CI.run.data.μ correctI))
    {MC MI : ℝ} (hMC : 0 ≤ MC) (hMI : 0 ≤ MI)
    (momentC : (∫ z, CC.run.latency 0 z ^ 2 ∂(cond CC.run.data.μ correctC)) ≤ MC ^ 2)
    (momentI : (∫ z, CI.run.latency 0 z ^ 2 ∂(cond CI.run.data.μ correctI)) ≤ MI ^ 2)
    (meanMargin : WC.d + max WC.rplus (passageTime CC.run.data.toPhysicalNoiseData.data.activity.ν
        WC.target WC.start WC.bplus) + MC * Real.sqrt CC.run.control.failure <
      (WI.d + max WI.rminus (passageTime CI.run.data.toPhysicalNoiseData.data.activity.ν
        WI.target WI.start WI.bminus)) * (1 - CI.run.control.failure)) :
    1 - (CC.run.control.failure + CI.run.control.failure) ≤
      (CC.run.data.μ.prod CI.run.data.μ).real
        {z | CC.run.latency 0 z.1 < CI.run.latency 0 z.2} ∧
    (∫ z, CC.run.latency 0 z ∂(cond CC.run.data.μ correctC)) <
      ∫ z, CI.run.latency 0 z ∂(cond CI.run.data.μ correctI) := by
  have hm := live_product_good CC.run.data.μ CI.run.data.μ CC.run.good CI.run.good
    (live_good_spec CC.run).1 (live_good_spec CI.run).1 (live_good_spec CC.run).2.2
      (live_good_spec CI.run).2.2
  refine ⟨hm.trans (measureReal_mono ?_), (result_02_19_clause_4_general CI CC 0 0 iI iC WI WC
    correctI correctC hcI hcC hpI hpC scoredI scoredC tailI tailC hMI hMC momentI
      momentC).2.2 meanMargin⟩
  intro z hz
  have hC := (live_act_latency CC.run 0 iC _ _
    ((live_02_19_finite CC.run 0 iC WC.toLiveFanWindow).1 hz.1)).1.2
  have hI := (live_act_latency CI.run 0 iI _ _
    ((live_02_19_finite CI.run 0 iI WI.toLiveFanWindow).1 hz.2)).1.1
  change CC.run.latency 0 z.1 < CI.run.latency 0 z.2
  have hC' : CC.run.latency 0 z.1 ≤ WC.d + max WC.rplus
      (passageTime CC.run.data.toPhysicalNoiseData.data.activity.ν WC.target WC.start
        WC.bplus) := hC
  have hI' : WI.d + max WI.rminus
      (passageTime CI.run.data.toPhysicalNoiseData.data.activity.ν WI.target WI.start
        WI.bminus) ≤ CI.run.latency 0 z.2 := hI
  linarith
/-- 02.16 (16.5), for any case of noise: a test run C and a baseline run of one press case,
the source's count parameters, and the entry's press premises on each run: persistent aversive
press reads with count-boundary clearance displaced by the first-hit window, for testCount+1 and
baseCount+1 presses, the baseline
certified on the test run's corridor event (common, the Claim's "on G"), the source count
formula for the test count, the defined trials (a positive total count), their measurability
and mass, an integrable ratio and failure below one. No count identification is a field. -/
structure NoisePressRace where
  C : NoiseFrozen Ω N n T Λ J 𝒩
  baselineRun : NoiseFrozen Ω N n T Λ J 𝒩
  press : Fin N
  D : ℝ
  r : ℝ
  ν : ℝ
  target : ℝ
  start : ℝ
  ω : ℝ
  av : ℝ
  v : ℝ
  testCount : ℕ
  baseCount : ℕ
  test : PressPersistence C.run press testCount
  base : PressPersistence baselineRun.run press baseCount
  common : C.run.good ⊆ baselineRun.run.good
  count_formula : testCount + 1 = sourcePressCount D r ν target start ω av v
    (C.run.data.pause false)
  defined : Set Ω
  defined_eq : defined = {z | 0 < C.run.count press z + baselineRun.run.count press z}
  defined_measurable : MeasurableSet defined
  defined_positive : 0 < C.run.data.μ.real defined
  integrable_ratio : Integrable (C.run.pressRatio baselineRun.run press) (cond C.run.data.μ defined)
  failure_lt_one : C.run.control.failure < 1

/-- 02.16 (16.5): the press case with its count identification derived from the press
premises by the native count, not supplied. -/
def NoisePressRace.toCase
    (P : NoisePressRace (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J) (𝒩 := 𝒩)) :
    NoisePressCase (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J) (𝒩 := 𝒩) :=
  ⟨P.C, P.baselineRun, P.press, P.D, P.r, P.ν, P.target, P.start, P.ω, P.av, P.v,
    P.testCount + 1, P.count_formula, P.baseCount + 1, Nat.succ_pos _, P.defined, P.defined_eq,
    P.defined_measurable, P.defined_positive,
    fun z hz ↦ ⟨press_count P.C.run P.press P.test z hz,
      press_count P.baselineRun.run P.press P.base z (P.common hz)⟩,
    P.integrable_ratio, P.failure_lt_one⟩

/-- 02.16 (16.5), for constant noise: the press race of `NoisePressRace` on admitted frozen
applications; its count identification is derived, never a field. -/
structure AdmittedPressRace where
  C : AdmittedFrozen Ω N n T Λ J
  baselineRun : AdmittedFrozen Ω N n T Λ J
  press : Fin N
  D : ℝ
  r : ℝ
  ν : ℝ
  target : ℝ
  start : ℝ
  ω : ℝ
  av : ℝ
  v : ℝ
  testCount : ℕ
  baseCount : ℕ
  test : PressPersistence C.run press testCount
  base : PressPersistence baselineRun.run press baseCount
  common : C.run.good ⊆ baselineRun.run.good
  count_formula : testCount + 1 = sourcePressCount D r ν target start ω av v
    (C.run.data.pause false)
  defined : Set Ω
  defined_eq : defined = {z | 0 < C.run.count press z + baselineRun.run.count press z}
  defined_measurable : MeasurableSet defined
  defined_positive : 0 < C.run.data.μ.real defined
  integrable_ratio : Integrable (C.run.pressRatio baselineRun.run press) (cond C.run.data.μ defined)
  failure_lt_one : C.run.control.failure < 1

/-- 02.16: the constant-noise press race is the general one at the constant case. -/
def AdmittedPressRace.toNoise
    (P : AdmittedPressRace (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J)) :
    NoisePressRace (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J)
      (𝒩 := constantCase Ω (CoordinateIndex (Fin N) n T Λ) J) :=
  ⟨P.C.toNoise, P.baselineRun.toNoise, P.press, P.D, P.r, P.ν, P.target, P.start, P.ω, P.av,
    P.v, P.testCount, P.baseCount, P.test, P.base, P.common,
    P.count_formula, P.defined, P.defined_eq, P.defined_measurable, P.defined_positive,
    P.integrable_ratio, P.failure_lt_one⟩

/-- 02.17 (17.1): the second-response window's upper end, measured from the onset, is
nonnegative: R2's held curve reaches b+ a positive time after its onset. -/
theorem second_response_upper_nonneg {C : LiveData Ω N n T Λ J 𝒩} {i j : Fin N}
    (W : SecondResponseWindow C i j) :
    0 ≤ max (W.onset + passageTime C.data.toPhysicalNoiseData.data.activity.ν
        W.target W.start W.bplus) (W.first.toLiveFanWindow.upper + C.data.pause false) -
        W.onset := by
  have hν := C.data.toPhysicalNoiseData.data.activity.ν_pos
  have hpass : 0 < passageTime C.data.toPhysicalNoiseData.data.activity.ν W.target W.start
      W.bplus := by
    unfold passageTime
    apply div_pos _ hν
    apply Real.log_pos
    rw [one_lt_div (by linarith [W.headroom])]
    linarith [W.start_lower, W.thresholds]
  linarith [le_max_left (W.onset + passageTime C.data.toPhysicalNoiseData.data.activity.ν
      W.target W.start W.bplus) (W.first.toLiveFanWindow.upper + C.data.pause false)]

/-- 02.17 (17.1), (13.9): the derived second-response window [L,U], measured from the onset s,
is [L-s,U-s] with L-s≥0, on the corridor event, which lies inside the event that the second
action occurs; conditioning on that event keeps the failure allowance. -/
theorem second_response_window_from_onset {C : NoiseFrozen Ω N n T Λ J 𝒩} {i j : Fin N}
    (W : SecondResponseWindow C.run i j) (occur : Set Ω)
    (hoccur : occur = {z | (C.run.data.toPhysicalNoiseData.globalData z).event false 1 ≠ none})
    (hm : MeasurableSet occur) (hp : 0 < C.run.data.μ.real occur) :
    0 ≤ max (W.onset + passageTime C.run.data.toPhysicalNoiseData.data.activity.ν
        W.target W.start W.bminus) (W.first.toLiveFanWindow.lower + C.run.data.pause false) -
        W.onset ∧
    (cond C.run.data.μ occur).real C.run.goodᶜ ≤ C.run.control.failure ∧
    ∀ z ∈ C.run.good, C.run.latency 1 z - W.onset ∈ Icc
      (max (W.onset + passageTime C.run.data.toPhysicalNoiseData.data.activity.ν
        W.target W.start W.bminus) (W.first.toLiveFanWindow.lower + C.run.data.pause false) -
          W.onset)
      (max (W.onset + passageTime C.run.data.toPhysicalNoiseData.data.activity.ν
        W.target W.start W.bplus) (W.first.toLiveFanWindow.upper + C.run.data.pause false) -
          W.onset) := by
  have hg := live_good_spec C.run
  have hsub : C.run.good ⊆ occur := by
    intro z hz
    rw [hoccur]
    exact (live_act_latency C.run 1 j _ _ (W.on_good hz)).2
  have hν := C.run.data.toPhysicalNoiseData.data.activity.ν_pos
  have hpass : 0 < passageTime C.run.data.toPhysicalNoiseData.data.activity.ν W.target W.start
      W.bminus := by
    unfold passageTime
    apply div_pos _ hν
    apply Real.log_pos
    rw [one_lt_div (by linarith [W.thresholds, W.headroom])]
    linarith [W.start_lower]
  have hLmax := le_max_left (W.onset + passageTime C.run.data.toPhysicalNoiseData.data.activity.ν
    W.target W.start W.bminus) (W.first.toLiveFanWindow.lower + C.run.data.pause false)
  refine ⟨by linarith,
    live_cond_failure_of_good_subset C.run.data.μ occur C.run.good hm hg.1 hp hsub hg.2.2,
    fun z hz ↦ ?_⟩
  have h := (live_act_latency C.run 1 j _ _ (W.on_good hz)).1
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- 02.17 (17.1), (13.9), lower mean bound: with the scored second response following its onset
almost surely on the event that it occurs, square integrability of the time from onset and its
conditional second moment at most M^2, the mean time from onset is at least (L-s)(1-eps). -/
theorem second_response_rt_lower {C : NoiseFrozen Ω N n T Λ J 𝒩} {i j : Fin N}
    (W : SecondResponseWindow C.run i j) (occur : Set Ω)
    (hoccur : occur = {z | (C.run.data.toPhysicalNoiseData.globalData z).event false 1 ≠ none})
    (hm : MeasurableSet occur) (hp : 0 < C.run.data.μ.real occur)
    (tail : MemLp (fun z ↦ C.run.latency 1 z - W.onset) 2 (cond C.run.data.μ occur))
    {M : ℝ} (hM : 0 ≤ M)
    (moment : (∫ z, (C.run.latency 1 z - W.onset) ^ 2 ∂(cond C.run.data.μ occur)) ≤ M ^ 2)
    (after : ∀ᵐ z ∂(cond C.run.data.μ occur), W.onset ≤ C.run.latency 1 z) :
    (max (W.onset + passageTime C.run.data.toPhysicalNoiseData.data.activity.ν
        W.target W.start W.bminus) (W.first.toLiveFanWindow.lower + C.run.data.pause false) -
        W.onset) * (1 - C.run.control.failure) ≤
      ∫ z, (C.run.latency 1 z - W.onset) ∂(cond C.run.data.μ occur) := by
  have hne : C.run.data.μ occur ≠ 0 := by
    intro h; have : C.run.data.μ.real occur = 0 := by simp [Measure.real, h]
    linarith
  let := cond_isProbabilityMeasure (μ := C.run.data.μ) hne
  obtain ⟨hl, hbad, hwin⟩ := second_response_window_from_onset W occur hoccur hm hp
  set f : Ω → ℝ := fun z ↦ C.run.latency 1 z - W.onset
  set g : Ω → ℝ := fun z ↦ max (f z) 0
  have hfg : g =ᵐ[cond C.run.data.μ occur] f := by
    filter_upwards [after] with z hz
    exact max_eq_left (sub_nonneg.mpr hz)
  have hgL : MemLp g 2 (cond C.run.data.μ occur) := (memLp_congr_ae hfg).mpr tail
  have hgm : (∫ z, g z ^ 2 ∂(cond C.run.data.μ occur)) ≤ M ^ 2 := by
    rw [integral_congr_ae (hfg.mono fun z hz ↦ congrArg (· ^ 2) hz)]
    exact moment
  have hgw : ∀ z ∈ C.run.good, g z ∈ Icc
      (max (W.onset + passageTime C.run.data.toPhysicalNoiseData.data.activity.ν
        W.target W.start W.bminus) (W.first.toLiveFanWindow.lower + C.run.data.pause false) -
          W.onset)
      (max (W.onset + passageTime C.run.data.toPhysicalNoiseData.data.activity.ν
        W.target W.start W.bplus) (W.first.toLiveFanWindow.upper + C.run.data.pause false) -
          W.onset) := by
    intro z hz
    have h := hwin z hz
    have : g z = f z := max_eq_left (hl.trans h.1)
    rw [this]; exact h
  have b := live_window_mean (cond C.run.data.μ occur) C.run.good (live_good_spec C.run).1 g
    (fun z ↦ le_max_right _ _) hgL hl (second_response_upper_nonneg W) hM hgm hbad hgw
  rw [← integral_congr_ae hfg]
  exact b.1

/-- 02.17 (17.1), (13.9), upper mean bound: with square integrability of the time from onset on
the event that the second action occurs and its conditional second moment at most M^2, the mean
time from onset is at most (U-s)+M sqrt(eps). No sign of the time is assumed. -/
theorem second_response_rt_upper {C : NoiseFrozen Ω N n T Λ J 𝒩} {i j : Fin N}
    (W : SecondResponseWindow C.run i j) (occur : Set Ω)
    (hoccur : occur = {z | (C.run.data.toPhysicalNoiseData.globalData z).event false 1 ≠ none})
    (hm : MeasurableSet occur) (hp : 0 < C.run.data.μ.real occur)
    (tail : MemLp (fun z ↦ C.run.latency 1 z - W.onset) 2 (cond C.run.data.μ occur))
    {M : ℝ} (hM : 0 ≤ M)
    (moment : (∫ z, (C.run.latency 1 z - W.onset) ^ 2 ∂(cond C.run.data.μ occur)) ≤ M ^ 2) :
    (∫ z, (C.run.latency 1 z - W.onset) ∂(cond C.run.data.μ occur)) ≤
      (max (W.onset + passageTime C.run.data.toPhysicalNoiseData.data.activity.ν
        W.target W.start W.bplus) (W.first.toLiveFanWindow.upper + C.run.data.pause false) -
          W.onset) + M * Real.sqrt C.run.control.failure := by
  have hne : C.run.data.μ occur ≠ 0 := by
    intro h; have : C.run.data.μ.real occur = 0 := by simp [Measure.real, h]
    linarith
  let := cond_isProbabilityMeasure (μ := C.run.data.μ) hne
  obtain ⟨hl, hbad, hwin⟩ := second_response_window_from_onset W occur hoccur hm hp
  set f : Ω → ℝ := fun z ↦ C.run.latency 1 z - W.onset
  set ν' := cond C.run.data.μ occur
  have hg := (live_good_spec C.run).1
  have hi : Integrable f ν' := tail.integrable (by norm_num)
  have hsplit := integral_add_compl hg hi
  have hU := second_response_upper_nonneg W
  have hup : (∫ z in C.run.good, f z ∂ν') ≤ ν'.real C.run.good *
      (max (W.onset + passageTime C.run.data.toPhysicalNoiseData.data.activity.ν
        W.target W.start W.bplus) (W.first.toLiveFanWindow.upper + C.run.data.pause false) -
          W.onset) := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on hi.integrableOn (integrable_const _) hg (fun z hz ↦ (hwin z hz).2)
  have habs : MemLp (fun z ↦ |f z|) 2 ν' := by simpa [Real.norm_eq_abs] using tail.norm
  have habs2 : (∫ z, |f z| ^ 2 ∂ν') ≤ M ^ 2 := by
    simp only [sq_abs]; exact moment
  have htail := live_second_moment_tail ν' C.run.goodᶜ (fun z ↦ |f z|) (fun z ↦ abs_nonneg _)
    habs hM habs2 hbad
  have hbadle : (∫ z in C.run.goodᶜ, f z ∂ν') ≤ ∫ z in C.run.goodᶜ, |f z| ∂ν' :=
    setIntegral_mono hi.integrableOn (habs.integrable (by norm_num)).integrableOn
      (fun z ↦ le_abs_self _)
  have hm1 : ν'.real C.run.good ≤ 1 := by simp
  have hu := mul_le_mul_of_nonneg_right hm1 hU
  change (∫ z, f z ∂ν') ≤ _
  linarith

/-- For any case of noise. At the constant case this theorem is
`result_02_17_clause_1`. -/
theorem result_02_17_clause_1_general (CS CL : NoiseFrozen Ω N n T Λ J 𝒩) (i j : Fin N)
    (WS : SecondResponseWindow CS.run i j) (WL : SecondResponseWindow CL.run i j)
    (separation : max (WL.onset + passageTime CL.run.data.toPhysicalNoiseData.data.activity.ν
        WL.target WL.start WL.bplus) (WL.first.toLiveFanWindow.upper + CL.run.data.pause false) -
        WL.onset <
      max (WS.onset + passageTime CS.run.data.toPhysicalNoiseData.data.activity.ν
        WS.target WS.start WS.bminus) (WS.first.toLiveFanWindow.lower + CS.run.data.pause false) -
        WS.onset)
    (occurS occurL : Set Ω)
    (hoccurS : occurS = {z | (CS.run.data.toPhysicalNoiseData.globalData z).event false 1 ≠ none})
    (hoccurL : occurL = {z | (CL.run.data.toPhysicalNoiseData.globalData z).event false 1 ≠ none})
    (hmS : MeasurableSet occurS) (hmL : MeasurableSet occurL)
    (hpS : 0 < CS.run.data.μ.real occurS) (hpL : 0 < CL.run.data.μ.real occurL)
    (tailS : MemLp (fun z ↦ CS.run.latency 1 z - WS.onset) 2 (cond CS.run.data.μ occurS))
    (tailL : MemLp (fun z ↦ CL.run.latency 1 z - WL.onset) 2 (cond CL.run.data.μ occurL))
    {MS ML : ℝ} (hMS : 0 ≤ MS) (hML : 0 ≤ ML)
    (momentS : (∫ z, (CS.run.latency 1 z - WS.onset) ^ 2 ∂(cond CS.run.data.μ occurS)) ≤ MS ^ 2)
    (momentL : (∫ z, (CL.run.latency 1 z - WL.onset) ^ 2 ∂(cond CL.run.data.μ occurL)) ≤ ML ^ 2)
    (scoredAfterOnset : ∀ᵐ z ∂(cond CS.run.data.μ occurS), WS.onset ≤ CS.run.latency 1 z)
    (meanMargin : (max (WL.onset + passageTime CL.run.data.toPhysicalNoiseData.data.activity.ν
        WL.target WL.start WL.bplus) (WL.first.toLiveFanWindow.upper + CL.run.data.pause false) -
        WL.onset) + ML * Real.sqrt CL.run.control.failure <
      (max (WS.onset + passageTime CS.run.data.toPhysicalNoiseData.data.activity.ν
        WS.target WS.start WS.bminus) (WS.first.toLiveFanWindow.lower + CS.run.data.pause false) -
        WS.onset) * (1 - CS.run.control.failure)) :
    1 - (CS.run.control.failure + CL.run.control.failure) ≤
      (CS.run.data.μ.prod CL.run.data.μ).real
        {z | CL.run.latency 1 z.2 - WL.onset < CS.run.latency 1 z.1 - WS.onset} ∧
    (∫ z, (CL.run.latency 1 z - WL.onset) ∂(cond CL.run.data.μ occurL)) <
      ∫ z, (CS.run.latency 1 z - WS.onset) ∂(cond CS.run.data.μ occurS) := by
  have hm := live_product_good CS.run.data.μ CL.run.data.μ CS.run.good CL.run.good
    (live_good_spec CS.run).1 (live_good_spec CL.run).1 (live_good_spec CS.run).2.2
      (live_good_spec CL.run).2.2
  have bS := second_response_rt_lower WS occurS hoccurS hmS hpS tailS hMS momentS scoredAfterOnset
  have bL := second_response_rt_upper WL occurL hoccurL hmL hpL tailL hML momentL
  refine ⟨hm.trans (measureReal_mono ?_), by linarith [bS, bL]⟩
  intro z hz
  have h1 := (live_act_latency CS.run 1 j _ _ (WS.on_good hz.1)).1.1
  have h2 := (live_act_latency CL.run 1 j _ _ (WL.on_good hz.2)).1.2
  change CL.run.latency 1 z.2 - WL.onset < CS.run.latency 1 z.1 - WS.onset
  linarith

/-- 02.16 (16.5): with positive press sensitivity a_v and both effective thresholds ω+a_v v
inside (start, target), the source press count can only fall as the light's aversion v rises:
a higher threshold is reached later, leaving fewer pauses in the test. -/
theorem sourcePressCount_antitone {D r ν target start ω av θ v1 v2 : ℝ} (hν : 0 < ν)
    (hav : 0 < av) (hθ : 0 < θ) (hv : v1 ≤ v2) (hlow : start < ω + av * v1)
    (hhigh : ω + av * v2 < target) :
    sourcePressCount D r ν target start ω av v2 θ ≤
      sourcePressCount D r ν target start ω av v1 θ := by
  unfold sourcePressCount
  have hp := passageTime_need_mono (ν := ν) (c := target) (z := start) hν hlow
    (by nlinarith : ω + av * v1 ≤ ω + av * v2) hhigh
  have hfl : ⌊(D - max r (passageTime ν target start (ω + av * v2))) / θ⌋ ≤
      ⌊(D - max r (passageTime ν target start (ω + av * v1))) / θ⌋ := by
    apply Int.floor_le_floor
    apply div_le_div_of_nonneg_right _ hθ.le
    linarith [max_le_max (le_refl r) hp]
  apply Int.toNat_le_toNat
  omega

/-- For any case of noise. At the constant case this theorem is
`result_02_16_clause_1`. -/
theorem result_02_16_clause_1_general (E : NoiseExperiment Ω N n T Λ J 𝒩) (b : Fin n) (τ : T)
    (compound single : NoisePressRace (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J)
      (𝒩 := 𝒩))
    {pL q QS Tt : ℝ} (hpL : 0 < pL) (hq : 0 < q) (hQS : 0 ≤ QS) (hT : 0 ≤ Tt)
    {h R : ℝ → ℝ} (hh : Continuous h) (hR : IntervalIntegrable R volume 0 Tt)
    (hRnn : ∀ s, 0 ≤ R s) (hhnn : ∀ s, 0 ≤ h s)
    {m : ℕ} (a len hj Rj Bminus Bplus : Fin m → ℝ) (hlen : ∀ j, 0 < len j)
    (hin : ∀ j, 0 ≤ a j ∧ a j + len j ≤ Tt)
    (hdisj : ∀ j k, j ≠ k → Disjoint (Icc (a j) (a j + len j)) (Icc (a k) (a k + len k)))
    (hoff : ∀ s ∈ Icc 0 Tt, (∀ j, s ∉ Icc (a j) (a j + len j)) → R s = 0)
    (hbounds : ∀ j, ∀ s ∈ Icc (a j) (a j + len j), hj j ≤ h s ∧ Rj j ≤ R s ∧
      Bminus j ≤ shockFeedback (E.data.data.τ τ) h Tt s ∧
        shockFeedback (E.data.data.τ τ) h Tt s ≤ Bplus j)
    (hhj : ∀ j, 0 < hj j) (hRj : ∀ j, 0 < Rj j) (hB : ∀ j, 0 < Bminus j) (hm : 0 < m)
    (hvC : compound.v = pL * learnedFactor (E.data.data.η b) (E.data.data.τ τ) h R Tt
      (QS + q ^ 2))
    (hvS : single.v = pL * learnedFactor (E.data.data.η b) (E.data.data.τ τ) h R Tt QS)
    (hD : compound.D = single.D) (hr : compound.r = single.r) (hν : compound.ν = single.ν)
    (htarget : compound.target = single.target) (hstart : compound.start = single.start)
    (hω : compound.ω = single.ω) (hav : compound.av = single.av)
    (hθ : compound.C.run.data.pause false = single.C.run.data.pause false)
    (hνpos : 0 < single.ν) (havpos : 0 < single.av)
    (hreach : single.start < single.ω + single.av * compound.v)
    (hhead : single.ω + single.av * single.v < single.target)
    (sourceRatioMargin : single.C.run.control.failure / (1 - single.C.run.control.failure) +
      compound.C.run.control.failure / (1 - compound.C.run.control.failure) <
        ((compound.testCount + 1 : ℕ) : ℝ) / (((compound.testCount + 1 : ℕ) : ℝ) +
          ((compound.baseCount + 1 : ℕ) : ℝ)) -
        ((single.testCount + 1 : ℕ) : ℝ) / (((single.testCount + 1 : ℕ) : ℝ) +
          ((single.baseCount + 1 : ℕ) : ℝ))) :
    compound.v < single.v ∧ single.testCount ≤ compound.testCount ∧
    (∫ z, single.C.run.pressRatio single.baselineRun.run single.press z
        ∂(cond single.C.run.data.μ single.defined)) <
      ∫ z, compound.C.run.pressRatio compound.baselineRun.run compound.press z
        ∂(cond compound.C.run.data.μ compound.defined) := by
  have hgap := result_02_16_clause_2_general E b τ hpL hq hQS hT hh hR hRnn hhnn a len hj Rj
    Bminus Bplus hlen hin hdisj hoff hbounds hhj hRj hB hm
  have hv : compound.v < single.v := by
    rw [hvC, hvS]
    linarith [hgap.1, hgap.2]
  refine ⟨hv, ?_, result_02_16_live_order_general compound.toCase single.toCase sourceRatioMargin⟩
  have hcount := sourcePressCount_antitone (D := single.D) (r := single.r)
    (target := single.target) (start := single.start) (ω := single.ω)
    (θ := single.C.run.data.pause false) hνpos havpos (single.C.run.data.pause_pos false)
    hv.le hreach hhead
  have hc := compound.count_formula
  have hs := single.count_formula
  rw [hD, hr, hν, htarget, hstart, hω, hav, hθ] at hc
  omega

/-- For any case of noise. At the constant case this theorem is
`result_02_16_clause_1_mechanism`. -/
theorem result_02_16_clause_1_mechanism_general (E : NoiseExperiment Ω N n T Λ J 𝒩) (b : Fin n)
    (τ : T) :
    let d := E.data.toPhysicalNoiseData.data
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (γ : Fin N → ℝ) (hv hd z R : ℝ),
      (∀ j, d.presence (mindTrace s j) = γ j * hv) →
      (∀ j, assembledPresenceRate d s j = γ j * hd) →
      (∀ j, mindValue s j b τ = γ j * z) → d.reward u b = R →
      d.response (assembledResidual d u s τ) b = assembledResidual d u s τ b → ∀ i,
        assembledDrift d u q s (.inr (.inr (.inl (i, b, τ)))) =
          γ i * (d.η b * hv * (R + (∑ j, γ j ^ 2) * (hd - hv / d.τ τ) * z))) ∧
    (∀ (Q Tt T : ℝ) (h h' R : ℝ → ℝ), (∀ t, HasDerivAt h (h' t) t) →
      IntervalIntegrable R volume 0 Tt → T ∈ Ioo 0 Tt → ContinuousAt R T →
      HasDerivAt (fun t ↦ learnedFactor (d.η b) (d.τ τ) h R t Q)
        (d.η b * h T * (R T + Q * (h' T - h T / d.τ τ) *
          learnedFactor (d.η b) (d.τ τ) h R T Q)) T) := by
  intro d
  exact ⟨fun u q s γ hv hd z R hpres hrate hvalue hreward hlinear i ↦
      separable_value_drift d u q s b τ γ hpres hrate hvalue hreward hlinear i,
    fun Q Tt T h h' R hh hR hT hRc ↦ learnedFactor_hasDerivAt hh hR hT hRc⟩

/-- For any case of noise. At the constant case this theorem is
`result_02_9_clause_6`. -/
theorem result_02_9_clause_6_general (E : NoiseExperiment Ω N n T Λ J 𝒩) :
    (∀ x ∈ (instanceArgumentDomain : Set (InstanceArguments N n T Λ)),
      (∀ i b a, mindValue x.1 i b a = 0) → ∀ i a,
        (fun b j ↦ E.mind.amplitude x (.inr (.inr (.inl (i, b, a)))) j) ≠ 0) ∧
    (∀ (z : Ω) (t : ℝ), 0 ≤ t → ∀ i b a,
      mindValue ((E.data.toPhysicalNoiseData.globalData z).state t) i b a =
        mindValue ((E.data.toPhysicalNoiseData.globalData z).state 0) i b a +
        (∫ s in (0 : ℝ)..t, assembledDrift (E.data.toPhysicalNoiseData.globalData z).data
          ((E.data.toPhysicalNoiseData.globalData z).input s)
          ((E.data.toPhysicalNoiseData.globalData z).pulse s)
          ((E.data.toPhysicalNoiseData.globalData z).state s) (.inr (.inr (.inl (i, b, a))))) +
        (E.data.toPhysicalNoiseData.globalData z).driver t.toNNReal
          (.inr (.inr (.inl (i, b, a))))) ∧
    InstanceAdmission rankTwoInstance ∧
    (Matrix.of fun (i : Fin 2) (b : Fin 2) ↦ ∑ j, rankTwoInstance.amplitude 0
      (.inr (.inr (.inl (i, b, ())))) j *
        (if j = .inr (.inr (.inl (0, 0, ()))) ∨ j = .inr (.inr (.inl (1, 1, ()))) then 1 else 0)
      ).rank = 2 := by
  refine ⟨fun x hx _ i a ↦ E.admission.value_noise_present x hx i a, ?_, rankTwo_admission,
    rankTwo_value_innovation⟩
  intro z t ht i b a
  have h := physicalGlobal_coordinate_equation (E.data.toPhysicalNoiseData.globalData z) t ht
    (.inr (.inr (.inl (i, b, a))))
  simpa [mindValue] using h

/-- For any case of noise. At the constant case this theorem is
`result_02_1_clause_3`. -/
theorem result_02_1_clause_3_general (E : NoiseExperiment Ω N n T Λ J 𝒩) (z : Ω) :
    let G := E.data.toPhysicalNoiseData.globalData z
    (∀ j t i, G.event true j = some (t, i) →
      G.reads.awarenessBar ≤ mindActivity (G.state t) i ∧
        G.reads.attentionBar ≤ G.reads.attention (physicalReadState i (G.realPath t))) ∧
    (∀ j t i, G.event false j = some (t, i) →
      G.reads.outputs i = true ∧
        G.reads.actionBar ≤ G.reads.output (physicalReadState i (G.realPath t))) ∧
    (∀ (H : ℝ≥0) (t : ℝ), t ∈ Icc 0 (H : ℝ) → ∀ i, G.pulse t i ∈ ({0, 1} : Set ℝ) ∧
      G.pulse t i = historyPulse (G.pause true) ((G.toFinite H).coupledHistory true).val t i) ∧
    (∀ (H : ℝ) (c : Bool) (k : ℕ) (t : ℝ) (i : Fin N),
      ((G.native H c).search k).event = some (t, i) →
        (G.native H c).release (k + 1) = t + G.pause c) ∧
    InstanceAdmission (baseInstance 1) ∧
    assembledDrift (baseInstance 1).drift 0
        (fun _ ↦ historyPulse ((baseInstance 1).pause true) (oneFocusHistory 0 (0 : Fin 1)) 0 0) 0
        (.inr (.inl 0)) ≠
      assembledDrift (baseInstance 1).drift 0
        (fun _ ↦ historyPulse ((baseInstance 1).pause true) (emptyHistory (Fin 1)) 0 0) 0
        (.inr (.inl 0)) := by
  intro G
  refine ⟨?_, ?_, ?_, fun H c k t i he ↦ (G.native H c).next_release k t i he,
    base_admission 1 one_pos, ?_⟩
  · intro j t i he
    have hg := physicalGlobal_event_guard G true j he
    simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk, ite_true, le_min_iff,
      sub_nonneg] at hg
    exact hg
  · intro j t i he
    have hg := physicalGlobal_event_guard G false j he
    simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk, Bool.false_eq_true,
      ite_false] at hg
    by_cases ho : G.reads.outputs i = true
    · simp only [ho, ite_true, sub_nonneg] at hg
      exact ⟨ho, hg⟩
    · simp only [ho, Bool.false_eq_true, ite_false] at hg
      norm_num at hg
  · intro H t ht i
    have hp := physicalGlobal_pulse_eq G H t ht i
    exact ⟨hp ▸ historyPulse_binary _ _ t i, hp⟩
  · have hw := historyPulse_witness (ρ := (baseInstance 1).pause true) (s := 0)
      (by norm_num [baseInstance]) (0 : Fin 1)
    have h1 : (fun _ : Fin 1 ↦ historyPulse ((baseInstance 1).pause true)
        (oneFocusHistory 0 (0 : Fin 1)) 0 0) = fun _ ↦ 1 := funext fun _ ↦ hw.2
    have h0 : (fun _ : Fin 1 ↦ historyPulse ((baseInstance 1).pause true)
        (emptyHistory (Fin 1)) 0 0) = fun _ ↦ 0 := funext fun _ ↦ hw.1
    rw [h1, h0]
    exact base_pulse_drift

/-- For any case of noise. At the constant case this theorem is
`result_02_20_clause_5_bracket`. -/
theorem result_02_20_clause_5_bracket_general (C : NoiseFrozen Ω N n T Λ J 𝒩) :
    1 - C.run.control.failure ≤ C.run.data.μ.real C.run.good ∧ ∀ z ∈ C.run.good,
    (∀ (f : MindState (Fin N) n T Λ → ℝ) (εS ϑ : ℝ),
      (∀ x y : MindState (Fin N) n T Λ, ‖x - y‖ ≤ C.run.control.error → |f x - f y| ≤ εS) →
      firstHit C.run.horizon (fun t ↦ ϑ - εS ≤
          f (C.run.reference.path.IccExtend C.run.horizon.coe_nonneg t)) ≤
        firstHit C.run.horizon
          (fun t ↦ ϑ ≤ f ((C.run.data.toPhysicalNoiseData.globalData z).state t)) ∧
      firstHit C.run.horizon
          (fun t ↦ ϑ ≤ f ((C.run.data.toPhysicalNoiseData.globalData z).state t)) ≤
        firstHit C.run.horizon (fun t ↦ ϑ + εS ≤
          f (C.run.reference.path.IccExtend C.run.horizon.coe_nonneg t))) ∧
    (∀ (i : Fin N) (ϑ : ℝ),
      firstHit C.run.horizon (fun t ↦ ϑ - C.run.error ≤ C.run.score i t) ≤
        firstHit C.run.horizon (fun t ↦ ϑ ≤
          frozenScoreActual C.run.data.toPhysicalNoiseData C.run.data.reads.output z i t) ∧
      firstHit C.run.horizon (fun t ↦ ϑ ≤
          frozenScoreActual C.run.data.toPhysicalNoiseData C.run.data.reads.output z i t) ≤
        firstHit C.run.horizon (fun t ↦ ϑ + C.run.error ≤ C.run.score i t)) ∧
    (∀ (i : Fin N) (ϑ : ℝ),
      firstHit C.run.horizon (fun t ↦ ϑ - C.run.control.scoreError C.run.data.reads.attention
          C.experiment.admission.attention_lipschitz ≤
          frozenScoreReference C.run.reference C.run.data.reads.attention i t) ≤
        firstHit C.run.horizon (fun t ↦ ϑ ≤
          frozenScoreActual C.run.data.toPhysicalNoiseData C.run.data.reads.attention z i t) ∧
      firstHit C.run.horizon (fun t ↦ ϑ ≤
          frozenScoreActual C.run.data.toPhysicalNoiseData C.run.data.reads.attention z i t) ≤
        firstHit C.run.horizon (fun t ↦ ϑ + C.run.control.scoreError C.run.data.reads.attention
          C.experiment.admission.attention_lipschitz ≤
          frozenScoreReference C.run.reference C.run.data.reads.attention i t)) := by
  refine ⟨(live_good_spec C.run).2.1, fun z hz ↦ ⟨?_, ?_, ?_⟩⟩
  · intro f εS ϑ hf
    apply firstHit_bracket
    intro t ht
    exact hf _ _ ((frozen_good_spec C.run.control).2.2 z hz t ht).1
  · intro i ϑ
    exact firstHit_bracket (fun t ht ↦
      (C.run.control.scoreTube _ C.run.output_regular).distance z hz i t ht)
  · intro i ϑ
    exact firstHit_bracket (fun t ht ↦
      (C.run.control.scoreTube _ C.experiment.admission.attention_lipschitz).distance z hz i t ht)

/-- For any case of noise. At the constant case this theorem is
`result_02_18_clause_3_live`. -/
theorem result_02_18_clause_3_live_general (C : NoiseFrozen Ω N n T Λ J 𝒩) (light : Fin N)
    {a K I d : ℝ} (ha : 0 < a) (hK : 0 < K) (hI : 0 ≤ I) (hd : 0 < d)
    (hdH : d ≤ C.run.horizon) (hrest : C.run.refAct light 0 = 0)
    (hexposure : ∀ s ∈ Ioc 0 d, C.run.reference.target light s =
      max (a * I / (K + a * I) - C.run.data.toPhysicalNoiseData.data.activity.g) 0)
    (hoffset : ∀ s ∈ Ioc d (C.run.horizon : ℝ), C.run.reference.target light s ≤
      max (a * I / (K + a * I) - C.run.data.toPhysicalNoiseData.data.activity.g) 0 *
        (1 - Real.exp (-C.run.data.toPhysicalNoiseData.data.activity.ν * d)))
    (hband : C.run.control.error < C.run.data.reads.awarenessBar)
    (hrange : C.run.data.toPhysicalNoiseData.data.activity.g +
      (C.run.data.reads.awarenessBar + C.run.control.error) /
        (1 - Real.exp (-C.run.data.toPhysicalNoiseData.data.activity.ν * d)) < 1) :
    let ν := C.run.data.toPhysicalNoiseData.data.activity.ν
    let g := C.run.data.toPhysicalNoiseData.data.activity.g
    let α := C.run.data.reads.awarenessBar
    let E := C.run.control.error
    let F := 1 - Real.exp (-ν * d)
    let Iminus := K / a * (g + (α - E) / F) / (1 - g - (α - E) / F)
    let Iplus := K / a * (g + (α + E) / F) / (1 - g - (α + E) / F)
    let seen := {z | ∃ t ∈ Icc 0 (C.run.horizon : ℝ),
      α ≤ (C.run.data.toPhysicalNoiseData.globalData z).state t (.inr (.inl light))}
    (I < Iminus → C.run.data.μ.real seen ≤ C.run.control.failure) ∧
    (Iplus ≤ I → 1 - C.run.control.failure ≤ C.run.data.μ.real
      {z | α ≤ (C.run.data.toPhysicalNoiseData.globalData z).state d (.inr (.inl light))}) ∧
    (Iplus ≤ I → 1 - C.run.control.failure ≤ C.run.data.μ.real seen) ∧
    (∀ q, C.run.control.failure < q → q < 1 - C.run.control.failure →
      (q ≤ C.run.data.μ.real seen → Iminus ≤ I) ∧ (C.run.data.μ.real seen ≤ q → I < Iplus)) := by
  intro ν g α E F Iminus Iplus seen
  have hν : 0 < ν := C.run.data.toPhysicalNoiseData.data.activity.ν_pos
  have hH := C.run.horizon.coe_nonneg
  have hE : 0 ≤ E := C.run.control.stateTube.error_nonneg
  have hFp : 0 < F := by
    have : Real.exp (-ν * d) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    simp only [F]; linarith
  set c := max (a * I / (K + a * I) - g) 0 with hc
  have hc0 : 0 ≤ c := le_max_right _ _
  have hrange' : g + (α - E) / F < 1 := by
    have : (α - E) / F ≤ (α + E) / F := div_le_div_of_nonneg_right (by linarith) hFp.le
    linarith
  -- the reference during exposure and its peak at offset
  have hexp (t : ℝ) (ht : t ∈ Icc 0 d) : C.run.refAct light t = referenceActivity ν c 0 t := by
    have h := frozenReference_activity_const C.run.reference light ht.1 (ht.2.trans hdH)
      (fun s hs ↦ hexposure s ⟨hs.1, hs.2.trans ht.2⟩)
    change C.run.refAct light t = _ at h
    rw [h]
    change referenceActivity ν c (C.run.refAct light 0) t = _
    rw [hrest]
  have hpeak : C.run.refAct light d = c * F := by
    rw [hexp d ⟨hd.le, le_rfl⟩]; simp only [referenceActivity, F]; ring
  have hbelow (t : ℝ) (ht : t ∈ Icc 0 (C.run.horizon : ℝ)) : C.run.refAct light t ≤ c * F := by
    by_cases htd : t ≤ d
    · rw [hexp t ⟨ht.1, htd⟩]
      simp only [referenceActivity, F]
      have : Real.exp (-ν * d) ≤ Real.exp (-ν * t) := Real.exp_le_exp.mpr (by nlinarith)
      nlinarith
    · have hdt : d ≤ t := (lt_of_not_ge htd).le
      have hb := (frozenReference_activity_bounds C.run.reference light hd.le hdt ht.2).2
        (fun s hs ↦ hoffset s ⟨hs.1, hs.2.trans ht.2⟩)
      change C.run.refAct light t ≤ referenceActivity ν (c * F) (C.run.refAct light d) (t - d)
        at hb
      rw [hpeak] at hb
      have hcf : referenceActivity ν (c * F) (c * F) (t - d) = c * F := by
        simp [referenceActivity]
      linarith
  have hlow : I < Iminus → c * F < α - E := by
    intro hlt
    by_contra hn
    have hge : α - E ≤ referenceActivity ν c 0 d := by
      rw [← hexp d ⟨hd.le, le_rfl⟩, hpeak]; linarith
    have := (visibility_boundary hν ha hK (by linarith) hd hI hrange').mp hge
    exact absurd this (not_le.mpr hlt)
  have hhigh : Iplus ≤ I → α + E ≤ c * F := by
    intro hle
    have := (visibility_boundary hν ha hK (by linarith) hd hI hrange).mpr hle
    rw [← hexp d ⟨hd.le, le_rfl⟩, hpeak] at this
    exact this
  have hdist (z : Ω) (hz : z ∈ C.run.good) (t : ℝ) (ht : t ∈ Icc 0 (C.run.horizon : ℝ)) :=
    abs_le.mp (C.run.control.stateTube.distance z hz (.inr (.inl light)) t ht)
  have hoffset_good : Iplus ≤ I → C.run.good ⊆
      {z | α ≤ (C.run.data.toPhysicalNoiseData.globalData z).state d (.inr (.inl light))} := by
    intro hle z hz
    have h1 := (hdist z hz d ⟨hd.le, hdH⟩).1
    have h2 := hhigh hle
    rw [← hpeak] at h2
    change α ≤ (C.run.data.toPhysicalNoiseData.globalData z).state d (.inr (.inl light))
    change -E ≤ _ - C.run.refAct light d at h1
    linarith
  have hseen_low : I < Iminus → C.run.data.μ.real seen ≤ C.run.control.failure := by
    intro hlt
    refine (measureReal_mono ?_).trans (live_good_spec C.run).2.2
    intro z hzs hz
    obtain ⟨t, ht, hge⟩ := hzs
    have h1 := (hdist z hz t ht).2
    have h2 := hbelow t ht
    have h3 := hlow hlt
    change _ - C.run.refAct light t ≤ E at h1
    linarith
  have hseen_high : Iplus ≤ I → 1 - C.run.control.failure ≤ C.run.data.μ.real seen :=
    fun hle ↦ (live_good_spec C.run).2.1.trans (measureReal_mono (fun z hz ↦
      ⟨d, ⟨hd.le, hdH⟩, hoffset_good hle hz⟩))
  refine ⟨hseen_low,
    fun hle ↦ (live_good_spec C.run).2.1.trans (measureReal_mono (hoffset_good hle)),
    hseen_high, fun q hq1 hq2 ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩⟩
  · by_contra hn
    have := hseen_low (lt_of_not_ge hn)
    linarith
  · by_contra hn
    have := hseen_high (le_of_not_gt hn)
    linarith

/-- For any case of noise. At the constant case this theorem is
`result_02_20_clause_4_learning`. -/
theorem result_02_20_clause_4_learning_general (C : NoiseLearning Ω N n T Λ J 𝒩) {ι : Type*}
    (F : ι → (ℝ → MindState (Fin N) n T Λ) → (Fin N → ℝ → ℝ) → (Fin N → ℝ → ℝ) → ℝ)
    (LS LY LO : ι → ℝ)
    (sensitivity : ∀ k x x' Y Y' O O' (eS eY eO : ℝ),
      (∀ t ∈ Icc 0 (C.run.horizon : ℝ), ∀ j, |x t j - x' t j| ≤ eS) →
      (∀ t ∈ Icc 0 (C.run.horizon : ℝ), ∀ i, |Y i t - Y' i t| ≤ eY) →
      (∀ t ∈ Icc 0 (C.run.horizon : ℝ), ∀ i, |O i t - O' i t| ≤ eO) →
      |F k x Y O - F k x' Y' O'| ≤ LS k * eS + LY k * eY + LO k * eO)
    (margin : ∀ z k, LS k * C.run.control.error + LY k * C.run.control.scoreError
        C.run.data.reads.attention C.experiment.admission.attention_lipschitz +
        LO k * C.run.control.scoreError C.run.data.reads.output C.run.output_regular <
      F k (fun t ↦ (C.run.reference z).path.IccExtend C.run.horizon.coe_nonneg t)
        (learningScoreReference C.run.reference C.run.data.reads.attention z)
        (learningScoreReference C.run.reference C.run.data.reads.output z)) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∀ k,
      0 < F k (fun t ↦ (C.run.data.toPhysicalNoiseData.globalData z).state t)
        (learningScoreActual C.run.data.toPhysicalNoiseData C.run.data.reads.attention z)
        (learningScoreActual C.run.data.toPhysicalNoiseData C.run.data.reads.output z)} := by
  refine (learningRun_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz k
  have hs := sensitivity k
    (fun t ↦ (C.run.data.toPhysicalNoiseData.globalData z).state t)
    (fun t ↦ (C.run.reference z).path.IccExtend C.run.horizon.coe_nonneg t)
    (learningScoreActual C.run.data.toPhysicalNoiseData C.run.data.reads.attention z)
    (learningScoreReference C.run.reference C.run.data.reads.attention z)
    (learningScoreActual C.run.data.toPhysicalNoiseData C.run.data.reads.output z)
    (learningScoreReference C.run.reference C.run.data.reads.output z)
    C.run.control.error
    (C.run.control.scoreError C.run.data.reads.attention C.experiment.admission.attention_lipschitz)
    (C.run.control.scoreError C.run.data.reads.output C.run.output_regular)
    (fun t ht j ↦ learning_state_distance C.run.control z hz j t ht)
    (fun t ht i ↦ learning_score_distance C.run.control _
      C.experiment.admission.attention_lipschitz z hz i t ht)
    (fun t ht i ↦ learning_score_distance C.run.control _ C.run.output_regular z hz i t ht)
  have hm := margin z k
  have := (abs_le.mp hs).1
  linarith

end
end MindFormal
