import MindFormal.Chapters.Ch08.NativeBrownianValues
import MindFormal.Chapters.Ch08.TwoTraceCredit
import MindFormal.Chapters.Ch08.TwoTraceNative
import MindFormal.Chapters.Ch08.SubthresholdProbability
import MindFormal.Chapters.Ch08.RepeatedContexts
import MindFormal.Chapters.Ch08.TemplateErrors
import MindFormal.Chapters.Ch08.ReadNoise
import MindFormal.Chapters.Ch08.OnsetCredit
import MindFormal.Chapters.Ch08.ApproachCorner
import MindFormal.Chapters.Ch08.ValuePlateaux
import MindFormal.Chapters.Ch08.MarkerHistories
import MindFormal.Chapters.Ch08.MarkerOccupation
import MindFormal.Chapters.Ch08.OmissionCredit
import MindFormal.Chapters.Ch08.SignalWindows
import MindFormal.Chapters.Ch08.ApproachAndLiking
import MindFormal.Chapters.Ch08.ValueWriter
import MindFormal.Chapters.Ch08.ValueCurves
import MindFormal.Chapters.Ch08.ValueTransfer
import MindFormal.Chapters.Ch08.HistoryBank
import MindFormal.Chapters.Ch08.SurpriseRace
import MindFormal.Chapters.Ch08.HubBank
import MindFormal.Chapters.Ch06.MovingTargetComparison
import MindFormal.Chapters.Ch08.MediumRace
import MindFormal.Chapters.Ch08.ContrastConstancy
import MindFormal.Chapters.Ch04.LearningWindows
import MindTag
import MindFormal.Chapters.Ch08.FiniteWitnessFamily
import MindFormal.Chapters.Ch08.EnteringNullContrast
import MindFormal.Chapters.Ch08.NativeNoWrite
import MindFormal.Chapters.Ch08.DiagnosticReferenceBounds
import MindFormal.Chapters.Ch08.AffineContextPhysical
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
Chapter 8's statements (Value): every theorem tagged for a chapter 8 entry (13.13 to 13.20, in
`derivations/08-value.md`), with its reading (its docstring) and its tag. The proofs are beside it,
in `Chapters/Ch08/`: `ValueWriter` (III's vector writer, its exact accounting on the reference and
on the actual run on the mind's own noise, and the held-presence value comparisons), `ValueCurves`
(the comparison curves as functions), `ValueTransfer` (the corridor on the mind's own noise and
the margin transfers), `HistoryBank` (the history bank's contrasts, the integrating factors on the
reference and the actual run, the forecast course), `SurpriseRace` (the onset root and the
first-crossing race), `HubBank` (the hub and goods banks) and `MediumRace` (the target comparison,
the first-crossing certificate, the read corner and the population identity).
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-! ### 13.13 -/

/-- 13.13 clause 1 ((1)–(3)); ORDER O27. Every part moving (gain, value, attention and acts).
Admission-and-adapter: experiment on the mind's own noise (StateExperiment: an admitted instance
whose noise amplitude reads its state, input and focus, C3, with its ground, world and
square-integrable start) and its run on the mind's own driver on every draw (`StateExperiment.own`).
Own conditions: none. Supplied step: none. Conclusion. (1) At every input u, mode q and state s, the
value coordinate (i,b,a) of the complete drift is c(r_i)η_bk_b(δ(a)), with the complete surprise
δ_b(a)=κ_b(u)+Σ_k(ċ_k−c_k/τ_a)v_kba (ċ the D4 presence rate, κ the delivery): each element learns at
its own rate η_b, and the credit is the content's own traced presence c(r_i). (2) The simultaneous
relation c(r_j)b^v_i−c(r_i)b^v_j=0 holds at every state; on the actual run of every draw z, for t ≥
0, v_iba(t)−v_iba(0)=∫_0^tc(r_i)η_bk_b(δ(a))ds+𝒩_iba(t), 𝒩 the run's own accumulated value
innovation (values are not reflected). (3) For a fixed content contrast ℓ,
Σ_kℓ_kb^v_k=η_b(Σ_kℓ_kc(r_k))k_b(δ(a)) at every state, and on the actual run the contrast changes by
η_b∫_0^t(ℓ^T𝒞)k_b(δ(a))ds+Σ_kℓ_k𝒩_kba(t). These are identities, not an explicit solution of the
complete mind. -/
@[clause "13.13" 1]
theorem result_13_13_clause_1 (E : StateExperiment Ω N n T Λ J) :
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i j : Fin N) (b : Fin n) (a : T)
        (ℓ : Fin N → ℝ),
      assembledDrift E.mind.drift u q s (.inr (.inr (.inl (i, b, a)))) =
          E.mind.presence (mindTrace s i) * E.mind.η b *
            E.mind.response (assembledResidual E.mind.drift u s a) b ∧
      assembledResidual E.mind.drift u s a b = E.mind.drift.reward u b +
          ∑ k, (assembledPresenceRate E.mind.drift s k -
            E.mind.presence (mindTrace s k) / E.mind.τ a) * mindValue s k b a ∧
      E.mind.presence (mindTrace s j) *
          assembledDrift E.mind.drift u q s (.inr (.inr (.inl (i, b, a)))) -
        E.mind.presence (mindTrace s i) *
          assembledDrift E.mind.drift u q s (.inr (.inr (.inl (j, b, a)))) = 0 ∧
      ∑ k, ℓ k * assembledDrift E.mind.drift u q s (.inr (.inr (.inl (k, b, a)))) =
        E.mind.η b * (∑ k, ℓ k * E.mind.presence (mindTrace s k)) *
          E.mind.response (assembledResidual E.mind.drift u s a) b) ∧
    ∀ (z : Ω) (t : ℝ), 0 ≤ t → ∀ (i : Fin N) (b : Fin n) (a : T) (ℓ : Fin N → ℝ),
      let G := E.own.data.toPhysicalNoiseData.globalData z
      mindValue (G.state t) i b a - mindValue (G.state 0) i b a =
          (∫ s in (0:ℝ)..t, E.mind.presence (mindTrace (G.state s) i) * E.mind.η b *
            E.mind.response (assembledResidual E.mind.drift (G.input s) (G.state s) a) b) +
          G.driver t.toNNReal (.inr (.inr (.inl (i, b, a)))) ∧
      ∑ k, ℓ k * mindValue (G.state t) k b a - ∑ k, ℓ k * mindValue (G.state 0) k b a =
          (∫ s in (0:ℝ)..t, E.mind.η b *
            (∑ k, ℓ k * E.mind.presence (mindTrace (G.state s) k)) *
              E.mind.response (assembledResidual E.mind.drift (G.input s) (G.state s) a) b) +
          ∑ k, ℓ k * G.driver t.toNNReal (.inr (.inr (.inl (k, b, a)))) :=
  ⟨fun u q s i j b a ℓ ↦ ⟨valueDrift_eq E.mind.drift u q s i b a, rfl,
      valueDrift_ratio E.mind.drift u q s i j b a, valueDrift_contrast E.mind.drift u q s ℓ b a⟩,
    fun _ t ht i b a ℓ ↦ ⟨actual_value_accounting _ t ht i b a,
      actual_contrast_accounting _ t ht ℓ b a⟩⟩

/-- 13.13 clause 3 ((5) and the response-null contrasts); ORDER O27. Every part moving.
Admission-and-adapter: experiment on the mind's own noise (as clause 1) and its run on the mind's
own driver on every draw. Own conditions: a content i, horizon a and an element contrast ℓ. Supplied
step: none. Conclusion. (i) If Σ_bℓ_bη_bk_b(z)=0 for every z (ℓ ⊥ 𝒰=span{Υk(z)}), the contrast
Σ_bℓ_bv_iba has zero drift at every input, mode and state, and on the actual run of every draw it
moves exactly by its own innovations: Σ_bℓ_bv_iba(t)−Σ_bℓ_bv_iba(0)=Σ_bℓ_b𝒩_iba(t). In particular,
for two elements b₊≠b₋ with k_{b₊}=k_{b₋} (both learning, the response nonzero), the contrast
Z_i=v_{ib₊}/η_{b₊}−v_{ib₋}/η_{b₋} has no drift at any state and
Z_i(t)−Z_i(0)=𝒩_{ib₊}(t)/η_{b₊}−𝒩_{ib₋}(t)/η_{b₋} on the actual run, while both relation writers,
attention and actions continue. (ii) With a nontrivial presence function (some r ≥ 0 with c(r)≠0), a
contrast whose drift vanishes at every input, mode and state satisfies Σ_bℓ_bη_bk_b(z)=0 for every
z. The variance and settlement half of (5) is clause 4. -/
@[clause "13.13" 3]
theorem result_13_13_clause_3 (E : StateExperiment Ω N n T Λ J) :
    (∀ (i : Fin N) (a : T) (ℓ : Fin n → ℝ),
      (∀ z, ∑ b, ℓ b * E.mind.η b * E.mind.response z b = 0) →
      (∀ u q s, ∑ b, ℓ b * assembledDrift E.mind.drift u q s (.inr (.inr (.inl (i, b, a)))) = 0) ∧
      ∀ (z : Ω) (t : ℝ), 0 ≤ t →
        let G := E.own.data.toPhysicalNoiseData.globalData z
        ∑ b, ℓ b * mindValue (G.state t) i b a - ∑ b, ℓ b * mindValue (G.state 0) i b a =
          ∑ b, ℓ b * G.driver t.toNNReal (.inr (.inr (.inl (i, b, a))))) ∧
    (∀ (bp bm : Fin n), (∀ z, E.mind.response z bp = E.mind.response z bm) →
      ∀ (i : Fin N) (a : T),
      (∀ u q s, assembledDrift E.mind.drift u q s (.inr (.inr (.inl (i, bp, a)))) / E.mind.η bp -
        assembledDrift E.mind.drift u q s (.inr (.inr (.inl (i, bm, a)))) / E.mind.η bm = 0) ∧
      ∀ (z : Ω) (t : ℝ), 0 ≤ t →
        let G := E.own.data.toPhysicalNoiseData.globalData z
        (mindValue (G.state t) i bp a / E.mind.η bp - mindValue (G.state t) i bm a / E.mind.η bm) -
          (mindValue (G.state 0) i bp a / E.mind.η bp -
            mindValue (G.state 0) i bm a / E.mind.η bm) =
        G.driver t.toNNReal (.inr (.inr (.inl (i, bp, a)))) / E.mind.η bp -
          G.driver t.toNNReal (.inr (.inr (.inl (i, bm, a)))) / E.mind.η bm) ∧
    ((∃ r, 0 ≤ r ∧ E.mind.presence r ≠ 0) → ∀ (i : Fin N) (a : T) (ℓ : Fin n → ℝ),
      (∀ u q s, ∑ b, ℓ b * assembledDrift E.mind.drift u q s (.inr (.inr (.inl (i, b, a)))) = 0) →
      ∀ z, ∑ b, ℓ b * E.mind.η b * E.mind.response z b = 0) := by
  refine ⟨fun i a ℓ hnull ↦ ⟨fun u q s ↦ ?_, fun z t ht ↦
      actual_null_contrast _ t ht i a ℓ hnull⟩, fun bp bm hk i a ↦ ⟨fun u q s ↦ ?_,
      fun z t ht ↦ actual_swap_contrast _ t ht i a bp bm (E.admission.learning_positive bp).ne'
        (E.admission.learning_positive bm).ne' hk⟩,
    fun hc i a ℓ h ↦ nullContrast_converse E.admission i a ℓ hc h⟩
  · rw [elementContrast_drift]
    change _ * ∑ b, ℓ b * E.mind.η b * E.mind.response _ b = 0
    rw [hnull, mul_zero]
  · rw [valueDrift_eq, valueDrift_eq]
    change E.mind.presence _ * E.mind.η bp * E.mind.response _ bp / E.mind.η bp -
      E.mind.presence _ * E.mind.η bm * E.mind.response _ bm / E.mind.η bm = 0
    rw [hk]
    have hp := (E.admission.learning_positive bp).ne'
    have hm := (E.admission.learning_positive bm).ne'
    field_simp
    ring

/-- 13.13 clause 5 ((6)–(8)); ORDER O27. Every part moving. Admission: an admitted instance I
(positive gain, positive value rates, 0<β<1, a positive horizon). Own conditions: an input u, mode q
and state s. Supplied step: none; noise-free, a reference balance, not a selected or attracting one.
Conclusion. (6) The complete drift of I–III and D4 vanishes at s exactly when x_i=𝒯_i, every trace
equals its activity, every structural bracket (1−β)c_j(e_i−Σ_ℓW_iℓx_ℓ)+βx_i(c_j−W_ij) vanishes, and
c(r_i)k(κ(u)−Π(a)/τ_a)=0 for every content and horizon (gain M>0 cancels). (7) For an active
receiver (x_i>0, s physical) the brackets vanish exactly at the one row
W_ij=c_j[βx_i+(1−β)e_i]/[βx_i+(1−β)Σ_ℓc_ℓx_ℓ]; for an inactive one exactly when every presence is
zero or its prediction equals its drive. At a state with no presence rate and positive presence
c(r_i)>0, the surprise is κ(u)−Π/τ, the value condition is k(κ−Π/τ)=0, and when k vanishes only at
zero it is Π=τκ: it does not choose an individual bank. (8) The first variation: along a
differentiable one-parameter family of presence C, rate η and surprise δ, with k differentiable at
δ, the writer C·η·k_b(δ) has derivative ΔC·ηk_b+CΔηk_b+Cη(J_k(δ)Δδ)_b; and the surprise
K+Σ_j(Ċ_j−C_j/τ)v_j has derivative ΔK+Σ_j{(ΔĊ_j−ΔC_j/τ)v_j+(Ċ_j−C_j/τ)Δv_j}+ΠΔτ/τ², Π=Σ_jC_jv_j. -/
@[clause "13.13" 5]
theorem result_13_13_clause_5 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I) :
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ),
      assembledDrift I.drift u q s = 0 ↔
        (∀ i, mindActivity s i = normalizedTarget I.activity.σ I.activity.g
          (assembledInputs I.drift u q s) i) ∧
        (∀ i l, mindTrace s i l = mindActivity s i) ∧
        (∀ i j, structuralBracket I.drift u q s i j = 0) ∧
        (∀ i b a, I.presence (mindTrace s i) * I.response (fun b' ↦ I.drift.reward u b' -
          ∑ j, I.presence (mindTrace s j) / I.τ a * mindValue s j b' a) b = 0)) ∧
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ), PhysicalMindState s → ∀ i,
      0 < mindActivity s i → ((∀ j, structuralBracket I.drift u q s i j = 0) ↔
        ∀ j, mindRelation s i j = ((1 - I.β) * I.drive (u i) (q i) (mindValue s i) +
          I.β * mindActivity s i) / (I.β * mindActivity s i + (1 - I.β) * presenceLoad I.drift s) *
            I.presence (mindTrace s j))) ∧
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N), mindActivity s i = 0 →
      ((∀ j, structuralBracket I.drift u q s i j = 0) ↔
        (∀ j, I.presence (mindTrace s j) = 0) ∨
          ∑ l, mindRelation s i l * mindActivity s l = I.drive (u i) (q i) (mindValue s i))) ∧
    (∀ (u : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (a : T) (i : Fin N),
      (∀ j, assembledPresenceRate I.drift s j = 0) → 0 < I.presence (mindTrace s i) →
      assembledResidual I.drift u s a =
        (fun b ↦ I.drift.reward u b - (∑ j, I.presence (mindTrace s j) * mindValue s j b a) /
          I.τ a) ∧
      ((∀ b, I.presence (mindTrace s i) * I.response (assembledResidual I.drift u s a) b = 0) ↔
        I.response (assembledResidual I.drift u s a) = 0) ∧
      ((∀ z, I.response z = 0 → z = 0) → (∀ y, y = 0 → I.response y = 0) →
        ((∀ b, I.presence (mindTrace s i) * I.response (assembledResidual I.drift u s a) b = 0) ↔
          ∀ b, (∑ j, I.presence (mindTrace s j) * mindValue s j b a) =
            I.τ a * I.drift.reward u b))) ∧
    (∀ {C η : ℝ → ℝ} {δ : ℝ → Fin n → ℝ} {p C' η' : ℝ} {δ' : Fin n → ℝ}
        {Dk : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} (b : Fin n),
      HasDerivAt C C' p → HasDerivAt η η' p → HasDerivAt δ δ' p →
      HasFDerivAt I.response Dk (δ p) →
      HasDerivAt (fun p ↦ C p * η p * I.response (δ p) b)
        (C' * η p * I.response (δ p) b + C p * η' * I.response (δ p) b + C p * η p * Dk δ' b) p) ∧
    (∀ {K τ : ℝ → ℝ} {Cp Dp vp : Fin N → ℝ → ℝ} {p K' τ' : ℝ} {C' D' v' : Fin N → ℝ},
      τ p ≠ 0 → HasDerivAt K K' p → HasDerivAt τ τ' p → (∀ j, HasDerivAt (Cp j) (C' j) p) →
      (∀ j, HasDerivAt (Dp j) (D' j) p) → (∀ j, HasDerivAt (vp j) (v' j) p) →
      HasDerivAt (fun p ↦ K p + ∑ j, (Dp j p - Cp j p / τ p) * vp j p)
        (K' + ∑ j, ((D' j - C' j / τ p) * vp j p + (Dp j p - Cp j p / τ p) * v' j) +
          (∑ j, Cp j p * vp j p) * τ' / τ p ^ 2) p) := by
  refine ⟨fun u q s ↦ drift_zero_iff A u q s, fun u q s hs i hx ↦ ?_,
    fun u q s i hx ↦ inactive_row_balance I.drift u q s i A.binding_lt_one hx,
    fun u s a i hrate hpos ↦ settled_value_condition I.drift u s a hrate
      (A.horizon_positive a).ne' i hpos,
    fun b hC hη hδ hk ↦ valueWriter_variation b hC hη hδ hk,
    fun hτ hK hτd hC hD hv ↦ surprise_variation hτ hK hτd hC hD hv⟩
  have hL : 0 ≤ presenceLoad I.drift s :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (A.presence_nonnegative _ (fun l ↦ hs.2 j l)) (hs.1 j)
  exact active_row_balance I.drift u q s i A.binding_positive A.binding_lt_one hx hL

/-- 13.13 clause 6 ((9)–(11)); ORDER O27. Value moving; presences, attention and acts held in the
named comparison: its presences are held at a fixed pattern F (`held`, with no presence rate,
`held_rate`), its input a declared schedule, the identity response (`identity_response`),
innovations removed. Admission: an admitted instance I (positive rates and horizon). Own conditions:
a value comparison C of I at horizon a (its bank solves III exactly along the prescribed path), an
element b, a time t ≥ 0, Ω=ΣF_j²≠0 and an integrable delivery schedule K=κ_b(u(·)). Supplied step:
none; noise-free, a named comparison, not the native mind's mean. Conclusion. (9) Every coordinate
moves along F: v_ib(t)=v_ib(0)+(F_i/Ω)[Π_b(t)−Π_b(0)], and
Π_b(t)=e^{−γt}Π_b(0)+η_bΩ∫_0^te^{−γ(t−w)}K(w)dw, γ=η_bΩ/τ. (10) With constant delivery K₀ from a
zero bank, v_ib(t)=τF_iK₀(1−e^{−γt})/Ω (acquisition); with no delivery,
v_ib(t)=v_ib(0)−F_iΠ_b(0)(1−e^{−γt})/Ω (omission). (11) Overshadowing: for cue presence P>0,
companion Q>0 and c=η_bH/τ>0, the compound/alone acquisition ratio
P²/(P²+Q²)·(1−e^{−c(P²+Q²)})/(1−e^{−cP²}) lies strictly between P²/(P²+Q²) and 1, and the limiting
own bank τKP/(P²+Q²) has derivative τK(Q²−P²)/(P²+Q²)² in P. -/
@[clause "13.13" 6]
theorem result_13_13_clause_6 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I) {a : T}
    (C : ValueComparison I a) (identity_response : ∀ z, I.response z = z) (F : Fin N → ℝ)
    (b : Fin n) {t : ℝ} (ht : 0 ≤ t)
    (held : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path w) j) = F j)
    (held_rate : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C.path w) j = 0)
    (hΩ : ∑ j, F j ^ 2 ≠ 0)
    (hK : IntervalIntegrable (fun w ↦ I.drift.reward (C.input w) b) volume 0 t) :
    let Ω := ∑ j, F j ^ 2
    let γ := I.η b * Ω / I.τ a
    ((∀ i, mindValue (C.path t) i b a =
        mindValue (C.path 0) i b a + F i / Ω * (C.forecast F b t - C.forecast F b 0)) ∧
      C.forecast F b t = Real.exp (-γ * t) * C.forecast F b 0 +
        I.η b * Ω * ∫ w in (0:ℝ)..t, Real.exp (-γ * (t - w)) * I.drift.reward (C.input w) b) ∧
    (∀ K0, (∀ w ∈ Icc 0 t, I.drift.reward (C.input w) b = K0) →
      (∀ j, mindValue (C.path 0) j b a = 0) →
      ∀ i, mindValue (C.path t) i b a = I.τ a * F i * K0 / Ω * (1 - Real.exp (-γ * t))) ∧
    ((∀ w ∈ Icc 0 t, I.drift.reward (C.input w) b = 0) → ∀ i,
      mindValue (C.path t) i b a = mindValue (C.path 0) i b a -
        F i * C.forecast F b 0 / Ω * (1 - Real.exp (-γ * t))) ∧
    (∀ {P Q c : ℝ}, 0 < P → 0 < Q → 0 < c →
      P ^ 2 / (P ^ 2 + Q ^ 2) <
          P ^ 2 / (P ^ 2 + Q ^ 2) * ((1 - Real.exp (-c * (P ^ 2 + Q ^ 2))) /
            (1 - Real.exp (-c * P ^ 2))) ∧
        P ^ 2 / (P ^ 2 + Q ^ 2) * ((1 - Real.exp (-c * (P ^ 2 + Q ^ 2))) /
            (1 - Real.exp (-c * P ^ 2))) < 1) ∧
    (∀ (τ K Q P : ℝ), 0 < Q → HasDerivAt (fun P ↦ τ * K * P / (P ^ 2 + Q ^ 2))
      (τ * K * (Q ^ 2 - P ^ 2) / (P ^ 2 + Q ^ 2) ^ 2) P) := by
  intro Ω γ
  have h9 := C.held identity_response F b ht held held_rate hΩ hK
  have hΩpos : 0 < Ω := lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Ne.symm hΩ)
  have hη := A.learning_positive b
  have hτ := A.horizon_positive a
  have hγ : γ ≠ 0 := by positivity
  refine ⟨h9, fun K0 hK0 hz i ↦ ?_, fun h0 i ↦ ?_, fun hP hQ hc ↦ overshadow_ratio hP hQ hc,
    fun τ K Q P hQ ↦ limiting_bank_deriv τ K Q P hQ⟩
  · have hP0 : C.forecast F b 0 = 0 := by simp [ValueComparison.forecast, hz]
    rw [h9.1 i, hz i, h9.2, hP0, intervalIntegral.integral_congr (g := fun w ↦
      Real.exp (-γ * (t - w)) * K0) (fun w hw ↦ by
        rw [uIcc_of_le ht] at hw; rw [hK0 w hw]),
      intervalIntegral.integral_mul_const, integral_exp_decay hγ]
    simp only [γ, Ω] at *
    field_simp
    ring
  · rw [h9.1 i, h9.2, intervalIntegral.integral_congr (g := fun _ ↦ (0:ℝ)) (fun w hw ↦ by
      rw [uIcc_of_le ht] at hw; simp only [h0 w hw, mul_zero])]
    simp only [intervalIntegral.integral_zero, mul_zero, add_zero]
    ring

/-- 13.13 clause 7 ((12)–(13)); ORDER O27. Value moving; presences, attention and acts held in the
named delay comparison: its credited activities are quiet after time zero so its presences fade as
Fe^{−λw} (`fading`) with the D4 rates −λFe^{−λw} (`fading_rate`), one trace rate λ>0, the identity
response (`identity_response`), innovations removed, a zero entering bank (`zero_bank`), and a
rectangular delivery K₀ on (d,d+L] and zero elsewhere in (0,t] (`rectangular`). Admission: an
admitted instance I. Own conditions: the comparison C of I at horizon a, an element b, 0≤d, L≥0,
d+L≤t, Ω=ΣF_j²≠0. Supplied step: none; noise-free, the named comparison only. Conclusion, with
χ=η_b(λ+1/τ)Ω/(2λ) and g(s)=e^{−λs−χe^{−2λs}}: (12) at every read time t ≥ d+L,
v_ib(t)=η_bF_iK₀e^{χe^{−2λt}}∫_d^{d+L}g, the correction after the delivery included, the positive
multiplier e^{χe^{−2λt}} independent of the delay; for χ>0,
∫_d^{d+L}g=√π/(2λ√χ)[erf(√χe^{−λd})−erf(√χe^{−λ(d+L)})], erf(x)=(2/√π)∫_0^xe^{−y²}dy. (13) The delay
derivative of ∫_d^{d+L}g is g(d+L)−g(d); if 2χe^{−2λd}<1 it is negative and if 2χe^{−2λ(d+L)}>1 it
is positive (L>0); and e^{−χe^{−2λd}}·e^{−λd}(1−e^{−λL})/λ ≤ ∫_d^{d+L}g ≤ e^{−λd}(1−e^{−λL})/λ, the
fading-credit exponential being the weak-correction corner with relative deficit at most
1−e^{−χe^{−2λd}}. -/
@[clause "13.13" 7]
theorem result_13_13_clause_7 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I) {a : T}
    (C : ValueComparison I a) (identity_response : ∀ z, I.response z = z) (F : Fin N → ℝ)
    (b : Fin n) {lam t d L K0 : ℝ} (hlam : 0 < lam) (hd : 0 ≤ d) (hL : 0 ≤ L) (hdt : d + L ≤ t)
    (fading : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path w) j) = F j * Real.exp (-lam * w))
    (fading_rate : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C.path w) j =
      F j * (-lam * Real.exp (-lam * w)))
    (hΩ : ∑ j, F j ^ 2 ≠ 0) (zero_bank : ∀ j, mindValue (C.path 0) j b a = 0)
    (rectangular : ∀ w ∈ Ioc 0 t,
      I.drift.reward (C.input w) b = (Ioc d (d + L)).indicator (fun _ ↦ K0) w) :
    let χ := I.η b * (lam + 1 / I.τ a) * (∑ j, F j ^ 2) / (2 * lam)
    (∀ i, mindValue (C.path t) i b a = I.η b * F i * K0 * Real.exp (χ * Real.exp (-2 * lam * t)) *
      ∫ s in d..d + L, delayKernel lam χ s) ∧
    (0 < χ → ∫ s in d..d + L, delayKernel lam χ s = Real.sqrt Real.pi / (2 * lam * Real.sqrt χ) *
      (gaussErf (Real.sqrt χ * Real.exp (-lam * d)) -
        gaussErf (Real.sqrt χ * Real.exp (-lam * (d + L))))) ∧
    (∀ d', HasDerivAt (fun d ↦ ∫ s in d..d + L, delayKernel lam χ s)
      (delayKernel lam χ (d' + L) - delayKernel lam χ d') d') ∧
    (0 < L → (2 * χ * Real.exp (-2 * lam * d) < 1 →
        delayKernel lam χ (d + L) - delayKernel lam χ d < 0) ∧
      (1 < 2 * χ * Real.exp (-2 * lam * (d + L)) →
        0 < delayKernel lam χ (d + L) - delayKernel lam χ d)) ∧
    (Real.exp (-χ * Real.exp (-2 * lam * d)) *
          (Real.exp (-lam * d) * (1 - Real.exp (-lam * L)) / lam) ≤
        ∫ s in d..d + L, delayKernel lam χ s ∧
      ∫ s in d..d + L, delayKernel lam χ s ≤
        Real.exp (-lam * d) * (1 - Real.exp (-lam * L)) / lam) := by
  intro χ
  have ht : 0 ≤ t := by linarith
  have hχ0 : 0 ≤ χ := by
    have := A.learning_positive b
    have := A.horizon_positive a
    have : 0 ≤ ∑ j, F j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    simp only [χ]; positivity
  have hKi : IntervalIntegrable (fun w ↦ I.drift.reward (C.input w) b) volume 0 t := by
    refine ⟨?_, by rw [Ioc_eq_empty (not_lt.mpr ht)]; exact integrableOn_empty⟩
    have hind : IntegrableOn ((Ioc d (d + L)).indicator (fun _ ↦ K0)) (Ioc 0 t) volume :=
      (integrableOn_const (by simp)).indicator measurableSet_Ioc
    exact hind.congr_fun (fun w hw ↦ (rectangular w hw).symm) measurableSet_Ioc
  refine ⟨fun i ↦ ?_, fun hχ ↦ delay_integral_erf hlam hχ,
    fun d' ↦ delay_integral_hasDerivAt lam χ L d', fun hL0 ↦ delay_sign hlam hL0,
    delay_bounds hlam hχ0 hL⟩
  rw [C.fading identity_response F b hlam ht fading fading_rate hΩ zero_bank hKi i]
  have hk : Continuous (delayKernel lam χ) := by unfold delayKernel; fun_prop
  have := integral_rectangular (f := delayKernel lam χ) hk hd hL hdt rectangular
  change _ * _ * _ * ∫ w in (0:ℝ)..t, delayKernel lam χ w * I.drift.reward (C.input w) b = _
  rw [this]
  ring

/-- 13.13 clause 8 ((14)–(16)); ORDER O27. Every part moving for (14)–(15); value moving with
presence, attention and acts held in (16)'s one-presence omission comparison. Admission: an admitted
instance I. Own conditions: a nonzero linear read ℓ of the value elements. Supplied step: none;
noise-free. Conclusion. (14) The read's value drift at a given presence, Σ_bℓ_bη_bk_b(z), factors
through the projected surprise ℓ^Tz (∃k̃ with Σ_bℓ_bη_bk_b(z)=k̃(ℓ^Tz) for every z) exactly when it
is constant on every fibre of the projection. (15) With the identity response this holds exactly
when every element rate in the read's support coincides: ℓ_bη_b=η_ℓℓ_b for one η_ℓ. (16) In the
one-presence comparison of content i (presence P≠0 on i alone, no presence rate, the identity
response, no delivery to elements b₊,b₋), equal-net entering banks (L,L) on (b₊,b₋) keep the net
read v_{ib₊}−v_{ib₋}=L(e^{−η_{b₊}P²t/τ}−e^{−η_{b₋}P²t/τ}), nonzero when η_{b₊}≠η_{b₋}, L≠0, t>0,
while the bank (0,0) keeps net 0; and the bank L is acquired from zero over H₀>0 by the constant
delivery K_b=LP/[τ(1−e^{−η_bP²H₀/τ})]. -/
@[clause "13.13" 8]
theorem result_13_13_clause_8 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I) :
    (∀ ℓ : Fin n → ℝ, ℓ ≠ 0 →
      ((∃ kt : ℝ → ℝ, ∀ z, ∑ b, ℓ b * I.η b * I.response z b = kt (∑ b, ℓ b * z b)) ↔
        ∀ z z', ∑ b, ℓ b * z b = ∑ b, ℓ b * z' b →
          ∑ b, ℓ b * I.η b * I.response z b = ∑ b, ℓ b * I.η b * I.response z' b)) ∧
    ((∀ z, I.response z = z) → ∀ ℓ : Fin n → ℝ, ℓ ≠ 0 →
      ((∃ kt : ℝ → ℝ, ∀ z : Fin n → ℝ, ∑ b, ℓ b * I.η b * z b = kt (∑ b, ℓ b * z b)) ↔
        ∃ ηl : ℝ, ∀ b, ℓ b * I.η b = ηl * ℓ b)) ∧
    (∀ (a : T) (C : ValueComparison I a), (∀ z, I.response z = z) → ∀ (i : Fin N) (P : ℝ)
      (b : Fin n) (t : ℝ), 0 ≤ t → P ≠ 0 →
      (∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path w) j) = if j = i then P else 0) →
      (∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C.path w) j = 0) →
      ((∀ w ∈ Icc 0 t, I.drift.reward (C.input w) b = 0) →
        mindValue (C.path t) i b a =
          mindValue (C.path 0) i b a * Real.exp (-(I.η b * P ^ 2 / I.τ a) * t)) ∧
      (∀ K0, (∀ w ∈ Icc 0 t, I.drift.reward (C.input w) b = K0) →
        (∀ j, mindValue (C.path 0) j b a = 0) →
        mindValue (C.path t) i b a =
          I.τ a * K0 / P * (1 - Real.exp (-(I.η b * P ^ 2 / I.τ a) * t)))) ∧
    (∀ L P τ ηp ηm t : ℝ, L ≠ 0 → P ≠ 0 → 0 < τ → 0 < ηp → 0 < ηm → ηp ≠ ηm → 0 < t →
      L * Real.exp (-(ηp * P ^ 2 / τ) * t) - L * Real.exp (-(ηm * P ^ 2 / τ) * t) ≠ 0) := by
  refine ⟨fun ℓ hℓ ↦ closure_iff_fibres ℓ hℓ _, fun hk ℓ hℓ ↦ identity_closure_iff ℓ I.η hℓ,
    fun a C hk i P b t ht hP hpres hrate ↦ ?_, fun L P τ ηp ηm t hL hP hτ hp hm hpm ht ↦ ?_⟩
  · have hΩ : ∑ j, (if j = i then P else 0) ^ 2 = P ^ 2 := by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]; simp
    have hΩ0 : ∑ j, (if j = i then P else 0) ^ 2 ≠ 0 := by rw [hΩ]; positivity
    have hη := A.learning_positive b
    have hτ := A.horizon_positive a
    have hP0 : ∀ v : Fin N → ℝ, ∑ j, (if j = i then P else 0) * v j = P * v i := fun v ↦ by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]; simp
    constructor
    · intro h0
      have hKi : IntervalIntegrable (fun w ↦ I.drift.reward (C.input w) b) volume 0 t :=
        (intervalIntegrable_const (c := (0:ℝ))).congr (fun w hw ↦ by
          rw [uIoc_of_le ht] at hw; rw [h0 w ⟨hw.1.le, hw.2⟩])
      obtain ⟨h1, h2⟩ := C.held hk (fun j ↦ if j = i then P else 0) b ht hpres hrate hΩ0 hKi
      rw [h1 i, h2, intervalIntegral.integral_congr (g := fun _ ↦ (0:ℝ)) (fun w hw ↦ by
        rw [uIcc_of_le ht] at hw; simp only [h0 w hw, mul_zero])]
      simp only [ValueComparison.forecast, hP0, hΩ, intervalIntegral.integral_zero, mul_zero,
        add_zero, ite_true]
      field_simp
      ring_nf
    · intro K0 hK0 hz
      have hKi : IntervalIntegrable (fun w ↦ I.drift.reward (C.input w) b) volume 0 t :=
        (intervalIntegrable_const (c := K0)).congr (fun w hw ↦ by
          rw [uIoc_of_le ht] at hw; rw [hK0 w ⟨hw.1.le, hw.2⟩])
      obtain ⟨h1, h2⟩ := C.held hk (fun j ↦ if j = i then P else 0) b ht hpres hrate hΩ0 hKi
      have hγ : I.η b * P ^ 2 / I.τ a ≠ 0 := by positivity
      have hP00 : C.forecast (fun j ↦ if j = i then P else 0) b 0 = 0 := by
        simp [ValueComparison.forecast, hz]
      rw [h1 i, hz i, h2, hP00, intervalIntegral.integral_congr (g := fun w ↦
        Real.exp (-((I.η b * ∑ j, (if j = i then P else 0) ^ 2) / I.τ a) * (t - w)) * K0)
        (fun w hw ↦ by rw [uIcc_of_le ht] at hw; rw [hK0 w hw]),
        intervalIntegral.integral_mul_const]
      simp only [hΩ]
      rw [integral_exp_decay hγ]
      simp only [ite_true]
      field_simp
      ring
  · intro h
    have h1 : Real.exp (-(ηp * P ^ 2 / τ) * t) = Real.exp (-(ηm * P ^ 2 / τ) * t) := by
      have := mul_left_cancel₀ hL (sub_eq_zero.mp h)
      exact this
    have h2 := Real.exp_injective h1
    have hP2 : 0 < P ^ 2 := by positivity
    have h3 : (ηp - ηm) * (P ^ 2 * t / τ) = 0 := by
      have : (ηp - ηm) * (P ^ 2 * t / τ) = -(ηm * P ^ 2 / τ) * t - -(ηp * P ^ 2 / τ) * t := by ring
      rw [this, h2, sub_self]
    have hpos : 0 < P ^ 2 * t / τ := by positivity
    have : ηp = ηm := by
      have := (mul_eq_zero.mp h3).resolve_right hpos.ne'
      linarith
    exact hpm this

/-- 13.13 clause 9 ((17)); ORDER O27. Every part moving. Admission-and-adapter: a learning
application on the mind's own noise (StateLearning: an admitted instance whose noise amplitude reads
its state, input and focus, its verified continuing reference of every draw, with every writer,
trace and native event, and its corridor control). Own conditions: a draw z, content i, element b,
horizon a and [t₀,t₁] ⊆ [0,H]. Supplied step: none; the reference (innovations removed). Conclusion.
(17) The reference value v_iba stays constant through [t₀,t₁] exactly when c(r_i)k_b(δ(a))=0 at
almost every time of (t₀,t₁): action selection is absent from the test. In the quiet-trace corner,
if c(r_i(s))=C₀e^{−λs} (C₀ ≥ 0, λ>0) and |k_b(δ(a))| ≤ D on [H₁,T₁] ⊆ [0,H], the remaining absolute
drift ∫_{H₁}^{T₁}|η_bc(r_i)k_b| is at most η_bDC₀e^{−λH₁}/λ, not zero. -/
@[clause "13.13" 9]
theorem result_13_13_clause_9 (C : StateLearning Ω N n T Λ J) :
    (∀ (z : Ω) (i : Fin N) (b : Fin n) (a : T) {t0 t1 : ℝ}, 0 ≤ t0 → t0 ≤ t1 →
      t1 ≤ C.horizon →
      ((∀ s ∈ Icc t0 t1, C.run.refValue z i b a s = C.run.refValue z i b a t0) ↔
        ∀ᵐ w, w ∈ Ioo t0 t1 → C.run.refPresence z i w *
          C.experiment.mind.response (fun b' ↦ C.run.refSurprise z a b' w) b = 0)) ∧
    (∀ (z : Ω) (i : Fin N) (b : Fin n) (a : T) {H1 T1 C0 lam D : ℝ}, 0 ≤ H1 → H1 ≤ T1 →
      T1 ≤ C.horizon → 0 < lam → 0 ≤ C0 →
      (∀ s ∈ Icc H1 T1, C.run.refPresence z i s = C0 * Real.exp (-lam * s)) →
      (∀ s ∈ Icc H1 T1,
        |C.experiment.mind.response (fun b' ↦ C.run.refSurprise z a b' s) b| ≤ D) →
      ∫ s in H1..T1, |C.run.refDrift z s (.inr (.inr (.inl (i, b, a))))| ≤
        C.experiment.mind.η b * D * C0 * Real.exp (-lam * H1) / lam) := by
  refine ⟨fun z i b a t0 t1 h0 h01 h1 ↦ reference_noWrite_iff C.run z i b a
    (C.experiment.admission.learning_positive b) h0 h01 h1, fun z i b a H1 T1 C0 lam D h0 h01 h1
    hlam hC0 hpres hD ↦ ?_⟩
  have hη := C.experiment.admission.learning_positive b
  have hint : IntervalIntegrable (fun s ↦ C.run.refDrift z s (.inr (.inr (.inl (i, b, a)))))
      volume H1 T1 := by
    let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (.inr (.inr (.inl (i, b, a))))
    have hall : IntervalIntegrable (fun s ↦ C.run.refDrift z s (.inr (.inr (.inl (i, b, a)))))
        volume 0 C.horizon :=
      ⟨proj.integrable_comp (C.run.reference z).integrable.1,
        proj.integrable_comp (C.run.reference z).integrable.2⟩
    exact hall.mono_set (by
      rw [uIcc_of_le h01, uIcc_of_le C.horizon.coe_nonneg]; exact Icc_subset_Icc h0 h1)
  have hbound : ∀ s ∈ Icc H1 T1, |C.run.refDrift z s (.inr (.inr (.inl (i, b, a))))| ≤
      C.experiment.mind.η b * D * C0 * Real.exp (-lam * s) := by
    intro s hs
    rw [learningRun_value_drift_response C.run z i b a s, hpres s hs]
    change |C0 * Real.exp (-lam * s) * C.experiment.mind.η b *
      C.experiment.mind.response _ b| ≤ _
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hC0, abs_of_pos (Real.exp_pos _),
      abs_of_pos hη]
    have := hD s hs
    have hpos : 0 ≤ C0 * Real.exp (-lam * s) * C.experiment.mind.η b := by positivity
    nlinarith
  have hexp : ∫ s in H1..T1, C.experiment.mind.η b * D * C0 * Real.exp (-lam * s) =
      C.experiment.mind.η b * D * C0 * (Real.exp (-lam * H1) - Real.exp (-lam * T1)) / lam := by
    have hder : ∀ x ∈ uIcc H1 T1, HasDerivAt
        (fun s ↦ -(C.experiment.mind.η b * D * C0 * Real.exp (-lam * s)) / lam)
        (C.experiment.mind.η b * D * C0 * Real.exp (-lam * x)) x := by
      intro x _
      have h0' : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) x := by
        simpa using (hasDerivAt_id x).const_mul (-lam)
      convert (((h0'.exp).const_mul (C.experiment.mind.η b * D * C0)).neg).div_const lam using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous (fun s : ℝ ↦ C.experiment.mind.η b * D * C0 *
        Real.exp (-lam * s))).intervalIntegrable _ _)]
    field_simp
    ring
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD H1 ⟨le_rfl, h01⟩)
  calc ∫ s in H1..T1, |C.run.refDrift z s (.inr (.inr (.inl (i, b, a))))| ≤
      ∫ s in H1..T1, C.experiment.mind.η b * D * C0 * Real.exp (-lam * s) :=
        intervalIntegral.integral_mono_on h01 hint.abs ((by fun_prop : Continuous
          (fun s : ℝ ↦ C.experiment.mind.η b * D * C0 * Real.exp (-lam * s))).intervalIntegrable
            _ _)
          hbound
    _ ≤ C.experiment.mind.η b * D * C0 * Real.exp (-lam * H1) / lam := by
      rw [hexp]
      have : 0 ≤ C.experiment.mind.η b * D * C0 * Real.exp (-lam * T1) := by positivity
      apply div_le_div_of_nonneg_right _ hlam.le
      nlinarith

/-- 13.13 clause 11 ((19)–(20)); ORDER O27. Every part moving for (19); value moving with presence,
attention and acts held in (20)'s rising-presence comparison. Admission-and-adapter (19): a learning
application on the mind's own noise, its verified continuing reference of every draw. Admission
(20): an admitted instance I. Own conditions: (19) a draw z, content i, element b, horizon a,
[t₀,t₁] ⊆ [0,H] with no primary delivery on any element there; (20) a value comparison C of I at
horizon a whose presences are Fe^{χw} with D4 rates χFe^{χw} (`rising`, `rising_rate`), the identity
response (`identity_response`), no delivery to b, Ω=ΣF_j²≠0, t ≥ 0. Supplied step: none; noise-free.
Conclusion. (19) The recipient's exact acquired drift without primary delivery:
v_iba(t₁)−v_iba(t₀)=∫_{t₀}^{t₁}c(r_i)η_bk_b(Σ_j(ċ_j−c_j/τ_a)v_j(a))ds, every donor learning. (20)
v_ib(t)=v_ib(0)+(F_i/Ω)[exp{η_bΩ(χ−1/τ)J_χ(t)}−1]F^Tv_b(0), J_χ(t)=∫_0^te^{2χw}dw; if only a donor z
holds the value V entering (F^Tv_b(0)=F_zV), the recipient's increment is
F_iF_zV[exp{η_bΩ(χ−1/τ)J_χ(t)}−1]/Ω, and for F_iF_zV>0, t>0 it is positive, zero or negative exactly
as χ is above, at or below 1/τ. -/
@[clause "13.13" 11]
theorem result_13_13_clause_11 (S : StateLearning Ω N n T Λ J) :
    (∀ (z : Ω) (i : Fin N) (b : Fin n) (a : T) {t0 t1 : ℝ}, 0 ≤ t0 → t0 ≤ t1 →
      t1 ≤ S.horizon → (∀ s ∈ Icc t0 t1, ∀ b',
        S.experiment.mind.drift.reward ((S.run.reference z).input s) b' = 0) →
      S.run.refValue z i b a t1 - S.run.refValue z i b a t0 =
        ∫ s in t0..t1, S.run.refPresence z i s * S.experiment.mind.η b *
          S.experiment.mind.response (fun b' ↦ ∑ j,
            (assembledPresenceRate S.experiment.mind.drift (S.run.refState z s) j -
              S.run.refPresence z j s / S.experiment.mind.τ a) * S.run.refValue z j b' a s) b) ∧
    (∀ (a : T) (C : ValueComparison S.experiment.mind a),
      (∀ z, S.experiment.mind.response z = z) → ∀ (F : Fin N → ℝ) (b : Fin n) (χ t : ℝ), 0 ≤ t →
      (∀ w ∈ Icc 0 t, ∀ j, S.experiment.mind.presence (mindTrace (C.path w) j) =
        F j * Real.exp (χ * w)) →
      (∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate S.experiment.mind.drift (C.path w) j =
        F j * (χ * Real.exp (χ * w))) →
      ∑ j, F j ^ 2 ≠ 0 → (∀ w ∈ Icc 0 t, S.experiment.mind.drift.reward (C.input w) b = 0) →
      let G := Real.exp (S.experiment.mind.η b * (∑ j, F j ^ 2) * (χ - 1 / S.experiment.mind.τ a) *
        ∫ w in (0:ℝ)..t, Real.exp (2 * χ * w))
      (∀ i, mindValue (C.path t) i b a = mindValue (C.path 0) i b a + F i / (∑ j, F j ^ 2) *
        (G - 1) * C.forecast F b 0) ∧
      (∀ (i zd : Fin N) (V : ℝ), C.forecast F b 0 = F zd * V → 0 < t → 0 < F i * F zd * V →
        let inc := mindValue (C.path t) i b a - mindValue (C.path 0) i b a
        inc = F i * F zd * V * (G - 1) / (∑ j, F j ^ 2) ∧
        (1 / S.experiment.mind.τ a < χ → 0 < inc) ∧ (χ = 1 / S.experiment.mind.τ a → inc = 0) ∧
        (χ < 1 / S.experiment.mind.τ a → inc < 0))) := by
  refine ⟨fun z i b a t0 t1 h0 h01 h1 hK ↦ ?_, fun a C hk F b χ t ht hC hD hΩ hK ↦ ?_⟩
  · rw [learningRun_value_change S.run z i b a h0 h01 h1]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le h01] at hs
    rw [learningRun_value_drift_response S.run z i b a s]
    have hfun : (fun b' ↦ S.run.refSurprise z a b' s) = fun b' ↦ ∑ j,
        (assembledPresenceRate S.experiment.mind.drift (S.run.refState z s) j -
          S.run.refPresence z j s / S.experiment.mind.τ a) * S.run.refValue z j b' a s := by
      funext b'
      simp only [LearningRun.refSurprise, assembledResidual]
      change S.experiment.mind.drift.reward ((S.run.reference z).input s) b' + _ = _
      rw [hK s hs b', zero_add]
      rfl
    rw [hfun]
    rfl
  · intro G
    have h1 := C.rising hk F b ht hC hD hΩ hK
    dsimp only at h1
    refine ⟨h1, fun i zd V hP0 ht0 hpos ↦ ?_⟩
    intro inc
    have hΩpos : 0 < ∑ j, F j ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Ne.symm hΩ)
    have hinc : inc = F i * F zd * V * (G - 1) / (∑ j, F j ^ 2) := by
      simp only [inc, G]
      rw [h1 i, hP0]
      ring
    have hη := S.experiment.admission.learning_positive b
    have hJ : 0 < ∫ w in (0:ℝ)..t, Real.exp (2 * χ * w) :=
      intervalIntegral.intervalIntegral_pos_of_pos_on
        ((by fun_prop : Continuous (fun w : ℝ ↦ Real.exp (2 * χ * w))).intervalIntegrable _ _)
        (fun w _ ↦ Real.exp_pos _) ht0
    have hsign : ∀ e : ℝ, (0 < e → 1 < Real.exp e) ∧ (e = 0 → Real.exp e = 1) ∧
        (e < 0 → Real.exp e < 1) := fun e ↦
      ⟨fun h ↦ by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr h,
        fun h ↦ by rw [h, Real.exp_zero],
        fun h ↦ by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr h⟩
    refine ⟨hinc, fun hχ ↦ ?_, fun hχ ↦ ?_, fun hχ ↦ ?_⟩
    · have : 1 < G := (hsign _).1 (by
        have : 0 < χ - 1 / S.experiment.mind.τ a := by linarith
        positivity)
      rw [hinc]; apply div_pos _ hΩpos; nlinarith
    · have : G = 1 := (hsign _).2.1 (by rw [hχ, sub_self]; ring)
      rw [hinc, this]; ring
    · have : G < 1 := (hsign _).2.2 (by
        have h1 : χ - 1 / S.experiment.mind.τ a < 0 := by linarith
        have h2 : 0 < S.experiment.mind.η b * (∑ j, F j ^ 2) := by positivity
        nlinarith [mul_pos h2 hJ])
      rw [hinc]; apply div_neg_of_neg_of_pos _ hΩpos; nlinarith

/-- 13.13 clause 12 (the all-element criterion); ORDER O27. Value moving; presences, attention and
acts held in the fixed-presence comparison (`held`, `held_rate`), the identity response
(`identity_response`), innovations removed, a zero entering bank (`zero_bank`). Admission: an
admitted instance I. Own conditions: the comparison C of I at horizon a, an element b, t ≥ 0,
Ω=ΣF_j²≠0, a content i of presence F_i>0, and a nonnegative integrable delivery K=κ_b(u(·)) on
[0,t]. Supplied step: none; noise-free. Conclusion: content i acquires a positive coordinate b,
v_ib(t)>0, exactly when 0<∫_0^tK, that is, exactly when t>0 and the delivery is positive on a set of
positive measure in (0,t]: the exponential kernel is strictly positive. The margins (21) for the
noisy mind are `result_13_13_clause_12_native`. -/
@[clause "13.13" 12]
theorem result_13_13_clause_12 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I) {a : T}
    (C : ValueComparison I a) (identity_response : ∀ z, I.response z = z) (F : Fin N → ℝ)
    (b : Fin n) {t : ℝ} (ht : 0 ≤ t)
    (held : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path w) j) = F j)
    (held_rate : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C.path w) j = 0)
    (hΩ : ∑ j, F j ^ 2 ≠ 0) (zero_bank : ∀ j, mindValue (C.path 0) j b a = 0)
    (hK : IntervalIntegrable (fun w ↦ I.drift.reward (C.input w) b) volume 0 t)
    (hK0 : ∀ w ∈ Icc 0 t, 0 ≤ I.drift.reward (C.input w) b) (i : Fin N) (hFi : 0 < F i) :
    (0 < mindValue (C.path t) i b a ↔ 0 < ∫ w in (0:ℝ)..t, I.drift.reward (C.input w) b) ∧
    (0 < ∫ w in (0:ℝ)..t, I.drift.reward (C.input w) b ↔
      0 < t ∧ 0 < volume (Function.support (fun w ↦ I.drift.reward (C.input w) b) ∩ Ioc 0 t)) := by
  obtain ⟨h1, h2⟩ := C.held identity_response F b ht held held_rate hΩ hK
  have hη := A.learning_positive b
  have hτ := A.horizon_positive a
  have hΩpos : 0 < ∑ j, F j ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Ne.symm hΩ)
  have hγ : 0 ≤ I.η b * (∑ j, F j ^ 2) / I.τ a := by positivity
  have hP0 : C.forecast F b 0 = 0 := by simp [ValueComparison.forecast, zero_bank]
  have hv : mindValue (C.path t) i b a = F i * I.η b *
      ∫ w in (0:ℝ)..t, Real.exp (-(I.η b * (∑ j, F j ^ 2) / I.τ a) * (t - w)) *
        I.drift.reward (C.input w) b := by
    rw [h1 i, zero_bank i, h2, hP0]
    field_simp
    ring
  obtain ⟨hw1, hw2⟩ := weighted_delivery_pos_iff hγ ht hK hK0
  refine ⟨?_, hw2⟩
  rw [hv, ← hw1]
  constructor
  · intro h
    by_contra hc
    have : F i * I.η b * ∫ w in (0:ℝ)..t, Real.exp (-(I.η b * (∑ j, F j ^ 2) / I.τ a) * (t - w)) *
        I.drift.reward (C.input w) b ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hc)
    linarith
  · intro h
    positivity

/-- 13.13 clause 12, the native margins (21); ORDER O27. Every part moving. Admission-and-adapter: a
learning application on the mind's own noise (StateLearning: an admitted instance whose noise
amplitude reads its state, input and focus, its verified continuing reference of every draw with
every writer, trace and native event, and its corridor control), the truncation containing the
corridor (`hC`) and the input known within its bound (`hεu`, ε_u=0, 02.20). Own conditions: none.
Supplied step: none. Conclusion: the corridor's event is measurable, has mass at least 1−ε (ε the
control's failure allowance), and on it the run is the mind's run on its own noise through H almost
surely; on that one event, at every t ∈ [0,H], for every content i, horizon a and declared signs ς_b
∈ {−1,1}, if every reference coordinate clears the corridor's computed error E in its declared sign
(ς_bv̄_iba(t)>E for every b) then every actual coordinate has that sign (ς_bv_iba(t)>0 for every b):
a reliable sign on all elements at once, from the one common event, not from multiplied independent
probabilities. -/
@[clause "13.13" 12]
theorem result_13_13_clause_12_native (C : StateLearning Ω N n T Λ J) (hC : C.Contained)
    (hεu : C.control.εu = 0) :
    MeasurableSet C.run.good ∧ 1 - C.run.control.failure ≤ C.run.data.μ.real C.run.good ∧
    (∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good → C.experiment.OnOwnNoise z C.horizon) ∧
    ∀ z ∈ C.run.good, ∀ t ∈ Icc 0 (C.horizon : ℝ), ∀ (i : Fin N) (a : T) (ς : Fin n → ℝ),
      (∀ b, ς b = 1 ∨ ς b = -1) →
      (∀ b, C.run.control.error < ς b * C.run.refCoordinate z (.inr (.inr (.inl (i, b, a)))) t) →
      ∀ b, 0 < ς b * C.run.coordinate z (.inr (.inr (.inl (i, b, a)))) t := by
  obtain ⟨hm, hp, hown, htube⟩ := C.own_tube hC hεu
  refine ⟨hm, hp, hown, fun z hz t ht i a ς hς hmargin b ↦ ?_⟩
  have hd := abs_le.mp ((htube z hz t ht).2 (.inr (.inr (.inl (i, b, a)))))
  have hm' := hmargin b
  rcases hς b with h | h <;> rw [h] at hm' ⊢ <;> linarith

/-- 13.13 clause 13 ((22)–(24)); ORDER O27. Every part moving. Admission-and-adapter: a learning
application on the mind's own noise (as clause 12's native statement), the truncation containing the
corridor (`hC`) and the input known within its bound (`hεu`). Own conditions: none. Supplied step:
none. Conclusion (02.20 paragraph 4 for the full-learning reference: (22)'s certified input/focus
mismatch, (23)'s tube): the corridor's event is measurable with mass at least 1−ε, on it the run is
the mind's run on its own noise through H almost surely, and on it at every t ∈ [0,H] the full state
is within E=2(d₀+d_w+K(Δ_u+Δ_q))e^{2KH} of the verified continuing reference in the maximum norm;
hence (24) every coordinate whose reference exceeds E in absolute value keeps its reference sign, a
contrast of two coordinates whose reference gap exceeds 2E keeps its order, and a read F Lipschitz
with constant L in the state's maximum norm keeps the sign of F(reference) when |F(reference)|>LE.
-/
@[clause "13.13" 13]
theorem result_13_13_clause_13 (C : StateLearning Ω N n T Λ J) (hC : C.Contained)
    (hεu : C.control.εu = 0) :
    MeasurableSet C.run.good ∧ 1 - C.run.control.failure ≤ C.run.data.μ.real C.run.good ∧
    (∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good → C.experiment.OnOwnNoise z C.horizon) ∧
    ∀ z ∈ C.run.good, ∀ t ∈ Icc 0 (C.horizon : ℝ),
      ‖(C.run.data.toPhysicalNoiseData.globalData z).state t -
          (C.reference z).path.IccExtend C.horizon.coe_nonneg t‖ ≤ C.run.control.error ∧
      (∀ j, (C.run.control.error < C.run.refCoordinate z j t → 0 < C.run.coordinate z j t) ∧
        (C.run.refCoordinate z j t < -C.run.control.error → C.run.coordinate z j t < 0)) ∧
      (∀ j k, 2 * C.run.control.error < C.run.refCoordinate z j t - C.run.refCoordinate z k t →
        C.run.coordinate z k t < C.run.coordinate z j t) ∧
      (∀ (Fr : MindState (Fin N) n T Λ → ℝ) (L : ℝ≥0), LipschitzWith L Fr →
        (L * C.run.control.error < Fr ((C.reference z).path.IccExtend C.horizon.coe_nonneg t) →
          0 < Fr ((C.run.data.toPhysicalNoiseData.globalData z).state t)) ∧
        (Fr ((C.reference z).path.IccExtend C.horizon.coe_nonneg t) < -(L * C.run.control.error) →
          Fr ((C.run.data.toPhysicalNoiseData.globalData z).state t) < 0)) := by
  obtain ⟨hm, hp, hown, htube⟩ := C.own_tube hC hεu
  refine ⟨hm, hp, hown, fun z hz t ht ↦ ⟨(htube z hz t ht).1, fun j ↦
    sign_of_margin ((htube z hz t ht).2 j), fun j k h ↦
    contrast_of_margin ((htube z hz t ht).2 j) ((htube z hz t ht).2 k) h, fun Fr L hL ↦ ?_⟩⟩
  have hd : |Fr ((C.run.data.toPhysicalNoiseData.globalData z).state t) -
      Fr ((C.reference z).path.IccExtend C.horizon.coe_nonneg t)| ≤ L * C.run.control.error := by
    have := hL.dist_le_mul ((C.run.data.toPhysicalNoiseData.globalData z).state t)
      ((C.reference z).path.IccExtend C.horizon.coe_nonneg t)
    rw [Real.dist_eq, dist_eq_norm] at this
    exact this.trans (mul_le_mul_of_nonneg_left (htube z hz t ht).1 L.coe_nonneg)
  exact sign_of_margin hd

/-! ### 13.14 -/

/-- 13.14 clause 1 ((H1)–(H2)); ORDER O27. Every part moving for (H1); value moving with presence,
attention and acts held in (H2)'s held template. Admission-and-adapter (H1): experiment on the
mind's own noise and its run on the mind's own driver on every draw. Admission (H2): the admitted
instance of that experiment. Own conditions (H2): a value comparison C at horizon a whose presences
are held at a nonzero template F (`held`, `held_rate`), the identity response, a constant delivery K
of element b, t ≥ 0. Supplied step: none. Conclusion. (H1) On the actual run of every draw,
v_iba(t)=v_iba(0)+∫_0^tc(r_i)G_{ab}ds+𝒩_iba(t), G_{ab}=η_bk_b(δ(a)), 𝒩 the run's own accumulated
innovation: the interface to the complete history. (H2) The held template map:
v_ib(h)=v_ib(0)−(1−e^{−η_b𝒮_Fh/τ})F_i(F^Tv_b(0))/𝒮_F+τKF_i(1−e^{−η_b𝒮_Fh/τ})/𝒮_F, 𝒮_F=F^TF: F^⊥ is
unchanged and F^Tv approaches τK, not a prescribed value for each thought. -/
@[clause "13.14" 1]
theorem result_13_14_clause_1 (E : StateExperiment Ω N n T Λ J) :
    (∀ (z : Ω) (t : ℝ), 0 ≤ t → ∀ (i : Fin N) (b : Fin n) (a : T),
      let G := E.own.data.toPhysicalNoiseData.globalData z
      mindValue (G.state t) i b a = mindValue (G.state 0) i b a +
        (∫ s in (0:ℝ)..t, E.mind.presence (mindTrace (G.state s) i) * E.mind.η b *
          E.mind.response (assembledResidual E.mind.drift (G.input s) (G.state s) a) b) +
        G.driver t.toNNReal (.inr (.inr (.inl (i, b, a))))) ∧
    (∀ (a : T) (C : ValueComparison E.mind a), (∀ z, E.mind.response z = z) →
      ∀ (F : Fin N → ℝ) (b : Fin n) (K t : ℝ), 0 ≤ t →
      (∀ w ∈ Icc 0 t, ∀ j, E.mind.presence (mindTrace (C.path w) j) = F j) →
      (∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate E.mind.drift (C.path w) j = 0) →
      ∑ j, F j ^ 2 ≠ 0 → (∀ w ∈ Icc 0 t, E.mind.drift.reward (C.input w) b = K) →
      ∀ i, mindValue (C.path t) i b a = mindValue (C.path 0) i b a -
        (1 - Real.exp (-(E.mind.η b * (∑ j, F j ^ 2) / E.mind.τ a) * t)) * F i *
          C.forecast F b 0 / (∑ j, F j ^ 2) +
        E.mind.τ a * K * F i * (1 - Real.exp (-(E.mind.η b * (∑ j, F j ^ 2) / E.mind.τ a) * t)) /
          (∑ j, F j ^ 2)) := by
  refine ⟨fun z t ht i b a ↦ ?_, fun a C hk F b K t ht hC hD hΩ hK i ↦ ?_⟩
  · intro G
    rw [add_assoc]
    exact eq_add_of_sub_eq' (actual_value_accounting _ t ht i b a)
  · have hKi : IntervalIntegrable (fun w ↦ E.mind.drift.reward (C.input w) b) volume 0 t :=
      (intervalIntegrable_const (c := K)).congr (fun w hw ↦ by
        rw [uIoc_of_le ht] at hw; rw [hK w ⟨hw.1.le, hw.2⟩])
    obtain ⟨h1, h2⟩ := C.held hk F b ht hC hD hΩ hKi
    have hη := E.admission.learning_positive b
    have hτ := E.admission.horizon_positive a
    have hΩpos : 0 < ∑ j, F j ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Ne.symm hΩ)
    have hγ : E.mind.η b * (∑ j, F j ^ 2) / E.mind.τ a ≠ 0 := by positivity
    rw [h1 i, h2, intervalIntegral.integral_congr (g := fun w ↦
      Real.exp (-(E.mind.η b * (∑ j, F j ^ 2) / E.mind.τ a) * (t - w)) * K) (fun w hw ↦ by
        rw [uIcc_of_le ht] at hw; rw [hK w hw]),
      intervalIntegral.integral_mul_const, integral_exp_decay hγ]
    field_simp
    ring

/-- 13.14 clause 3 ((H5)); ORDER O27. Every part moving for the contrast identities; value moving
with presence, attention and acts held in the two-content held difference. Admission-and-adapter:
experiment on the mind's own noise (the actual run on its own driver on every draw) and a learning
application on the mind's own noise (its verified continuing reference of every draw). Own
conditions as displayed. Supplied step: none. Conclusion. (H5) On the actual run,
Δ_ij,b(t)=Δ_ij,b(0)+∫_0^t(c_i−c_j)G_b+𝒩_ib(t)−𝒩_jb(t), Δ_ij=v_iba−v_jba. On the reference the
contrast changes by ∫(c_i−c_j)G_b and stays constant through [t₀,t₁] exactly when (c_i−c_j)k_b(δ)=0
at almost every time there (an endpoint equality only needs the integral to cancel). In the
two-content held comparison (presences F₁ on i, F₂ on j, none elsewhere, no presence rate, the
identity response, constant delivery K, equal entering values V on i and j),
Δ_ij(h)=(F₁−F₂)[τK−V(F₁+F₂)](1−e^{−η(F₁²+F₂²)h/τ})/(F₁²+F₂²), which at h>0 vanishes exactly when
F₁=F₂ or V(F₁+F₂)=τK. -/
@[clause "13.14" 3]
theorem result_13_14_clause_3 (E : StateExperiment Ω N n T Λ J) (S : StateLearning Ω N n T Λ J) :
    (∀ (z : Ω) (t : ℝ), 0 ≤ t → ∀ (i j : Fin N) (b : Fin n) (a : T),
      let G := E.own.data.toPhysicalNoiseData.globalData z
      (mindValue (G.state t) i b a - mindValue (G.state t) j b a) -
          (mindValue (G.state 0) i b a - mindValue (G.state 0) j b a) =
        (∫ s in (0:ℝ)..t, (E.mind.presence (mindTrace (G.state s) i) -
            E.mind.presence (mindTrace (G.state s) j)) * E.mind.η b *
          E.mind.response (assembledResidual E.mind.drift (G.input s) (G.state s) a) b) +
        (G.driver t.toNNReal (.inr (.inr (.inl (i, b, a)))) -
          G.driver t.toNNReal (.inr (.inr (.inl (j, b, a)))))) ∧
    (∀ (z : Ω) (i j : Fin N) (b : Fin n) (a : T) {t0 t1 : ℝ}, 0 ≤ t0 → t0 ≤ t1 →
      t1 ≤ S.horizon →
      ((S.run.refValue z i b a t1 - S.run.refValue z j b a t1) -
          (S.run.refValue z i b a t0 - S.run.refValue z j b a t0) =
        ∫ s in t0..t1, (S.run.refPresence z i s - S.run.refPresence z j s) *
          S.experiment.mind.η b *
            S.experiment.mind.response (fun b' ↦ S.run.refSurprise z a b' s) b) ∧
      ((∀ s ∈ Icc t0 t1, S.run.refValue z i b a s - S.run.refValue z j b a s =
          S.run.refValue z i b a t0 - S.run.refValue z j b a t0) ↔
        ∀ᵐ w, w ∈ Ioo t0 t1 → (S.run.refPresence z i w - S.run.refPresence z j w) *
          S.experiment.mind.response (fun b' ↦ S.run.refSurprise z a b' w) b = 0)) ∧
    (∀ (a : T) (C : ValueComparison E.mind a), (∀ z, E.mind.response z = z) →
      ∀ (i j : Fin N) (b : Fin n) (F1 F2 K V h : ℝ), i ≠ j → 0 ≤ h → F1 ^ 2 + F2 ^ 2 ≠ 0 →
      (∀ w ∈ Icc 0 h, ∀ k, E.mind.presence (mindTrace (C.path w) k) =
        if k = i then F1 else if k = j then F2 else 0) →
      (∀ w ∈ Icc 0 h, ∀ k, assembledPresenceRate E.mind.drift (C.path w) k = 0) →
      (∀ w ∈ Icc 0 h, E.mind.drift.reward (C.input w) b = K) →
      mindValue (C.path 0) i b a = V → mindValue (C.path 0) j b a = V →
      mindValue (C.path h) i b a - mindValue (C.path h) j b a =
          (F1 - F2) * (E.mind.τ a * K - V * (F1 + F2)) *
            (1 - Real.exp (-(E.mind.η b * (F1 ^ 2 + F2 ^ 2) / E.mind.τ a) * h)) /
              (F1 ^ 2 + F2 ^ 2) ∧
        (0 < h → (mindValue (C.path h) i b a - mindValue (C.path h) j b a = 0 ↔
          F1 = F2 ∨ V * (F1 + F2) = E.mind.τ a * K))) := by
  refine ⟨fun z t ht i j b a ↦ ?_, fun z i j b a t0 t1 h0 h01 h1 ↦
    ⟨reference_contrast_change S.run z i j b a h0 h01 h1, reference_contrast_const_iff S.run z i j b
      a (S.experiment.admission.learning_positive b) h0 h01 h1⟩,
    fun a C hk i j b F1 F2 K V h hij hh hS hC hD hK hVi hVj ↦ ?_⟩
  · exact actual_pair_contrast _ t ht i j b a
  · set F : Fin N → ℝ := fun k ↦ if k = i then F1 else if k = j then F2 else 0
    have hji : j ≠ i := fun h ↦ hij h.symm
    have hΩ : ∑ k, F k ^ 2 = F1 ^ 2 + F2 ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, F k ^ 2 = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have := Finset.mem_erase.mp hk
          have := Finset.mem_erase.mp this.2
          simp [F, this.1, (Finset.mem_erase.mp hk).1]
      rw [hrest]
      simp [F, hji]
    have hP : ∀ w, C.forecast F b w = F1 * mindValue (C.path w) i b a +
        F2 * mindValue (C.path w) j b a := by
      intro w
      simp only [ValueComparison.forecast]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, F k * mindValue (C.path w) k b a = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have h1 := Finset.mem_erase.mp hk
          have h2 := Finset.mem_erase.mp h1.2
          simp [F, h1.1, h2.1]
      rw [hrest]
      simp [F, hji]
    have hKi : IntervalIntegrable (fun w ↦ E.mind.drift.reward (C.input w) b) volume 0 h :=
      (intervalIntegrable_const (c := K)).congr (fun w hw ↦ by
        rw [uIoc_of_le hh] at hw; rw [hK w ⟨hw.1.le, hw.2⟩])
    obtain ⟨h1, h2⟩ := C.held hk F b hh hC hD (by rw [hΩ]; exact hS) hKi
    have hη := E.admission.learning_positive b
    have hτ := E.admission.horizon_positive a
    have hSpos : 0 < F1 ^ 2 + F2 ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hS)
    have hγ : E.mind.η b * (F1 ^ 2 + F2 ^ 2) / E.mind.τ a ≠ 0 := by positivity
    have hdiff : mindValue (C.path h) i b a - mindValue (C.path h) j b a =
        (F1 - F2) * (E.mind.τ a * K - V * (F1 + F2)) *
          (1 - Real.exp (-(E.mind.η b * (F1 ^ 2 + F2 ^ 2) / E.mind.τ a) * h)) /
            (F1 ^ 2 + F2 ^ 2) := by
      rw [h1 i, h1 j, h2, intervalIntegral.integral_congr (g := fun w ↦
        Real.exp (-(E.mind.η b * (∑ k, F k ^ 2) / E.mind.τ a) * (h - w)) * K) (fun w hw ↦ by
          rw [uIcc_of_le hh] at hw; rw [hK w hw]),
        intervalIntegral.integral_mul_const]
      simp only [hΩ]
      rw [integral_exp_decay hγ, hP 0, hVi, hVj]
      simp only [F, ite_true, hji, ite_false]
      field_simp
      ring
    refine ⟨hdiff, fun hpos ↦ ?_⟩
    rw [hdiff]
    have he : 1 - Real.exp (-(E.mind.η b * (F1 ^ 2 + F2 ^ 2) / E.mind.τ a) * h) ≠ 0 := by
      have : Real.exp (-(E.mind.η b * (F1 ^ 2 + F2 ^ 2) / E.mind.τ a) * h) < 1 := by
        rw [← Real.exp_zero]; apply Real.exp_lt_exp.mpr
        have : 0 < E.mind.η b * (F1 ^ 2 + F2 ^ 2) / E.mind.τ a * h := by positivity
        linarith
      linarith
    constructor
    · intro h0
      rcases div_eq_zero_iff.mp h0 with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · rcases mul_eq_zero.mp h'' with h3 | h3
          · left; linarith
          · right; linarith
        · exact absurd h'' he
      · exact absurd h' hS
    · rintro (h' | h')
      · rw [h', sub_self]; simp
      · rw [h', sub_self]; simp

/-- 13.14 clause 6; ORDER O27. Every part moving. Admission-and-adapter: a learning application on
the mind's own noise (its verified continuing reference of every draw, every writer, trace and
native event running). Own conditions: a draw z, contents i and j whose reference presences are
equal on [t₀,t₁] ⊆ [0,H]. Supplied step: none; the reference. Conclusion: selection alone writes no
difference: every contrast v_iba−v_jba (every element b and horizon a) is unchanged across [t₀,t₁],
whatever the native focus, acts and other writers do there; choosing is not a term of III. -/
@[clause "13.14" 6]
theorem result_13_14_clause_6 (S : StateLearning Ω N n T Λ J) (z : Ω) (i j : Fin N) {t0 t1 : ℝ}
    (h0 : 0 ≤ t0) (h01 : t0 ≤ t1) (h1 : t1 ≤ S.horizon)
    (heq : ∀ s ∈ Icc t0 t1, S.run.refPresence z i s = S.run.refPresence z j s) :
    ∀ (b : Fin n) (a : T), S.run.refValue z i b a t1 - S.run.refValue z j b a t1 =
      S.run.refValue z i b a t0 - S.run.refValue z j b a t0 :=
  fun b a ↦ reference_equal_presence S.run z i j b a h0 h01 h1 heq

/-- 13.14 clause 7 ((H8)); ORDER O27. Value moving; presences, attention and acts held in the named
comparison, presences saturated and held at F (`held`, `held_rate`), on every time t ≥ 0. Admission:
an admitted instance I. Own conditions: a value comparison C of I at horizon a, two elements b₁, b₂
of equal rate η, the admitted swap response k_{b₁}(z)=z_{b₂}, k_{b₂}(z)=z_{b₁} (`swap`), constant
deliveries K₁, K₂, 𝒮=ΣF_j²>0. Supplied step: none; noise-free. Conclusion: the difference forecast
Π_d=Σ_iF_i(v_{ib₁}−v_{ib₂}) is Π_d(t)=τ(K₁−K₂)+(Π_d(0)−τ(K₁−K₂))e^{𝒮ηt/τ} at every t ≥ 0, and when
Π_d(0)<τ(K₁−K₂) it tends to −∞: bounded deliveries and bounded presences do not bound the values; no
general settlement. -/
@[clause "13.14" 7]
theorem result_13_14_clause_7 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I) {a : T}
    (C : ValueComparison I a) (F : Fin N → ℝ) (b1 b2 : Fin n) {η K1 K2 : ℝ}
    (hη1 : I.η b1 = η) (hη2 : I.η b2 = η)
    (swap : ∀ z, I.response z b1 = z b2 ∧ I.response z b2 = z b1)
    (held : ∀ w, 0 ≤ w → ∀ j, I.presence (mindTrace (C.path w) j) = F j)
    (held_rate : ∀ w, 0 ≤ w → ∀ j, assembledPresenceRate I.drift (C.path w) j = 0)
    (hK1 : ∀ w, 0 ≤ w → I.drift.reward (C.input w) b1 = K1)
    (hK2 : ∀ w, 0 ≤ w → I.drift.reward (C.input w) b2 = K2) (hS : 0 < ∑ j, F j ^ 2) :
    (∀ t, 0 ≤ t → C.forecast F b1 t - C.forecast F b2 t = I.τ a * (K1 - K2) +
      (C.forecast F b1 0 - C.forecast F b2 0 - I.τ a * (K1 - K2)) *
        Real.exp ((∑ j, F j ^ 2) * η / I.τ a * t)) ∧
    (C.forecast F b1 0 - C.forecast F b2 0 < I.τ a * (K1 - K2) →
      Tendsto (fun t ↦ C.forecast F b1 t - C.forecast F b2 t) atTop atBot) := by
  have hη : 0 < η := hη1 ▸ A.learning_positive b1
  have hτ := A.horizon_positive a
  have hform : ∀ t, 0 ≤ t → C.forecast F b1 t - C.forecast F b2 t = I.τ a * (K1 - K2) +
      (C.forecast F b1 0 - C.forecast F b2 0 - I.τ a * (K1 - K2)) *
        Real.exp ((∑ j, F j ^ 2) * η / I.τ a * t) := fun t ht ↦
    C.swap_mode F b1 b2 ht hη1 hη2 hη hτ hS swap (fun w hw ↦ held w hw.1)
      (fun w hw ↦ held_rate w hw.1) (fun w hw ↦ hK1 w hw.1) (fun w hw ↦ hK2 w hw.1)
  refine ⟨hform, fun hneg ↦ ?_⟩
  have hκ : 0 < (∑ j, F j ^ 2) * η / I.τ a := by positivity
  have hexp : Tendsto (fun t ↦ Real.exp ((∑ j, F j ^ 2) * η / I.τ a * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hκ)
  have hlim := tendsto_atBot_add_const_left _ (I.τ a * (K1 - K2))
    (hexp.const_mul_atTop_of_neg (by linarith :
      C.forecast F b1 0 - C.forecast F b2 0 - I.τ a * (K1 - K2) < 0))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [hform t ht]

/-- 13.14 clause 9 ((H6)); ORDER O27. Every part moving. Admission: an admitted instance I. Own
conditions: an input u, mode q and state s. Supplied step: none; a reference balance, neither a
compatible mode's existence nor attraction. Conclusion (H6): the complete drift vanishes exactly
when x_i=𝒯_i, every trace equals its activity, every structural bracket vanishes and
c(r_i)k(K−Π(a)/τ_a)=0 for every content and horizon; at positive presence the value condition is
K−Π/τ ∈ k^{−1}(0), and when k vanishes only at zero it is calibration Π=τK; if every presence is
zero, every bank has zero value drift. -/
@[clause "13.14" 9]
theorem result_13_14_clause_9 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) :
    (assembledDrift I.drift u q s = 0 ↔
      (∀ i, mindActivity s i = normalizedTarget I.activity.σ I.activity.g
        (assembledInputs I.drift u q s) i) ∧
      (∀ i l, mindTrace s i l = mindActivity s i) ∧
      (∀ i j, structuralBracket I.drift u q s i j = 0) ∧
      (∀ i b a, I.presence (mindTrace s i) * I.response (fun b' ↦ I.drift.reward u b' -
        ∑ j, I.presence (mindTrace s j) / I.τ a * mindValue s j b' a) b = 0)) ∧
    (∀ (a : T) (i : Fin N), (∀ j, assembledPresenceRate I.drift s j = 0) →
      0 < I.presence (mindTrace s i) →
      ((∀ b, I.presence (mindTrace s i) * I.response (assembledResidual I.drift u s a) b = 0) ↔
        I.response (assembledResidual I.drift u s a) = 0) ∧
      ((∀ z, I.response z = 0 → z = 0) → (∀ y, y = 0 → I.response y = 0) →
        ((∀ b, I.presence (mindTrace s i) * I.response (assembledResidual I.drift u s a) b = 0) ↔
          ∀ b, (∑ j, I.presence (mindTrace s j) * mindValue s j b a) =
            I.τ a * I.drift.reward u b))) ∧
    ((∀ j, I.presence (mindTrace s j) = 0) →
      ∀ i b a, assembledDrift I.drift u q s (.inr (.inr (.inl (i, b, a)))) = 0) := by
  refine ⟨drift_zero_iff A u q s, fun a i hrate hpos ↦ ?_, fun h0 i b a ↦ ?_⟩
  · have h := settled_value_condition I.drift u s a hrate (A.horizon_positive a).ne' i hpos
    exact ⟨h.2.1, h.2.2⟩
  · rw [valueDrift_eq]
    change I.presence _ * _ * _ = 0
    rw [h0 i, zero_mul, zero_mul]

/-- 13.14 clause 12 ((H10)); ORDER O27. Value moving with the endogenous presence (gain, attention
and acts moving: the presence is the reference's own); one scalar identity-response content: the
identity response (`identity_response`) and no other content's forecast change on [0,t]
(`one_content`, Σ_{j≠i}(ċ_j−c_j/τ)v_j=0). Admission-and-adapter: a learning application on the
mind's own noise (its verified continuing reference of every draw). Own conditions: a draw z,
content i, element b, horizon a, t ∈ [0,H]. Supplied step: none; the reference. Conclusion, with p
the reference presence c(r_i), K the delivery and 𝓛(s)=η[p(s)²−p(0)²]/2−(η/τ)∫_0^sp²: (H10)
v(t)=e^{𝓛(t)}[v(0)+η∫_0^te^{−𝓛(s)}p(s)K(s)ds]; with no delivery v(t)=v(0)e^{𝓛(t)} and |v(t)| ≤
|v(0)|e^{ηC₊²/2} for 0 ≤ p ≤ C₊ (no exposure amplification); with C₋ ≤ p ≤ C₊ (C₋>0) and 0 ≤ K ≤ K₊,
|v(t)| ≤ e^{ηC₊²/2}max{|v(0)|e^{−ηp(0)²/2},τK₊/C₋}. The zero-delivery exposure limit: for any
presence path with bounded derivative and bounded size, the factor e^{𝓛(t)} tends to 0 when the
squared-presence dose is unbounded and to e^{−ηp(0)²/2−η𝓗_∞/τ} when it converges to 𝓗_∞;
infinite-time limits are reference statements, not noisy ones. -/
@[clause "13.14" 12]
theorem result_13_14_clause_12 (S : StateLearning Ω N n T Λ J)
    (identity_response : ∀ z, S.experiment.mind.response z = z) :
    (∀ (z : Ω) (i : Fin N) (b : Fin n) (a : T) (t : ℝ), 0 ≤ t → t ≤ S.horizon →
      (∀ s ∈ Icc 0 t, S.run.refForecast z (Finset.univ.erase i) a b s = 0) →
      let η := S.experiment.mind.η b
      let τ := S.experiment.mind.τ a
      let p := fun s ↦ S.run.refPresence z i s
      let K := fun s ↦ S.experiment.mind.drift.reward ((S.run.reference z).input s) b
      let 𝓛 := fun s ↦ η * (p s ^ 2 - p 0 ^ 2) / 2 - η / τ * ∫ u in (0:ℝ)..s, p u ^ 2
      S.run.refValue z i b a t = Real.exp (𝓛 t) *
          (S.run.refValue z i b a 0 + ∫ s in (0:ℝ)..t, Real.exp (-𝓛 s) * (η * p s * K s)) ∧
      ((∀ s ∈ Icc 0 t, K s = 0) → S.run.refValue z i b a t = S.run.refValue z i b a 0 *
          Real.exp (𝓛 t) ∧
        ∀ CM, (∀ s ∈ Icc 0 t, 0 ≤ p s ∧ p s ≤ CM) →
          |S.run.refValue z i b a t| ≤ |S.run.refValue z i b a 0| * Real.exp (η * CM ^ 2 / 2)) ∧
      (∀ Cm CM KM, 0 < Cm → (∀ s ∈ Icc 0 t, Cm ≤ p s ∧ p s ≤ CM) →
        (∀ s ∈ Icc 0 t, 0 ≤ K s ∧ K s ≤ KM) →
        |S.run.refValue z i b a t| ≤ Real.exp (η * CM ^ 2 / 2) *
          max (|S.run.refValue z i b a 0| * Real.exp (-(η * p 0 ^ 2 / 2))) (τ * KM / Cm))) ∧
    (∀ (b : Fin n) (a : T) {Cmax Dmax : ℝ} {Cp Dp : ℝ → ℝ},
      (∀ s, 0 ≤ s → HasDerivAt Cp (Dp s) s) → (∀ s, 0 ≤ s → |Dp s| ≤ Dmax) →
      (∀ s, 0 ≤ s → |Cp s| ≤ Cmax) →
      let η := S.experiment.mind.η b
      let τ := S.experiment.mind.τ a
      (Tendsto (fun t ↦ ∫ u in (0:ℝ)..t, Cp u ^ 2) atTop atTop →
        Tendsto (fun t ↦ Real.exp (η * (Cp t ^ 2 - Cp 0 ^ 2) / 2 -
          η / τ * ∫ u in (0:ℝ)..t, Cp u ^ 2)) atTop (𝓝 0)) ∧
      (∀ Hinf, Tendsto (fun t ↦ ∫ u in (0:ℝ)..t, Cp u ^ 2) atTop (𝓝 Hinf) →
        Tendsto (fun t ↦ Real.exp (η * (Cp t ^ 2 - Cp 0 ^ 2) / 2 -
          η / τ * ∫ u in (0:ℝ)..t, Cp u ^ 2)) atTop
            (𝓝 (Real.exp (-(η * Cp 0 ^ 2 / 2) - η * Hinf / τ))))) := by
  have hc : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt S.run.data.toPhysicalNoiseData.data.presence
      (presenceDifferential S.run.data.toPhysicalNoiseData.data r) {r | 0 ≤ r} r :=
    fun r hr ↦ canonicalPresence_hasFDeriv S.experiment.mind.drift
      S.experiment.admission.presence_differentiable r hr
  refine ⟨fun z i b a t ht htH hone ↦ ?_, fun b a Cmax Dmax Cp Dp hder hD hC ↦
    exposure_limits (S.experiment.admission.learning_positive b)
      (S.experiment.admission.horizon_positive a) hder hD hC⟩
  intro η τ p K 𝓛
  have hη := S.experiment.admission.learning_positive b
  have hτ := S.experiment.admission.horizon_positive a
  have hform := reference_integrating_factor S.run z i b a
    (fun δ ↦ congrFun (identity_response δ) b) hc ht htH
  dsimp only at hform
  have hJ : ∀ s ∈ Icc 0 t,
      S.run.data.toPhysicalNoiseData.data.reward ((S.run.reference z).input s) b +
      S.run.refForecast z (Finset.univ.erase i) a b s = K s := fun s hs ↦ by
    rw [hone s hs, add_zero]; rfl
  have hform' : S.run.refValue z i b a t = Real.exp (𝓛 t) *
      (S.run.refValue z i b a 0 + ∫ s in (0:ℝ)..t, Real.exp (-𝓛 s) * (η * p s * K s)) := by
    rw [hform]
    congr 2
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    rw [hJ s hs]
    rfl
  have hpc : Continuous p := (learningRun_presence_continuous S.run z i).1
  refine ⟨hform', fun hK0 ↦ ⟨?_, fun CM hp ↦ ?_⟩, fun Cm CM KM hCm hp hK ↦ ?_⟩
  · rw [hform', intervalIntegral.integral_congr (g := fun _ ↦ (0:ℝ)) (fun s hs ↦ by
      rw [uIcc_of_le ht] at hs; simp only [hK0 s hs, mul_zero]),
      intervalIntegral.integral_zero, add_zero, mul_comm]
  · have hv : S.run.refValue z i b a t = S.run.refValue z i b a 0 * Real.exp (𝓛 t) := by
      rw [hform', intervalIntegral.integral_congr (g := fun _ ↦ (0:ℝ)) (fun s hs ↦ by
        rw [uIcc_of_le ht] at hs; simp only [hK0 s hs, mul_zero]),
        intervalIntegral.integral_zero, add_zero, mul_comm]
    rw [hv, abs_mul, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply Real.exp_le_exp.mpr
    have hpt := hp t ⟨ht, le_rfl⟩
    have hsq : p t ^ 2 ≤ CM ^ 2 := pow_le_pow_left₀ hpt.1 hpt.2 2
    have hint : 0 ≤ ∫ u in (0:ℝ)..t, p u ^ 2 :=
      intervalIntegral.integral_nonneg ht fun u _ ↦ sq_nonneg _
    have : 0 ≤ η / τ * ∫ u in (0:ℝ)..t, p u ^ 2 := mul_nonneg (by positivity) hint
    simp only [𝓛]
    nlinarith [sq_nonneg (p 0)]
  · have hKi : IntervalIntegrable (fun s ↦ η * p s * K s) volume 0 t :=
      (reference_credit_integrable S.run z i b a (fun δ ↦ congrFun (identity_response δ) b) ht
        htH).congr fun s hs ↦ by
        rw [uIoc_of_le ht] at hs
        rw [hJ s ⟨hs.1.le, hs.2⟩]
        rfl
    rw [hform']
    exact exposure_bound hη hτ hCm ht hpc hp hK hKi

/-- 13.14 clause 14; ORDER O27. Value moving; presences held in each listed context (fixed presences
and presence derivatives); the identity scalar axis. Admission-free: matrices of reals. Own
conditions: M contexts, each with presences C^{[m]} and derivatives Ċ^{[m]}, deliveries K^{[m]},
horizon τ. Supplied step: none. Conclusion: one bank v calibrates every context,
(C^{[m]}/τ−Ċ^{[m]})^Tv=K^{[m]} for every m, exactly when the coefficient matrix and its augmentation
by the delivery column have the same rank; there is no general at-most-one-option conclusion across
contexts. For two held contexts F^{[1]}=(P,0), F^{[2]}=(0,P), P≠0, any deliveries K^{[1]},K^{[2]}
are calibrated by v=(τK^{[1]}/P,τK^{[2]}/P). -/
@[clause "13.14" 14]
theorem result_13_14_clause_14 :
    (∀ {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (K : Fin M → ℝ),
      (∃ v : Fin N → ℝ, A.mulVec v = K) ↔
        (Matrix.of fun m (k : Fin N ⊕ Unit) ↦ Sum.elim (A m) (fun _ ↦ K m) k).rank = A.rank) ∧
    (∀ (P τ K1 K2 : ℝ), P ≠ 0 → τ ≠ 0 →
      (Matrix.of ![![P / τ, 0], ![0, P / τ]] : Matrix (Fin 2) (Fin 2) ℝ).mulVec
        ![τ * K1 / P, τ * K2 / P] = ![K1, K2]) := by
  refine ⟨fun A K ↦ calibration_rank_iff A K, fun P τ K1 K2 hP hτ ↦ ?_⟩
  funext m
  fin_cases m <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp

/-- 13.14 clause 15; ORDER O27. Value moving; presences, attention and acts held in the two-content
held reference from a zero bank with constant delivery K>0 and fixed companion presence F₂>0.
Admission-free: reals. Own conditions: τ>0, K>0, F₂>0. Supplied step: none. Conclusion: the limiting
own value τKF₁/(F₁²+F₂²) is at most τK/(2F₂), with equality exactly at own presence F₁=F₂; its
derivative in F₁ is τK(F₂²−F₁²)/(F₁²+F₂²)²: more presence can reduce the numerical value needed to
calibrate a forecast. -/
@[clause "13.14" 15]
theorem result_13_14_clause_15 {τ K F2 : ℝ} (hτ : 0 < τ) (hK : 0 < K) (hF2 : 0 < F2) :
    (∀ F1, τ * K * F1 / (F1 ^ 2 + F2 ^ 2) ≤ τ * K / (2 * F2) ∧
      (τ * K * F1 / (F1 ^ 2 + F2 ^ 2) = τ * K / (2 * F2) ↔ F1 = F2)) ∧
    (∀ F1, HasDerivAt (fun P ↦ τ * K * P / (P ^ 2 + F2 ^ 2))
      (τ * K * (F2 ^ 2 - F1 ^ 2) / (F1 ^ 2 + F2 ^ 2) ^ 2) F1) :=
  ⟨fun _ ↦ two_content_max hτ hK hF2, fun F1 ↦ limiting_bank_deriv τ K F2 F1 hF2⟩

/-- 13.14 clause 16 ((H9)); ORDER O27. Every part moving. Admission: an admitted instance I. Own
conditions: an input u, mode q, state s, element b, horizon a. Supplied step: none; tests on the
endogenous state. Conclusion. The drift of the complete forecast Π_b=Σ_ic(r_i)v_iba is
𝒥_b+𝒮η_bk_b(δ) with 𝒥_b=Σ_iċ_iv_iba and 𝒮=Σ_ic(r_i)² (product rule, presence of finite variation).
On the identity scalar axis, with K=κ_b(u): a present value (c(r_i)>0) has negative drift exactly
when K<Π_b/τ−𝒥_b, and (𝒮>0) the complete forecast has negative drift exactly when
K<Π_b/τ−(1+1/(η_b𝒮))𝒥_b; either right side may be positive. -/
@[clause "13.14" 16]
theorem result_13_14_clause_16 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (b : Fin n) (a : T) :
    let K := I.drift.reward u b
    let Jf := ∑ i, assembledPresenceRate I.drift s i * mindValue s i b a
    let Pf := ∑ i, I.presence (mindTrace s i) * mindValue s i b a
    let Sf := ∑ i, I.presence (mindTrace s i) ^ 2
    (∑ i, (assembledPresenceRate I.drift s i * mindValue s i b a +
        I.presence (mindTrace s i) * assembledDrift I.drift u q s (.inr (.inr (.inl (i, b, a))))) =
      Jf + Sf * I.η b * I.response (assembledResidual I.drift u s a) b) ∧
    ((∀ z, I.response z = z) →
      (∀ i, 0 < I.presence (mindTrace s i) →
        (assembledDrift I.drift u q s (.inr (.inr (.inl (i, b, a)))) < 0 ↔
          K < Pf / I.τ a - Jf)) ∧
      (0 < Sf → (Jf + Sf * I.η b * I.response (assembledResidual I.drift u s a) b < 0 ↔
        K < Pf / I.τ a - (1 + 1 / (I.η b * Sf)) * Jf))) := by
  intro K Jf Pf Sf
  have hres : assembledResidual I.drift u s a b = K + Jf - Pf / I.τ a := by
    change I.drift.reward u b + ∑ j, (assembledPresenceRate I.drift s j -
      I.presence (mindTrace s j) / I.τ a) * mindValue s j b a = _
    simp only [K, Jf, Pf, sub_mul, Finset.sum_sub_distrib, Finset.sum_div]
    rw [add_sub_assoc]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hη := A.learning_positive b
  have hτ := A.horizon_positive a
  refine ⟨?_, fun hk ↦ ⟨fun i hi ↦ ?_, fun hS ↦ ?_⟩⟩
  · simp only [valueDrift_eq, Finset.sum_add_distrib, Jf, Sf, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      change I.presence _ * (I.presence _ * I.η b * I.response _ b) = _
      ring
  · rw [valueDrift_eq]
    change I.presence _ * I.η b * I.response _ b < 0 ↔ _
    rw [hk, hres]
    exact (drift_sign_tests hτ hη (by positivity : (0:ℝ) < 1) hi).1
  · rw [hk, hres]
    exact (drift_sign_tests (Ci := 1) hτ hη hS one_pos).2

/-- 13.14 clause 17 ((H11)); ORDER O27. Every part moving. Admission-and-adapter: a learning
application on the mind's own noise, the truncation containing the corridor (`hC`) and the input
known within its bound (`hεu`). Own conditions: none. Supplied step: none. Conclusion (H11): on one
event of mass at least 1−ε, on which the run is the mind's run on its own noise through H almost
surely, the full state stays within E of the full-learning reference at every time of [0,H]
(E=2(d₀+d_w+K(Δ_u+Δ_q))e^{2KH}); with 02.20's margin rule, a value sign needs margin E, a two-value
contrast 2E, a change between two times the sum of the two endpoint errors 2E, and a forecast sign
its read's Lipschitz constant times E; reference limits are not transferred by this finite bound. -/
@[clause "13.14" 17]
theorem result_13_14_clause_17 (S : StateLearning Ω N n T Λ J) (hC : S.Contained)
    (hεu : S.control.εu = 0) :
    MeasurableSet S.run.good ∧ 1 - S.run.control.failure ≤ S.run.data.μ.real S.run.good ∧
    (∀ᵐ z ∂S.run.data.μ, z ∈ S.run.good → S.experiment.OnOwnNoise z S.horizon) ∧
    ∀ z ∈ S.run.good, ∀ t ∈ Icc 0 (S.horizon : ℝ),
      ‖(S.run.data.toPhysicalNoiseData.globalData z).state t -
          (S.reference z).path.IccExtend S.horizon.coe_nonneg t‖ ≤ S.run.control.error ∧
      (∀ j, (S.run.control.error < S.run.refCoordinate z j t → 0 < S.run.coordinate z j t) ∧
        (S.run.refCoordinate z j t < -S.run.control.error → S.run.coordinate z j t < 0)) ∧
      (∀ j k, 2 * S.run.control.error < S.run.refCoordinate z j t - S.run.refCoordinate z k t →
        S.run.coordinate z k t < S.run.coordinate z j t) ∧
      (∀ j, ∀ t' ∈ Icc 0 (S.horizon : ℝ),
        |(S.run.coordinate z j t' - S.run.coordinate z j t) -
          (S.run.refCoordinate z j t' - S.run.refCoordinate z j t)| ≤ 2 * S.run.control.error) ∧
      (∀ (Fr : MindState (Fin N) n T Λ → ℝ) (L : ℝ≥0), LipschitzWith L Fr →
        (L * S.run.control.error < Fr ((S.reference z).path.IccExtend S.horizon.coe_nonneg t) →
          0 < Fr ((S.run.data.toPhysicalNoiseData.globalData z).state t)) ∧
        (Fr ((S.reference z).path.IccExtend S.horizon.coe_nonneg t) < -(L * S.run.control.error) →
          Fr ((S.run.data.toPhysicalNoiseData.globalData z).state t) < 0)) := by
  obtain ⟨hm, hp, hown, rest⟩ := result_13_13_clause_13 S hC hεu
  obtain ⟨-, -, -, htube⟩ := S.own_tube hC hεu
  refine ⟨hm, hp, hown, fun z hz t ht ↦ ?_⟩
  obtain ⟨r1, r2, r3, r4⟩ := rest z hz t ht
  refine ⟨r1, r2, r3, fun j t' ht' ↦ ?_, r4⟩
  have h1 := abs_le.mp ((htube z hz t' ht').2 j)
  have h2 := abs_le.mp ((htube z hz t ht).2 j)
  rw [abs_le]
  constructor <;> linarith

/-! ### 13.15 -/

/-- 13.15 clause 1 ((S1)); ORDER O27. Every part moving (the bank and presences are the reference's
own, every value continuing to learn); the identity response on element b only
(`identity_response`). Admission-and-adapter: a learning application on the mind's own noise (its
verified continuing reference of every draw). Own conditions: a draw z, element b, horizon τ, t ∈
[0,H]. Supplied step: none; the reference. Conclusion (S1): with Π=Σ_ic_iv_ib(τ), 𝒮=Σ_ic_i², δ the
surprise and K the delivery, Π(s)=Π(0)+∫_0^s[(1+η_b𝒮)δ−K+Π/τ] for every s ∈ [0,t]
(Π̇−Π/τ+K=(1+η_b𝒮)δ in integrated form, value learning retained), and
e^{−t/τ}Π(t)−Π(0)=∫_0^te^{−s/τ}[(1+η_b𝒮)δ−K]; so a surprise-free continuation (δ=0 on [0,t]) has
Π(s)=Π(0)+∫_0^s(Π/τ−K): its forecast solves Π̇=Π/τ−K. -/
@[clause "13.15" 1]
theorem result_13_15_clause_1 (S : StateLearning Ω N n T Λ J) (z : Ω) (b : Fin n) (a : T)
    (identity_response : ∀ δ : Fin n → ℝ, S.experiment.mind.response δ b = δ b) {t : ℝ}
    (ht : 0 ≤ t) (htH : t ≤ S.horizon) :
    let η := S.experiment.mind.η b
    let τ := S.experiment.mind.τ a
    let P := fun s ↦ ∑ i, S.run.refPresence z i s * S.run.refValue z i b a s
    let K := fun s ↦ S.experiment.mind.drift.reward ((S.run.reference z).input s) b
    let Sq := fun s ↦ ∑ i, S.run.refPresence z i s ^ 2
    (∀ s ∈ Icc 0 t, P s = P 0 +
      ∫ u in (0:ℝ)..s, ((1 + η * Sq u) * S.run.refSurprise z a b u - K u + P u / τ)) ∧
    Real.exp (-t / τ) * P t - P 0 =
      ∫ s in (0:ℝ)..t, Real.exp (-s / τ) * ((1 + η * Sq s) * S.run.refSurprise z a b s - K s) ∧
    ((∀ s ∈ Icc 0 t, S.run.refSurprise z a b s = 0) →
      ∀ s ∈ Icc 0 t, P s = P 0 + ∫ u in (0:ℝ)..s, (P u / τ - K u)) := by
  intro η τ P K Sq
  have hc : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt S.run.data.toPhysicalNoiseData.data.presence
      (presenceDifferential S.run.data.toPhysicalNoiseData.data r) {r | 0 ≤ r} r :=
    fun r hr ↦ canonicalPresence_hasFDeriv S.experiment.mind.drift
      S.experiment.admission.presence_differentiable r hr
  have hfc := reference_forecast_course S.run z b a identity_response hc ht htH
  have h1 : ∀ s ∈ Icc 0 t, P s = P 0 +
      ∫ u in (0:ℝ)..s, ((1 + η * Sq u) * S.run.refSurprise z a b u - K u + P u / τ) := hfc.1
  refine ⟨h1, hfc.2, fun h0 s hs ↦ ?_⟩
  rw [h1 s hs]
  congr 1
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le hs.1] at hu
  simp only [h0 u ⟨hu.1, hu.2.trans hs.2⟩, mul_zero, zero_sub]
  ring

/-- 13.15 clause 2 ((S2)); ORDER O27. Every part moving. Admission-and-adapter: experiment on the
mind's own noise and its run on the mind's own driver on every draw. Own conditions: a state s, two
inputs u (delivery) and u' (omission) at the same state. Supplied step: none. Conclusion: the
presence rate ċ reads x and r, not the input, so at a matched state the two surprises differ by
exactly the change in delivery, δ_om−δ_del=κ_b(u')−κ_b(u); with no delivery in the omission branch
δ_om=−𝒬, 𝒬=Π/τ−Σ_jċ_jv_j the effective prediction, negative exactly when 𝒬>0; and on the actual run
every coordinate is continuous in time (no jump at the switch), so the matched-state identity
applies at the switch instant. -/
@[clause "13.15" 2]
theorem result_13_15_clause_2 (E : StateExperiment Ω N n T Λ J) :
    (∀ (u u' : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (a : T) (b : Fin n),
      assembledResidual E.mind.drift u' s a b - assembledResidual E.mind.drift u s a b =
        E.mind.drift.reward u' b - E.mind.drift.reward u b ∧
      (E.mind.drift.reward u' b = 0 →
        assembledResidual E.mind.drift u' s a b =
          -((∑ j, E.mind.presence (mindTrace s j) * mindValue s j b a) / E.mind.τ a -
            ∑ j, assembledPresenceRate E.mind.drift s j * mindValue s j b a))) ∧
    ∀ (z : Ω) (c : CoordinateIndex (Fin N) n T Λ),
      Continuous fun t ↦ (E.own.data.toPhysicalNoiseData.globalData z).state t c := by
  refine ⟨fun u u' s a b ↦ ⟨by simp only [assembledResidual]; ring, fun h0 ↦ ?_⟩,
    fun z c ↦ (continuous_apply c).comp
      (E.own.data.toPhysicalNoiseData.globalData z).state.continuous⟩
  change E.mind.drift.reward u' b + ∑ j, (assembledPresenceRate E.mind.drift s j -
    E.mind.presence (mindTrace s j) / E.mind.τ a) * mindValue s j b a = _
  rw [h0, zero_add, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- 13.15 clause 3 ((S3)); ORDER O27. Value moving with the cue's onset presence; activity, trace
and attention held in the named onset comparison: a fixed target 𝒯>0, zero entering activity and
trace, linear presence and equal activity and trace rates ν, so the presence is
c(t)=𝒯[1−(1+νt)e^{−νt}] with ċ(t)=𝒯ν²te^{−νt}; no delivery and no other forecast, the learned value
V>0 positive. Admission-free: reals. Own conditions: 𝒯, ν, τ>0. Supplied step: none. Conclusion,
with χ=1+ντ>1: the surprise (ċ−c/τ)V is positive exactly for 0<t<t_turn and negative after, where
t_turn=z*/ν and z*>log χ is the one positive root of e^z=1+χz; and w=−z*−1/χ lies on the lower
Lambert-W branch, w ≤ −1 with we^w=−e^{−1/χ}/χ, so t_turn=(−W₋₁(−e^{−1/χ}/χ)−1/χ)/ν. A learned
positive cue produces an early positive signal and its later decline; no relocation of all signal to
the cue is claimed. -/
@[clause "13.15" 3]
theorem result_13_15_clause_3 {Tc ν τ : ℝ} (hT : 0 < Tc) (hν : 0 < ν) (hτ : 0 < τ) :
    let c := fun t ↦ Tc * (1 - (1 + ν * t) * Real.exp (-ν * t))
    let χ := 1 + ν * τ
    (∀ t, HasDerivAt c (Tc * ν ^ 2 * t * Real.exp (-ν * t)) t) ∧
    ∃ zs, Real.log χ < zs ∧ Real.exp zs = 1 + χ * zs ∧
      (∀ t V, 0 < t → 0 < V →
        (0 < (Tc * ν ^ 2 * t * Real.exp (-ν * t) - c t / τ) * V ↔ t < zs / ν) ∧
        ((Tc * ν ^ 2 * t * Real.exp (-ν * t) - c t / τ) * V < 0 ↔ zs / ν < t)) ∧
      (-zs - 1 / χ ≤ -1 ∧ (-zs - 1 / χ) * Real.exp (-zs - 1 / χ) = -Real.exp (-1 / χ) / χ) := by
  intro c χ
  have hχ : 1 < χ := by simp only [χ]; nlinarith [mul_pos hν hτ]
  have hder : ∀ t, HasDerivAt c (Tc * ν ^ 2 * t * Real.exp (-ν * t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ ↦ -ν * t) (-ν) t := by
      simpa using (hasDerivAt_id t).const_mul (-ν)
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 + ν * t) ν t := by
      simpa using ((hasDerivAt_id t).const_mul ν).const_add 1
    have := ((h2.mul h1.exp).const_sub 1).const_mul Tc
    convert this using 1
    ring
  obtain ⟨zs, hzs, hroot, hsign⟩ := onset_root hχ
  -- the sign of ċ−c/τ is the sign of 1+χνt−e^{νt}
  have hkey : ∀ t, 0 < t → (Tc * ν ^ 2 * t * Real.exp (-ν * t) - c t / τ) =
      Tc / τ * Real.exp (-ν * t) * (1 + χ * (ν * t) - Real.exp (ν * t)) := by
    intro t _
    simp only [c, χ]
    rw [show Real.exp (-ν * t) = (Real.exp (ν * t))⁻¹ by rw [neg_mul, Real.exp_neg]]
    have he : 0 < Real.exp (ν * t) := Real.exp_pos _
    field_simp
    ring
  refine ⟨hder, zs, hzs, hroot, fun t V ht hV ↦ ?_, onset_lambert hχ hzs hroot⟩
  rw [hkey t ht]
  have hpos : 0 < Tc / τ * Real.exp (-ν * t) := by positivity
  have hνt : 0 < ν * t := mul_pos hν ht
  have h1 := hsign (ν * t) hνt
  have hlt : ν * t < zs ↔ t < zs / ν := by rw [lt_div_iff₀ hν]; constructor <;> intro h <;> linarith
  constructor
  · rw [← hlt, ← h1]
    constructor
    · intro h
      have := (mul_pos_iff_of_pos_right hV).mp h
      have := (mul_pos_iff_of_pos_left hpos).mp this
      linarith
    · intro h
      exact mul_pos (mul_pos hpos (by linarith)) hV
  · constructor
    · intro h
      have h' : Tc / τ * Real.exp (-ν * t) * (1 + χ * (ν * t) - Real.exp (ν * t)) < 0 := by
        by_contra hc; push Not at hc; nlinarith
      have h2 : 1 + χ * (ν * t) < Real.exp (ν * t) := by
        by_contra hc; push Not at hc; nlinarith
      by_contra hc
      have hle : t ≤ zs / ν := not_lt.mp hc
      rcases hle.lt_or_eq with hl | hl
      · have := h1.mpr (hlt.mpr hl); linarith
      · have : ν * t = zs := by rw [hl]; field_simp
        rw [this, hroot] at h2; linarith
    · intro h
      have hzt : zs < ν * t := by rw [div_lt_iff₀ hν] at h; linarith
      have h2 : 1 + χ * (ν * t) < Real.exp (ν * t) := by
        have hn : ¬ (Real.exp (ν * t) < 1 + χ * (ν * t)) := fun hc ↦ by
          have := h1.mp hc; linarith
        have hne : Real.exp (ν * t) ≠ 1 + χ * (ν * t) := by
          intro he
          -- a second positive root would contradict the sign description just above it
          have hmid := hsign ((zs + ν * t) / 2) (by linarith [hzs, Real.log_pos hχ])
          have hgt : zs < (zs + ν * t) / 2 := by linarith
          have := (not_lt.mpr hgt.le)
          have hconv := (strictConvexOn_exp.2 (Set.mem_univ zs) (Set.mem_univ (ν * t))
            (by linarith) (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num))
          simp only [smul_eq_mul] at hconv
          have hlhs : (1/2 : ℝ) * zs + 1/2 * (ν * t) = (zs + ν * t) / 2 := by ring
          rw [hlhs, hroot, he] at hconv
          have : Real.exp ((zs + ν * t) / 2) < 1 + χ * ((zs + ν * t) / 2) := by linarith
          exact absurd (hmid.mp this) (not_lt.mpr hgt.le)
        exact lt_of_le_of_ne (not_lt.mp hn) (Ne.symm hne)
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpos (by linarith)) hV

/-- 13.15 clause 4 ((S4)); ORDER O27. Value and activity held in the named read comparison (fixed
bank and fixed complete target 𝒯 computed from the whole pool, the carried activity x₀ from the
history, score O=x+γ_OL, ϑ=ω−γ_OL). Admission-free: reals. Own conditions: ν>0, x₀<ϑ. Supplied step:
none. Conclusion: the reference activity x(t)=𝒯+(x₀−𝒯)e^{−νt} with ϑ<𝒯 first reaches ϑ at
t=−ν^{−1}log𝒜, 𝒜=(𝒯−ϑ)/(𝒯−x₀) ∈ (0,1), and stays below it before; with 𝒯 ≤ ϑ it never reaches ϑ
(equality is an asymptote); and for two crossing candidates t_i<t_j exactly when 𝒜_i>𝒜_j. -/
@[clause "13.15" 4]
theorem result_13_15_clause_4 {ν : ℝ} (hν : 0 < ν) :
    (∀ (Tc x0 θ : ℝ), x0 < θ →
      let x := fun t ↦ Tc + (x0 - Tc) * Real.exp (-ν * t)
      (θ < Tc → let A := (Tc - θ) / (Tc - x0)
        0 < A ∧ A < 1 ∧ x (-(1 / ν) * Real.log A) = θ ∧ 0 < -(1 / ν) * Real.log A ∧
          ∀ t, 0 ≤ t → t < -(1 / ν) * Real.log A → x t < θ) ∧
      (Tc ≤ θ → ∀ t, 0 ≤ t → x t < θ)) ∧
    (∀ (Ai Aj : ℝ), 0 < Ai → 0 < Aj →
      (-(1 / ν) * Real.log Ai < -(1 / ν) * Real.log Aj ↔ Aj < Ai)) :=
  ⟨fun _ _ _ hx0 ↦ held_read_crossing hν hx0, fun _ _ hi hj ↦ crossing_order hν hi hj⟩

/-- 13.15 clause 5; ORDER O27. Value and activity held in the named read comparison (clause 4's).
Admission-free: reals. Own conditions: finitely many candidates, each initially below its activity
requirement (x₀_i<ϑ_i), and i₀ with the largest crossing quantity among those that can cross.
Supplied step: none. Conclusion: at t*=−ν^{−1}log𝒜_{i₀}>0 a candidate has reached its requirement
exactly when it can cross and its 𝒜 equals the maximum, and the tied maxima reach it exactly (score
ω); before t* none has; Equation V's fixed priority then resolves the tie. Higher liking and a
strictly earlier crossing agree exactly when (L_i−L_j)(𝒜_i−𝒜_j)>0. The tied example: x₀=(0,0),
L=(1/10,1/5), γ_O=1, ω=3/10, 𝒯=(2/5,1/5) give ϑ=(1/5,1/10), 𝒜=(1/2,1/2), equal crossing times
log2/ν; the targets are the normalized shares of transformed inputs (1/2,3/10) with σ=1/5, g=1/10,
so priority for content 1 selects the less liked thought. -/
@[clause "13.15" 5]
theorem result_13_15_clause_5 {m : ℕ} {ν : ℝ} (hν : 0 < ν) (x0 θ Tc : Fin m → ℝ)
    (hbelow : ∀ i, x0 i < θ i) (i0 : Fin m) (hi0 : θ i0 < Tc i0)
    (hmax : ∀ i, θ i < Tc i → (Tc i - θ i) / (Tc i - x0 i) ≤ (Tc i0 - θ i0) / (Tc i0 - x0 i0)) :
    let x := fun i t ↦ Tc i + (x0 i - Tc i) * Real.exp (-ν * t)
    let ts := -(1 / ν) * Real.log ((Tc i0 - θ i0) / (Tc i0 - x0 i0))
    (0 < ts ∧
      (∀ i, θ i ≤ x i ts ↔ (θ i < Tc i ∧
        (Tc i - θ i) / (Tc i - x0 i) = (Tc i0 - θ i0) / (Tc i0 - x0 i0))) ∧
      (∀ i, θ i < Tc i → (Tc i - θ i) / (Tc i - x0 i) = (Tc i0 - θ i0) / (Tc i0 - x0 i0) →
        x i ts = θ i) ∧
      (∀ t, 0 ≤ t → t < ts → ∀ i, x i t < θ i)) ∧
    (∀ Li Lj Ai Aj : ℝ, Li ≠ Lj → ((Lj < Li ∧ Aj < Ai) ∨ (Li < Lj ∧ Ai < Aj) ↔
      0 < (Li - Lj) * (Ai - Aj))) ∧
    ((3/10 : ℝ) - 1 * (1/10) = 1/5 ∧ (3/10 : ℝ) - 1 * (1/5) = 1/10 ∧
      ((2/5 : ℝ) - 1/5) / (2/5 - 0) = 1/2 ∧ ((1/5 : ℝ) - 1/10) / (1/5 - 0) = 1/2 ∧
      normalizedTarget (1/5 : ℝ) (1/10) ![1/2, 3/10] 0 = 2/5 ∧
      normalizedTarget (1/5 : ℝ) (1/10) ![1/2, 3/10] 1 = 1/5) := by
  refine ⟨first_crossing_winner hν x0 θ Tc hbelow i0 hi0 hmax, fun Li Lj Ai Aj hL ↦ ?_, ?_⟩
  · constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact mul_pos (by linarith) (by linarith)
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · intro h
      rcases lt_or_gt_of_ne hL with h1 | h1
      · right; refine ⟨h1, ?_⟩; nlinarith
      · left; refine ⟨h1, ?_⟩; nlinarith
  · simp only [normalizedTarget, pool, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num

/-- 13.15 clause 6 ((S5)); ORDER O27. Every part moving at the stipulated conditional outcome
distribution (delivery R>0 with chance ϖ, zero otherwise, effective prediction Q). Admission-free:
reals. Own conditions: none. Supplied step: none. Conclusion: the conditional response is
ϖk(R−Q)+(1−ϖ)k(−Q), and at the mean prediction Q=ϖR the expected absolute surprise is 2ϖ(1−ϖ)R; at
ϖ=1/4, R=4, Q=1 the responses k(z)=z, z³/(1+z²) and max(−1,min(z,1)) give 0, 3/10 and −1/2, each
nondecreasing with |k(z)| ≤ |z| (the clip 1-Lipschitz): a mean-zero surprise is not a general
zero-write or low-pursuit condition. -/
@[clause "13.15" 6]
theorem result_13_15_clause_6 :
    ((1/4 : ℝ) * (4 - 1) + (1 - 1/4) * (-1) = 0 ∧
      (1/4 : ℝ) * ((4 - 1) ^ 3 / (1 + (4 - 1) ^ 2)) + (1 - 1/4) * ((-1) ^ 3 / (1 + (-1) ^ 2)) =
        3/10 ∧
      (1/4 : ℝ) * max (-1) (min (4 - 1) 1) + (1 - 1/4) * max (-1) (min (-1) 1) = -1/2 ∧
      ∀ ϖ R : ℝ, 0 ≤ ϖ → ϖ ≤ 1 → 0 ≤ R →
        ϖ * |R - ϖ * R| + (1 - ϖ) * |-(ϖ * R)| = 2 * ϖ * (1 - ϖ) * R) ∧
    (Monotone (fun z : ℝ ↦ z ^ 3 / (1 + z ^ 2)) ∧ (∀ z : ℝ, |z ^ 3 / (1 + z ^ 2)| ≤ |z|) ∧
      Monotone (fun z : ℝ ↦ max (-1) (min z 1)) ∧
      LipschitzWith 1 (fun z : ℝ ↦ max (-1) (min z 1)) ∧
      (∀ z : ℝ, |max (-1) (min z 1)| ≤ |z|)) :=
  ⟨two_point_responses, admitted_responses⟩

/-- 13.15 clause 7; ORDER O27. Admission-free: three stipulated discrete value distributions. Own
conditions: none. Supplied step: none. Conclusion: mean and variance do not identify the expected
bounded magnitude drive E|v|/(1+|v|): ±1 with chances 1/2 (mean 0, variance 1) gives 1/2, ±20 with
chances 1/800 each and 0 otherwise (mean 0, variance 1) gives 1/420, and ±20 with chances 1/400 each
(mean 0, variance 2) gives 1/210, so increasing variance does not order it either. -/
@[clause "13.15" 7]
theorem result_13_15_clause_7 :
    ((1/2 : ℝ) * 1 + 1/2 * (-1) = 0 ∧ (1/2 : ℝ) * 1 ^ 2 + 1/2 * (-1) ^ 2 = 1 ∧
      (1/2 : ℝ) * (1 / (1 + 1)) + 1/2 * (1 / (1 + 1)) = 1/2) ∧
    ((1/800 : ℝ) * 20 + 1/800 * (-20) + 399/400 * 0 = 0 ∧
      (1/800 : ℝ) * 20 ^ 2 + 1/800 * (-20) ^ 2 + 399/400 * 0 ^ 2 = 1 ∧
      (1/800 : ℝ) * (20 / (1 + 20)) + 1/800 * (20 / (1 + 20)) + 399/400 * 0 = 1/420) ∧
    ((1/400 : ℝ) * 20 + 1/400 * (-20) + 398/400 * 0 = 0 ∧
      (1/400 : ℝ) * 20 ^ 2 + 1/400 * (-20) ^ 2 + 398/400 * 0 ^ 2 = 2 ∧
      (1/400 : ℝ) * (20 / (1 + 20)) + 1/400 * (20 / (1 + 20)) + 398/400 * 0 = 1/210) :=
  moment_counterexamples

/-! ### 13.16 -/

/-- 13.16 clause 1 ((C1)); ORDER O27. Value moving with the endogenous presence (gain, attention and
acts moving: the presence is the reference's own); the identity response on the axis
(`identity_response`). Admission-and-adapter: a learning application on the mind's own noise (its
verified continuing reference of every draw, every other content continuing to learn). Own
conditions: a draw z, content z' (primary or not: no term of III changes), element b, horizon a, t ∈
[0,H]. Supplied step: none; the reference. Conclusion (C1): with 𝓛(s)=η[c(s)²−c(0)²]/2−(η/τ)∫_0^sc²
and 𝒥=K+Σ_{i≠z'}(ċ_i−c_i/τ)v_i the delivery plus the other contents' continuing forecasts,
v(t)=e^{𝓛(t)}[v(0)+η∫_0^te^{−𝓛}c𝒥]; the bracket is the exact endpoint sign test (v(t) is positive,
zero or negative exactly as the bracket is), so from a zero entering value the content acquires
positive value exactly when its weighted history integral is positive. -/
@[clause "13.16" 1]
theorem result_13_16_clause_1 (S : StateLearning Ω N n T Λ J)
    (identity_response : ∀ z, S.experiment.mind.response z = z) (z : Ω) (i : Fin N) (b : Fin n)
    (a : T) {t : ℝ} (ht : 0 ≤ t) (htH : t ≤ S.horizon) :
    let η := S.experiment.mind.η b
    let τ := S.experiment.mind.τ a
    let p := fun s ↦ S.run.refPresence z i s
    let Jz := fun s ↦ S.experiment.mind.drift.reward ((S.run.reference z).input s) b +
      S.run.refForecast z (Finset.univ.erase i) a b s
    let 𝓛 := fun s ↦ η * (p s ^ 2 - p 0 ^ 2) / 2 - η / τ * ∫ u in (0:ℝ)..s, p u ^ 2
    let bracket := S.run.refValue z i b a 0 + ∫ s in (0:ℝ)..t, Real.exp (-𝓛 s) * (η * p s * Jz s)
    S.run.refValue z i b a t = Real.exp (𝓛 t) * bracket ∧
      (0 < S.run.refValue z i b a t ↔ 0 < bracket) ∧
      (S.run.refValue z i b a t = 0 ↔ bracket = 0) ∧
      (S.run.refValue z i b a t < 0 ↔ bracket < 0) := by
  intro η τ p Jz 𝓛 bracket
  have hc : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt S.run.data.toPhysicalNoiseData.data.presence
      (presenceDifferential S.run.data.toPhysicalNoiseData.data r) {r | 0 ≤ r} r :=
    fun r hr ↦ canonicalPresence_hasFDeriv S.experiment.mind.drift
      S.experiment.admission.presence_differentiable r hr
  have hform : S.run.refValue z i b a t = Real.exp (𝓛 t) * bracket :=
    reference_integrating_factor S.run z i b a (fun δ ↦ congrFun (identity_response δ) b) hc ht htH
  have he := Real.exp_pos (𝓛 t)
  refine ⟨hform, ?_, ?_, ?_⟩ <;> rw [hform]
  · exact mul_pos_iff_of_pos_left he
  · exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left he.ne', fun h ↦ by rw [h, mul_zero]⟩
  · constructor
    · intro h; by_contra hc'; push Not at hc'; nlinarith
    · intro h; exact mul_neg_of_pos_of_neg he h

omit [Fintype T] [Fintype J] in
/-- 13.16 clause 2; ORDER O27. Every part moving. Admission: an admitted instance I. Own conditions:
an input u with no primary delivery on element b, mode q, state s, horizon a, the identity response.
Supplied step: none. Conclusion: without a new primary delivery the earlier content's exact write is
c(r_i)η_bΣ_j(ċ_j−c_j/τ)v_jba, every value continuing to learn; the already valued content z
contributes (ċ_z−c_z/τ)v_zba, whose sign is that of ċ_z−c_z/τ times its value, not of its value
alone, and the rest of the forecast can cancel it. -/
@[clause "13.16" 2]
theorem result_13_16_clause_2 {I : EquationInstance N n T Λ J}
    (identity_response : ∀ z, I.response z = z) (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (b : Fin n) (a : T) (no_delivery : I.drift.reward u b = 0) :
    ∀ i, assembledDrift I.drift u q s (.inr (.inr (.inl (i, b, a)))) =
      I.presence (mindTrace s i) * I.η b * ((∑ j, (assembledPresenceRate I.drift s j -
        I.presence (mindTrace s j) / I.τ a) * mindValue s j b a)) := by
  intro i
  rw [valueDrift_eq]
  change I.presence _ * I.η b * I.response _ b = _
  rw [identity_response]
  change _ * _ * (I.drift.reward u b + _) = _
  rw [no_delivery, zero_add]
  rfl

/-- 13.16 clause 5 ((C4)); ORDER O27. Every part moving (the history values are those the complete
history computes). Admission-free: reals. Own conditions: a whole's history value 𝒱_z and a nonempty
part set with values 𝒱_i. Supplied step: none. Conclusion (C4): the whole is opposite in sign to
every part exactly when 𝒱_z<0<min_i𝒱_i or 𝒱_z>0>max_i𝒱_i: computed history quantities, not a sum
rule on an incoming part bank. -/
@[clause "13.16" 5]
theorem result_13_16_clause_5 {ι : Type*} (P : Finset ι) (hP : P.Nonempty) (Vz : ℝ) (V : ι → ℝ) :
    (∀ i ∈ P, Vz * V i < 0) ↔ (Vz < 0 ∧ 0 < P.inf' hP V) ∨ (0 < Vz ∧ P.sup' hP V < 0) :=
  whole_parts_opposite P hP Vz V

/-- 13.16 clause 6 (VH3.4); ORDER O27. Every part moving. Admission-and-adapter: a learning
application on the mind's own noise, the truncation containing the corridor (`hC`) and the input
known within its bound (`hεu`). Own conditions: none. Supplied step: none. Conclusion: on one event
of mass at least 1−ε, on which the run is the mind's run on its own noise through H almost surely,
every value coordinate whose reference exceeds E in absolute value has the reference's sign, and
every whole/part contrast whose reference gap exceeds 2E keeps its order: a strict margin above the
endpoint error gives the signed conclusion; no stationary or infinite-retention conclusion is
transferred. -/
@[clause "13.16" 6]
theorem result_13_16_clause_6 (S : StateLearning Ω N n T Λ J) (hC : S.Contained)
    (hεu : S.control.εu = 0) :
    MeasurableSet S.run.good ∧ 1 - S.run.control.failure ≤ S.run.data.μ.real S.run.good ∧
    (∀ᵐ z ∂S.run.data.μ, z ∈ S.run.good → S.experiment.OnOwnNoise z S.horizon) ∧
    ∀ z ∈ S.run.good, ∀ t ∈ Icc 0 (S.horizon : ℝ), ∀ (i k : Fin N) (b : Fin n) (a : T),
      (S.run.control.error < S.run.refValue z i b a t →
        0 < S.run.coordinate z (.inr (.inr (.inl (i, b, a)))) t) ∧
      (S.run.refValue z i b a t < -S.run.control.error →
        S.run.coordinate z (.inr (.inr (.inl (i, b, a)))) t < 0) ∧
      (2 * S.run.control.error < S.run.refValue z i b a t - S.run.refValue z k b a t →
        S.run.coordinate z (.inr (.inr (.inl (k, b, a)))) t <
          S.run.coordinate z (.inr (.inr (.inl (i, b, a)))) t) := by
  obtain ⟨hm, hp, hown, htube⟩ := S.own_tube hC hεu
  refine ⟨hm, hp, hown, fun z hz t ht i k b a ↦ ?_⟩
  have hi := (htube z hz t ht).2 (.inr (.inr (.inl (i, b, a))))
  have hk := (htube z hz t ht).2 (.inr (.inr (.inl (k, b, a))))
  exact ⟨(sign_of_margin hi).1, (sign_of_margin hi).2, contrast_of_margin hi hk⟩

/-! ### 13.17 -/

omit [Fintype T] [Fintype J] in
/-- 13.17 clause 1; ORDER O27. Gain, value and attention moving; acts held: the query input is the
same in the two compared states, unaffected by actions (`acts_held`). Admission-free: any instance
I. Own conditions: a mode q, two states s, s' differing only in the subthreshold owner d's value
coordinates (the learned value), and a sought content i ≠ d. Supplied step: none; the matched
comparison. Conclusion: only the owner's transformed input changes (𝒥_j unchanged for j≠d); the
sought target [𝒥_i/(𝒫_¬d+𝒥_d)−g]_+ does not rise when 𝒥_d rises; and it is zero once 𝒥_d ≥
𝒥_i/g−𝒫_¬d, after which further drive has no effect on it. -/
@[clause "13.17" 1]
theorem result_13_17_clause_1 (I : EquationInstance N n T Λ J) (uL uU q : Fin N → ℝ)
    (acts_held : uU = uL) (s s' : MindState (Fin N) n T Λ) (d : Fin N)
    (hs : ∀ c, (∀ b a, c ≠ .inr (.inr (.inl (d, b, a)))) → s' c = s c) :
    let JL := assembledInputs I.drift uL q s
    let JU := assembledInputs I.drift uU q s'
    (∀ j, j ≠ d → JU j = JL j) ∧
    (∀ i, i ≠ d → JL d ≤ JU d →
      normalizedTarget I.activity.σ I.activity.g JU i ≤
        normalizedTarget I.activity.σ I.activity.g JL i) ∧
    (∀ i, i ≠ d → JL i / I.activity.g - (I.activity.σ + ∑ j ∈ Finset.univ.erase d, JL j) ≤ JU d →
      normalizedTarget I.activity.σ I.activity.g JU i = 0) := by
  intro JL JU
  subst acts_held
  have hval : ∀ j, j ≠ d → ∀ b a, mindValue s' j b a = mindValue s j b a := fun j hj b a ↦
    hs _ fun b' a' h ↦ hj (by
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h; exact h.1)
  have hrel : ∀ j k, mindRelation s' j k = mindRelation s j k := fun j k ↦
    hs _ fun _ _ h ↦ by simp at h
  have hact : ∀ k, mindActivity s' k = mindActivity s k := fun k ↦
    hs _ fun _ _ h ↦ by simp at h
  have htr : ∀ k, mindTrace s' k = mindTrace s k := fun k ↦ funext fun l ↦
    hs _ fun _ _ h ↦ by simp at h
  have hJ : ∀ j, j ≠ d → JU j = JL j := by
    intro j hj
    simp only [JU, JL, assembledInputs, rawInput]
    congr 1
    rw [show mindValue s' j = mindValue s j from funext fun b ↦ funext fun a ↦ hval j hj b a,
      htr j]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hrel, hact]
  have hJU : JU = Function.update JL d (JU d) := by
    funext j
    by_cases h : j = d
    · subst h; simp
    · rw [Function.update_of_ne h, hJ j h]
  have hnn : ∀ j, 0 ≤ JL j := fun j ↦ I.transform.nonneg _
  have hnnU : 0 ≤ JU d := I.transform.nonneg _
  refine ⟨hJ, fun i hi hle ↦ ?_, fun i hi hcl ↦ ?_⟩
  · have h := (owner_target_antitone I.activity.σ_pos I.activity.g_pos JL hnn i d hi
      (hnn d) hle).1
    rw [hJU]
    calc normalizedTarget I.activity.σ I.activity.g (Function.update JL d (JU d)) i ≤
        normalizedTarget I.activity.σ I.activity.g (Function.update JL d (JL d)) i := h
      _ = normalizedTarget I.activity.σ I.activity.g JL i := by rw [Function.update_eq_self]
  · rw [hJU]
    exact (owner_target_antitone I.activity.σ_pos I.activity.g_pos JL hnn i d hi hnnU le_rfl).2 hcl

/-- 13.17 clause 2 ((A1)); ORDER O27. Gain, value and attention moving; acts held: constant query
input, the matched constant-target comparison (`acts_held` in the composition). Admission-and-
adapter: experiment on the mind's own noise and its run on the mind's own driver on every draw. Own
conditions: a deadline H, the sought content i and an awareness level α. Supplied step: none.
Conclusion (A1): with 𝔉_H[𝒯] the probability that 11.11's reflected comparison with constant target
𝒯, the actual starting activity and exactly the mind's own activity innovation reaches α by H, 𝔉_H
is weakly increasing in 𝒯 (same-noise comparison); hence, at matched states differing only in the
owner's learned value, ΔPr=𝔉_H[𝒯_i(v_d^U)]−𝔉_H[𝒯_i(v_d^L)] ≤ 0 when 𝒥_d(v_d^U) ≥ 𝒥_d(v_d^L), and it
is zero once both targets are clipped to zero; the zero-target passage probability itself is
generally positive. -/
@[clause "13.17" 2]
theorem result_13_17_clause_2 (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (i : Fin N) (α : ℝ) :
    let S := E.own.data.toPhysicalNoiseData
    let F := fun Tg : ℝ ↦ S.μ.real {z | scalarHit α
      (actualScalarOUPath S H i (fun _ ↦ Tg) intervalIntegrable_const z)}
    (∀ T1 T2, T1 ≤ T2 → F T1 ≤ F T2) ∧
    (∀ (uL uU q : Fin N → ℝ), uU = uL → ∀ (s s' : MindState (Fin N) n T Λ) (d : Fin N),
      (∀ c, (∀ b a, c ≠ .inr (.inr (.inl (d, b, a)))) → s' c = s c) → i ≠ d →
      let JL := assembledInputs E.mind.drift uL q s
      let JU := assembledInputs E.mind.drift uU q s'
      (JL d ≤ JU d →
        F (normalizedTarget E.mind.activity.σ E.mind.activity.g JU i) -
          F (normalizedTarget E.mind.activity.σ E.mind.activity.g JL i) ≤ 0) ∧
      (JL i / E.mind.activity.g - (E.mind.activity.σ + ∑ j ∈ Finset.univ.erase d, JL j) ≤ JL d →
        JL d ≤ JU d →
        F (normalizedTarget E.mind.activity.σ E.mind.activity.g JU i) -
          F (normalizedTarget E.mind.activity.σ E.mind.activity.g JL i) = 0)) := by
  intro S F
  have : IsProbabilityMeasure S.μ := E.ground.probability
  have hmono : ∀ T1 T2, T1 ≤ T2 → F T1 ≤ F T2 := by
    intro T1 T2 h12
    apply measureReal_mono _ (measure_ne_top _ _)
    intro z hz
    obtain ⟨t, ht⟩ := hz
    refine ⟨t, ht.trans ?_⟩
    have hs0 : 0 ≤ mindActivity (S.start z).val i := (S.start z).property.1 i
    exact scalarOUPath_mono H.coe_nonneg _ intervalIntegrable_const intervalIntegrable_const
      (fun _ _ ↦ h12) hs0 le_rfl _ t
  refine ⟨hmono, fun uL uU q hu s s' d hs hid ↦ ?_⟩
  intro JL JU
  have h1 := result_13_17_clause_1 E.mind uL uU q hu s s' d hs
  refine ⟨fun hle ↦ by linarith [hmono _ _ (h1.2.1 i hid hle)], fun hcl hle ↦ ?_⟩
  have hU0 := h1.2.2 i hid (hcl.trans hle)
  have hL0 : normalizedTarget E.mind.activity.σ E.mind.activity.g JL i = 0 := by
    have hJL : JL = Function.update JL d (JL d) := by rw [Function.update_eq_self]
    rw [hJL]
    exact (owner_target_antitone E.mind.activity.σ_pos E.mind.activity.g_pos JL
      (fun j ↦ E.mind.transform.nonneg _) i d hid (E.mind.transform.nonneg _) le_rfl).2 hcl
  rw [hU0, hL0, sub_self]

/-! ### 13.18 -/

/-- 13.18 clause 1 ((P1)); ORDER O27, restated O29 with its actual half, O31 with that half on the
mind's own noise on every draw. Every part moving. Admission-and-adapter: a learning application on
the mind's own noise (its verified continuing reference of every draw); its experiment's run on the
mind's own driver (`StateExperiment.own`: on almost every draw the mind's run on its own noise, its
loading the instance's amplitude at the run's own state, input and focus, `ownLoading`). Own
conditions as displayed. Supplied step: none. Conclusion (P1): at every state the contrast drift of
element b is (c_i−c_j)η_bk_b(δ); on the reference a good's element stays constant through [t₀,t₁]
exactly when c(r_i)k_b(δ)=0 almost everywhere there, and a contrast exactly when
(c_i−c_j)k_b(δ)=0 almost everywhere. On the mind's run on its own noise, for t₀ ≤ t₁ within the
experiment's horizon, the actual difference v_iba−v_jba stays constant through [t₀,t₁] almost surely
exactly when, almost surely, both its drift (c_i−c_j)η_bk_b(δ(a)) — the run's coefficients at its
own input and state — vanishes at almost every time of (t₀,t₁) and its innovation loading — the
mind's own loading of rows (i,b,a) and (j,b,a) along the run, against every source — vanishes at
almost every time of (t₀,t₁]. With the identity response a positive-presence good is written up,
not at all, or down exactly as the effective forecast 𝒬_b=Π_b/τ−Σ_jċ_jv_jb is below, at or above
the delivery K_b. At matched presences a forecast increase Δ𝒬 ≥ 0 changes the signed write by
c_iη_b[k_b(K−𝒬−Δ𝒬)−k_b(K−𝒬)] ≤ 0 for a coordinatewise nondecreasing k (−η_bc_iΔ𝒬_b on the identity
axis). For a held forecast rate (1,0) and delivery (1,1) the identity response writes element 1 zero
and element 2 one unit, while the admitted k(z₁,z₂)=(z₁+z₂,z₂) writes both. -/
@[clause "13.18" 1]
theorem result_13_18_clause_1 (S : StateLearning Ω N n T Λ J) :
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i j : Fin N) (b : Fin n) (a : T),
      assembledDrift S.experiment.mind.drift u q s (.inr (.inr (.inl (i, b, a)))) -
          assembledDrift S.experiment.mind.drift u q s (.inr (.inr (.inl (j, b, a)))) =
        (S.experiment.mind.presence (mindTrace s i) - S.experiment.mind.presence (mindTrace s j)) *
          S.experiment.mind.η b *
            S.experiment.mind.response (assembledResidual S.experiment.mind.drift u s a) b) ∧
    (∀ (z : Ω) (i j : Fin N) (b : Fin n) (a : T) {t0 t1 : ℝ}, 0 ≤ t0 → t0 ≤ t1 →
      t1 ≤ S.horizon →
      ((∀ s ∈ Icc t0 t1, S.run.refValue z i b a s = S.run.refValue z i b a t0) ↔
        ∀ᵐ w, w ∈ Ioo t0 t1 → S.run.refPresence z i w *
          S.experiment.mind.response (fun b' ↦ S.run.refSurprise z a b' w) b = 0) ∧
      ((∀ s ∈ Icc t0 t1, S.run.refValue z i b a s - S.run.refValue z j b a s =
          S.run.refValue z i b a t0 - S.run.refValue z j b a t0) ↔
        ∀ᵐ w, w ∈ Ioo t0 t1 → (S.run.refPresence z i w - S.run.refPresence z j w) *
          S.experiment.mind.response (fun b' ↦ S.run.refSurprise z a b' w) b = 0)) ∧
    (∀ (i j : Fin N) (b : Fin n) (a : T) {t0 t1 : ℝ≥0}, t0 ≤ t1 → t1 ≤ S.experiment.horizon →
      let G := fun z ↦ S.experiment.own.data.toPhysicalNoiseData.globalData z
      ((∀ᵐ z ∂S.experiment.ground.μ, ∀ s ∈ Icc (t0 : ℝ) t1,
          mindValue ((G z).state s) i b a - mindValue ((G z).state s) j b a =
            mindValue ((G z).state t0) i b a - mindValue ((G z).state t0) j b a) ↔
        ∀ᵐ z ∂S.experiment.ground.μ,
          (∀ᵐ s, s ∈ Ioo (t0 : ℝ) t1 →
            ((G z).data.presence (mindTrace ((G z).state s) i) -
              (G z).data.presence (mindTrace ((G z).state s) j)) * (G z).data.η b *
              (G z).data.response (assembledResidual (G z).data ((G z).input s)
                ((G z).state s) a) b = 0) ∧
          ∀ᵐ s ∂MathFin.ItoIntegralL2.timeMeasure, s ∈ Ioc t0 t1 → ∀ k,
            S.experiment.ownLoading z s (.inr (.inr (.inl (i, b, a)))) k -
              S.experiment.ownLoading z s (.inr (.inr (.inl (j, b, a)))) k = 0)) ∧
    ((∀ z, S.experiment.mind.response z = z) →
      ∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) (b : Fin n) (a : T),
        0 < S.experiment.mind.presence (mindTrace s i) →
        let K := S.experiment.mind.drift.reward u b
        let Q := (∑ j, S.experiment.mind.presence (mindTrace s j) * mindValue s j b a) /
          S.experiment.mind.τ a -
            ∑ j, assembledPresenceRate S.experiment.mind.drift s j * mindValue s j b a
        (0 < assembledDrift S.experiment.mind.drift u q s (.inr (.inr (.inl (i, b, a)))) ↔
            Q < K) ∧
          (assembledDrift S.experiment.mind.drift u q s (.inr (.inr (.inl (i, b, a)))) = 0 ↔
            Q = K) ∧
          (assembledDrift S.experiment.mind.drift u q s (.inr (.inr (.inl (i, b, a)))) < 0 ↔
            K < Q)) ∧
    (∀ (k : (Fin n → ℝ) → Fin n → ℝ) (b : Fin n), (∀ z z', z ≤ z' → k z b ≤ k z' b) →
      ∀ (C ηb : ℝ) (z Δ : Fin n → ℝ), 0 ≤ C → 0 < ηb → 0 ≤ Δ →
        C * ηb * (k (z - Δ) b - k z b) ≤ 0) ∧
    (∀ (C ηb : ℝ) (z Δ : Fin n → ℝ) (b : Fin n),
      C * ηb * ((z - Δ) b - z b) = -(ηb * C * Δ b)) ∧
    ((![1, 1] - ![1, 0] : Fin 2 → ℝ) = ![0, 1] ∧
      (fun z : Fin 2 → ℝ ↦ ![z 0 + z 1, z 1]) ![0, 1] = ![1, 1]) := by
  refine ⟨fun u q s i j b a ↦ ?_, fun z i j b a t0 t1 h0 h01 h1 ↦
    ⟨reference_noWrite_iff S.run z i b a (S.experiment.admission.learning_positive b) h0 h01 h1,
      reference_contrast_const_iff S.run z i j b a (S.experiment.admission.learning_positive b)
        h0 h01 h1⟩, fun i j b a t0 t1 h01 h1 ↦ ?_,
    fun hk u q s i b a hpos ↦ ?_, fun k b hmono C ηb z Δ hC hη hΔ ↦ ?_,
    fun C ηb z Δ b ↦ by simp only [Pi.sub_apply]; ring, ?_⟩
  · obtain ⟨hp, hη, hr, -⟩ := instance_drift_fields S.experiment.mind
    rw [valueDrift_eq, valueDrift_eq, hp, hη, hr]; ring
  · intro G
    have h := S.experiment.own_contrast_const_iff (.inr (.inr (.inl (i, b, a))))
      (.inr (.inr (.inl (j, b, a)))) rfl rfl h01 h1
    have hd : ∀ z s, assembledDrift (G z).data ((G z).input s) ((G z).pulse s) ((G z).state s)
          (.inr (.inr (.inl (i, b, a)))) -
        assembledDrift (G z).data ((G z).input s) ((G z).pulse s) ((G z).state s)
          (.inr (.inr (.inl (j, b, a)))) =
        ((G z).data.presence (mindTrace ((G z).state s) i) -
          (G z).data.presence (mindTrace ((G z).state s) j)) * (G z).data.η b *
          (G z).data.response (assembledResidual (G z).data ((G z).input s)
            ((G z).state s) a) b := fun z s ↦ by
      rw [valueDrift_eq, valueDrift_eq]; ring
    simp only [G] at hd ⊢
    simp only [hd] at h
    exact h
  · intro K Q
    have hres : assembledResidual S.experiment.mind.drift u s a b = K - Q := by
      change S.experiment.mind.drift.reward u b + ∑ j, (assembledPresenceRate
        S.experiment.mind.drift s j - S.experiment.mind.presence (mindTrace s j) /
          S.experiment.mind.τ a) * mindValue s j b a = _
      simp only [K, Q, sub_mul, Finset.sum_sub_distrib, Finset.sum_div]
      rw [sub_sub_eq_add_sub, add_sub_assoc]
      congr 2
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hpη : 0 < S.experiment.mind.presence (mindTrace s i) * S.experiment.mind.η b :=
      mul_pos hpos (S.experiment.admission.learning_positive b)
    obtain ⟨hpF, hηF, hrF, -⟩ := instance_drift_fields S.experiment.mind
    rw [valueDrift_eq, hpF, hηF, hrF, hk, hres]
    refine ⟨⟨fun h ↦ ?_, fun h ↦ mul_pos hpη (by linarith)⟩,
      ⟨fun h ↦ ?_, fun h ↦ by rw [h, sub_self, mul_zero]⟩,
      ⟨fun h ↦ ?_, fun h ↦ mul_neg_of_pos_of_neg hpη (by linarith)⟩⟩
    · have := (mul_pos_iff_of_pos_left hpη).mp h; linarith
    · have := (mul_eq_zero.mp h).resolve_left hpη.ne'; linarith
    · by_contra hc; push Not at hc; nlinarith
  · have hle : k (z - Δ) b ≤ k z b := hmono _ _ (sub_le_self z hΔ)
    have : 0 ≤ C * ηb := mul_nonneg hC hη.le
    nlinarith
  · refine ⟨?_, ?_⟩ <;> funext x <;> fin_cases x <;> simp

/-- 13.18 clause 3 ((P2)–(P2a)); ORDER O27. Value moving; presences, attention and acts held in the
separately presented comparison: context i presents the hub with presence 𝔥>0 and good i with 𝔭>0,
deliveries K^{[i]} on element b, the identity response; the selected bank is the common calibrated
fixed point of the repeated phase maps (H7). Admission-free: the algebra of that bank. Own
conditions: m goods, 𝔭,𝔥>0, horizon τ, the conserved null contrast 𝔧=𝔭v_h−𝔥Σv_i. Supplied step:
none. Conclusion (P2): a bank calibrates every context (𝔥v_h+𝔭v_i=τK_i) and carries the null
contrast exactly when v_h=(𝔭𝔧+τ𝔥𝔰)/𝔡 and v_i=(τK_i−𝔥v_h)/𝔭, 𝔡=𝔭²+m𝔥², 𝔰=ΣK; goods' differences are
τ(K_i−K_k)/𝔭 whatever the hub. (P2a) At a fixed entering bank (v⁰_h,v⁰),
v_h*(𝔥)=(𝔭²v⁰_h+𝔥(τ𝔰−𝔭Σv⁰))/(𝔭²+m𝔥²), and changing the hub's presence shifts every good by the same
−Δ(𝔥v_h*)/𝔭, preserving every difference. -/
@[clause "13.18" 3]
theorem result_13_18_clause_3 {m : ℕ} {p τ : ℝ} (hp : 0 < p) (K : Fin m → ℝ) :
    (∀ {h jb : ℝ}, 0 < h → ∀ (vh : ℝ) (v : Fin m → ℝ),
      ((∀ i, h * vh + p * v i = τ * K i) ∧ p * vh - h * ∑ i, v i = jb) ↔
        (vh = hubStar m p h τ jb K ∧ ∀ i, v i = goodStar m p h τ jb K i)) ∧
    (∀ h jb (i k : Fin m),
      goodStar m p h τ jb K i - goodStar m p h τ jb K k = τ * (K i - K k) / p) ∧
    (∀ (v0h : ℝ) (v0 : Fin m → ℝ) (h1 h2 : ℝ) (i : Fin m),
      hubStar m p h1 τ (p * v0h - h1 * ∑ j, v0 j) K =
          (p ^ 2 * v0h + h1 * (τ * ∑ j, K j - p * ∑ j, v0 j)) / (p ^ 2 + m * h1 ^ 2) ∧
        goodStar m p h2 τ (p * v0h - h2 * ∑ j, v0 j) K i -
            goodStar m p h1 τ (p * v0h - h1 * ∑ j, v0 j) K i =
          -(h2 * hubStar m p h2 τ (p * v0h - h2 * ∑ j, v0 j) K -
            h1 * hubStar m p h1 τ (p * v0h - h1 * ∑ j, v0 j) K) / p) :=
  ⟨fun hh vh v ↦ hub_bank_unique hp hh K vh v, fun _ _ i k ↦ goodStar_diff hp.ne' K i k,
    fun _ v0 h1 h2 i ↦ hub_shift hp K v0 h1 h2 i⟩

/-- 13.18 clause 4 ((P2b)); ORDER O27. Value moving; presences, attention and acts held in clause
3's comparison. Admission-free: reals. Own conditions: m goods, 𝔭>0, τ, an entering bank. Supplied
step: none. Conclusion (P2b): dv_i*/d𝔥=−𝔭[v⁰_h(𝔭²−m𝔥²)+2𝔥(τ𝔰−𝔭Σv⁰)]/(𝔭²+m𝔥²)², so the bracket
decides local lowering, raising or stationarity; from a zero bank the derivative is −2τ𝔭𝔥𝔰/(𝔭²+m𝔥²)²
≤ 0 (strictly negative when 𝔰>0, 𝔥>0, τ>0) and every good loses τ𝔥²𝔰/(𝔭𝔡) relative to goods-only
calibration. The acquired opposite example: m=2, 𝔭=1/10, τ=K=1, entering bank (0,20,20): at 𝔥=1/40
the bank is (−40/9,100/9,100/9), at 𝔥=1/10 it is (−20/3,50/3,50/3), so both goods rise by 50/9; and
a goods-only preparation with presence 1/10, delivery 8 and dose η_bt=50log2 acquires exactly 20 on
each good, 40(1−e^{−η_bt/50})=20. -/
@[clause "13.18" 4]
theorem result_13_18_clause_4 {m : ℕ} {p τ : ℝ} (hp : 0 < p) (K : Fin m → ℝ) :
    (∀ (v0h : ℝ) (v0 : Fin m → ℝ) (i : Fin m) (h : ℝ),
      HasDerivAt (fun h ↦ (τ * K i - h * ((p ^ 2 * v0h + h * (τ * ∑ j, K j - p * ∑ j, v0 j)) /
          (p ^ 2 + m * h ^ 2))) / p)
        (-(p * (v0h * (p ^ 2 - m * h ^ 2) + 2 * h * (τ * ∑ j, K j - p * ∑ j, v0 j))) /
          (p ^ 2 + m * h ^ 2) ^ 2) h) ∧
    (∀ h, 0 < h → 0 < τ → 0 < ∑ j, K j →
      -(p * ((0:ℝ) * (p ^ 2 - m * h ^ 2) + 2 * h * (τ * ∑ j, K j - p * ∑ j, (0 : Fin m → ℝ) j))) /
        (p ^ 2 + m * h ^ 2) ^ 2 < 0) ∧
    (∀ h (i : Fin m), goodStar m p h τ 0 K i =
      τ * K i / p - τ * h ^ 2 * (∑ j, K j) / (p * (p ^ 2 + m * h ^ 2))) ∧
    (hubStar 2 (1/10) (1/40) 1 (1/10 * 0 - 1/40 * (20 + 20)) ![1, 1] = -40/9 ∧
      goodStar 2 (1/10) (1/40) 1 (1/10 * 0 - 1/40 * (20 + 20)) ![1, 1] 0 = 100/9 ∧
      hubStar 2 (1/10) (1/10) 1 (1/10 * 0 - 1/10 * (20 + 20)) ![1, 1] = -20/3 ∧
      goodStar 2 (1/10) (1/10) 1 (1/10 * 0 - 1/10 * (20 + 20)) ![1, 1] 0 = 50/3 ∧
      (50/3 : ℝ) - 100/9 = 50/9 ∧
      (40 : ℝ) * (1 - Real.exp (-(50 * Real.log 2) / 50)) = 20) := by
  refine ⟨fun v0h v0 i h ↦ good_star_deriv hp K v0 i h, fun h hh hτ hs ↦ ?_, fun h i ↦ ?_, ?_⟩
  · simp only [zero_mul, zero_add, Pi.zero_apply, Finset.sum_const_zero, mul_zero, sub_zero]
    apply div_neg_of_neg_of_pos _ (by positivity)
    have : 0 < p * (2 * h * (τ * ∑ j, K j)) := by positivity
    linarith
  · simp only [goodStar, hubStar, mul_zero, zero_add]; field_simp
  · refine ⟨?_, ?_, ?_, ?_, by norm_num, ?_⟩
    · simp [hubStar, Fin.sum_univ_two]; norm_num
    · simp [goodStar, hubStar, Fin.sum_univ_two]; norm_num
    · simp [hubStar, Fin.sum_univ_two]; norm_num
    · simp [goodStar, hubStar, Fin.sum_univ_two]; norm_num
    · rw [show -(50 * Real.log 2) / 50 = -Real.log 2 by ring, Real.exp_neg,
        Real.exp_log (by norm_num)]
      norm_num

/-- 13.18 clause 5; ORDER O27. Value moving; presences held in the repeated templates.
Admission-free: the held phase maps (H2) on a bank perturbation e. Own conditions: finitely many
nonzero templates F_m with positive-duration contraction factors c_m=1−e^{−η𝒮_mh_m/τ}≠0. Supplied
step: none. Conclusion: a perturbation is left unrestored by every phase map,
e−c_mF_m(F_m^Te)/𝒮_m=e, exactly when it is orthogonal to every visited template, F_m^Te=0: a
contrast is structurally uncorrected precisely when the visited patterns cannot see it. -/
@[clause "13.18" 5]
theorem result_13_18_clause_5 {M N : ℕ} (F : Fin M → Fin N → ℝ) (c : Fin M → ℝ)
    (hF : ∀ k, ∑ j, F k j ^ 2 ≠ 0) (hc : ∀ k, c k ≠ 0) (e : Fin N → ℝ) :
    (∀ k j, e j - c k * F k j * (∑ l, F k l * e l) / (∑ l, F k l ^ 2) = e j) ↔
      ∀ k, ∑ l, F k l * e l = 0 := by
  constructor
  · intro h k
    by_contra hne
    obtain ⟨j, hj⟩ : ∃ j, F k j ≠ 0 := by
      by_contra hc'; push Not at hc'; exact hF k (by simp [hc'])
    have := h k j
    have h2 : c k * F k j * (∑ l, F k l * e l) / (∑ l, F k l ^ 2) = 0 := by linarith
    rcases div_eq_zero_iff.mp h2 with h3 | h3
    · rcases mul_eq_zero.mp h3 with h4 | h4
      · rcases mul_eq_zero.mp h4 with h5 | h5
        · exact hc k h5
        · exact hj h5
      · exact hne h4
    · exact hF k h3
  · intro h k j
    rw [h k, mul_zero, zero_div, sub_zero]

/-- 13.18 clause 6 ((P3)); ORDER O27. Value moving; presences, attention and acts held in clause 3's
comparison. Admission-free: reals. Own conditions: m goods, 𝔭,𝔥>0, τ, the null contrast 𝔧. Supplied
step: none. Conclusion (P3): the hub exceeds every good on an element exactly when
(𝔭+𝔥)(𝔭𝔧+τ𝔥𝔰)>τ𝔡K_i for every good, i.e. at the largest delivery; the opposite witnesses (m=2,
τ=K=1, 𝔭=1/10, zero bank): 𝔥=1/10 gives hub 20/3 over goods 10/3, 𝔥=1/40 gives hub 40/9 under goods
80/9; deliveries (1,0),(0,1) at 𝔥=𝔭=1/10 give hub 10/3, the corresponding good 20/3 and the other
−10/3, so neither element passes; and the zero-bank hub value τ𝔥𝔰/(𝔭²+m𝔥²) is at most τ𝔰/(2𝔭√m),
attained at 𝔥=𝔭/√m. -/
@[clause "13.18" 6]
theorem result_13_18_clause_6 :
    (∀ {m : ℕ} {p h τ jb : ℝ}, 0 < p → 0 < h → ∀ K : Fin m → ℝ,
      (∀ i, goodStar m p h τ jb K i < hubStar m p h τ jb K) ↔
        ∀ i, τ * (p ^ 2 + m * h ^ 2) * K i < (p + h) * (p * jb + τ * h * ∑ i, K i)) ∧
    ((hubStar 2 (1/10) (1/10) 1 0 ![1, 1] = 20/3 ∧ goodStar 2 (1/10) (1/10) 1 0 ![1, 1] 0 = 10/3) ∧
      (hubStar 2 (1/10) (1/40) 1 0 ![1, 1] = 40/9 ∧
        goodStar 2 (1/10) (1/40) 1 0 ![1, 1] 0 = 80/9) ∧
      (hubStar 2 (1/10) (1/10) 1 0 ![1, 0] = 10/3 ∧ goodStar 2 (1/10) (1/10) 1 0 ![1, 0] 0 = 20/3 ∧
        goodStar 2 (1/10) (1/10) 1 0 ![1, 0] 1 = -10/3) ∧
      (∀ {m : ℕ} {p τ s : ℝ}, 0 < m → 0 < p → 0 ≤ τ → 0 ≤ s → ∀ h, 0 ≤ h →
        τ * h * s / (p ^ 2 + m * h ^ 2) ≤ τ * s / (2 * p * Real.sqrt m) ∧
        (h = p / Real.sqrt m →
          τ * h * s / (p ^ 2 + m * h ^ 2) = τ * s / (2 * p * Real.sqrt m)))) :=
  ⟨fun hp hh K ↦ hub_dominance hp hh K, hub_witnesses⟩

/-- 13.18 clause 7; ORDER O27. Value moving; presences, attention and acts held in clause 3's
comparison with one added positive-duration diagnostic context presenting good j alone (presence 𝔭).
Admission-free: reals. Own conditions: m goods, 𝔭,𝔥>0, τ, a bank calibrating every context and the
diagnostic one (𝔭v_j=τK̃_j). Supplied step: none. Conclusion: the diagnostic forces
v_h=τ(K_j−K̃_j)/𝔥; with the same delivery K̃_j=K_j the unique common calibration is v_h=0,
v_i=τK_i/𝔭, removing the shared ambiguity however short the diagnostic block; several diagnostics
are compatible exactly when their forced hub values agree. -/
@[clause "13.18" 7]
theorem result_13_18_clause_7 {m : ℕ} {p h τ : ℝ} (hp : 0 < p) (hh : 0 < h) (K : Fin m → ℝ)
    (j : Fin m) (Kt : ℝ) (vh : ℝ) (v : Fin m → ℝ)
    (hcal : ∀ i, h * vh + p * v i = τ * K i) (hdiag : p * v j = τ * Kt) :
    vh = τ * (K j - Kt) / h ∧ (Kt = K j → vh = 0 ∧ ∀ i, v i = τ * K i / p) :=
  diagnostic_calibration hp hh K j Kt vh v hcal hdiag

/-- 13.18 clause 8 ((P4)); ORDER O27. Value moving; presences, attention and acts held in the
fixed-pattern comparison (`held`, `held_rate`), the identity response, constant delivery K of
element b. Admission: an admitted instance I. Own conditions: a value comparison C of I at horizon
a, t ≥ 0, 𝒮=ΣF_j²≠0. Supplied step: none; noise-free. Conclusion (P4), with χ=η_b𝒮/τ and
Π⁰=F^Tv_b(0): v_ib(t)=v_ib(0)+(F_i/𝒮)(τK−Π⁰)(1−e^{−χt}), whose time derivative is
η_bF_i(K−Π⁰/τ)e^{−χt}; so for F_i>0 and t>0 the content rises, stays or falls exactly as the
entering forecast under-, exactly or over-predicts (Π⁰<τK, =, >): settlement with this exponential
remaining error, attention adding no value-writing term. -/
@[clause "13.18" 8]
theorem result_13_18_clause_8 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I) {a : T}
    (C : ValueComparison I a) (identity_response : ∀ z, I.response z = z) (F : Fin N → ℝ)
    (b : Fin n) {K t : ℝ} (ht : 0 ≤ t)
    (held : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path w) j) = F j)
    (held_rate : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C.path w) j = 0)
    (hΩ : ∑ j, F j ^ 2 ≠ 0) (hK : ∀ w ∈ Icc 0 t, I.drift.reward (C.input w) b = K) :
    let S := ∑ j, F j ^ 2
    let χ := I.η b * S / I.τ a
    let P0 := C.forecast F b 0
    (∀ i, mindValue (C.path t) i b a = mindValue (C.path 0) i b a +
      F i / S * (I.τ a * K - P0) * (1 - Real.exp (-χ * t))) ∧
    (∀ i, HasDerivAt (fun t ↦ mindValue (C.path 0) i b a +
        F i / S * (I.τ a * K - P0) * (1 - Real.exp (-χ * t)))
      (I.η b * F i * (K - P0 / I.τ a) * Real.exp (-χ * t)) t) ∧
    (∀ i, 0 < F i → 0 < t →
      (mindValue (C.path 0) i b a < mindValue (C.path t) i b a ↔ P0 < I.τ a * K) ∧
      (mindValue (C.path t) i b a = mindValue (C.path 0) i b a ↔ P0 = I.τ a * K) ∧
      (mindValue (C.path t) i b a < mindValue (C.path 0) i b a ↔ I.τ a * K < P0)) := by
  intro S χ P0
  have hKi : IntervalIntegrable (fun w ↦ I.drift.reward (C.input w) b) volume 0 t :=
    (intervalIntegrable_const (c := K)).congr (fun w hw ↦ by
      rw [uIoc_of_le ht] at hw; rw [hK w ⟨hw.1.le, hw.2⟩])
  obtain ⟨h1, h2⟩ := C.held identity_response F b ht held held_rate hΩ hKi
  have hη := A.learning_positive b
  have hτ := A.horizon_positive a
  have hSpos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Ne.symm hΩ)
  have hχ : 0 < χ := by positivity
  have hform : ∀ i, mindValue (C.path t) i b a = mindValue (C.path 0) i b a +
      F i / S * (I.τ a * K - P0) * (1 - Real.exp (-χ * t)) := by
    intro i
    rw [h1 i, h2, intervalIntegral.integral_congr (g := fun w ↦
      Real.exp (-(I.η b * S / I.τ a) * (t - w)) * K) (fun w hw ↦ by
        rw [uIcc_of_le ht] at hw; rw [hK w hw]),
      intervalIntegral.integral_mul_const, integral_exp_decay hχ.ne']
    simp only [χ, S, P0]
    field_simp
    ring
  refine ⟨hform, fun i ↦ ?_, fun i hFi htp ↦ ?_⟩
  · have h0 : HasDerivAt (fun t : ℝ ↦ -χ * t) (-χ) t := by
      simpa using (hasDerivAt_id t).const_mul (-χ)
    have := ((h0.exp.const_sub 1).const_mul (F i / S * (I.τ a * K - P0))).const_add
      (mindValue (C.path 0) i b a)
    convert this using 1
    simp only [χ, S]
    field_simp
  · have he : 0 < 1 - Real.exp (-χ * t) := by
      have : Real.exp (-χ * t) < 1 := by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith)
      linarith
    have hc : 0 < F i / S * (1 - Real.exp (-χ * t)) := by positivity
    rw [hform i]
    have e : ∀ x, mindValue (C.path 0) i b a + F i / S * x * (1 - Real.exp (-χ * t)) =
        mindValue (C.path 0) i b a + F i / S * (1 - Real.exp (-χ * t)) * x := fun x ↦ by ring
    rw [e]
    refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · have : 0 < F i / S * (1 - Real.exp (-χ * t)) * (I.τ a * K - P0) := by linarith
      have := (mul_pos_iff_of_pos_left hc).mp this; linarith
    · nlinarith
    · have : F i / S * (1 - Real.exp (-χ * t)) * (I.τ a * K - P0) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left hc.ne'; linarith
    · rw [h, sub_self, mul_zero, add_zero]
    · by_contra hcon; push Not at hcon; nlinarith
    · nlinarith

/-- 13.18 clause 9 ((P5)); ORDER O27. Value moving; presences, attention and acts held in the
fixed-pattern comparison, constant deliveries K₁,K₂ on two elements b₁≠b₂ of equal rate η, and the
admitted mixing response k_{b₁}(z)=z_{b₁}+cz_{b₂}, k_{b₂}(z)=cz_{b₁}+z_{b₂} (c ≥ 0, coordinatewise
nondecreasing). Admission: an admitted instance I. Own conditions: a value comparison C of I at
horizon a, presences held at F on every t ≥ 0, 𝒮=ΣF_j²>0. Supplied step: none; noise-free.
Conclusion (P5): the modes Π_±=Π_{b₁}±Π_{b₂} solve Π_±(t)=τK_±+(Π_±(0)−τK_±)e^{−χ(1±c)t}, χ=η𝒮/τ,
K_±=K₁±K₂; both settle for c<1, the difference stays at its entering value at c=1, and for c>1 it
grows exponentially, |Π_−(t)−τK_−| → ∞, unless Π_−(0)=τK_−. -/
@[clause "13.18" 9]
theorem result_13_18_clause_9 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I) {a : T}
    (C : ValueComparison I a) (F : Fin N → ℝ) (b1 b2 : Fin n) (hb : b1 ≠ b2) {η c K1 K2 : ℝ}
    (hη1 : I.η b1 = η) (hη2 : I.η b2 = η)
    (mixing : ∀ z, I.response z b1 = z b1 + c * z b2 ∧ I.response z b2 = c * z b1 + z b2)
    (held : ∀ w, 0 ≤ w → ∀ j, I.presence (mindTrace (C.path w) j) = F j)
    (held_rate : ∀ w, 0 ≤ w → ∀ j, assembledPresenceRate I.drift (C.path w) j = 0)
    (hK1 : ∀ w, 0 ≤ w → I.drift.reward (C.input w) b1 = K1)
    (hK2 : ∀ w, 0 ≤ w → I.drift.reward (C.input w) b2 = K2) (hS : 0 < ∑ j, F j ^ 2) :
    let χ := (∑ j, F j ^ 2) * η / I.τ a
    (∀ t, 0 ≤ t →
      C.forecast F b1 t + C.forecast F b2 t = I.τ a * (K1 + K2) +
        (C.forecast F b1 0 + C.forecast F b2 0 - I.τ a * (K1 + K2)) *
          Real.exp (-(χ * (1 + c)) * t) ∧
      C.forecast F b1 t - C.forecast F b2 t = I.τ a * (K1 - K2) +
        (C.forecast F b1 0 - C.forecast F b2 0 - I.τ a * (K1 - K2)) *
          Real.exp (-(χ * (1 - c)) * t)) ∧
    (1 < c → C.forecast F b1 0 - C.forecast F b2 0 ≠ I.τ a * (K1 - K2) →
      Tendsto (fun t ↦ |C.forecast F b1 t - C.forecast F b2 t - I.τ a * (K1 - K2)|) atTop
        atTop) := by
  intro χ
  have hη : 0 < η := hη1 ▸ A.learning_positive b1
  have hτ := A.horizon_positive a
  have hmode : ∀ (σ : ℝ), σ = 1 ∨ σ = -1 → ∀ t, 0 ≤ t →
      C.forecast F b1 t + σ * C.forecast F b2 t = I.τ a * (K1 + σ * K2) +
        (C.forecast F b1 0 + σ * C.forecast F b2 0 - I.τ a * (K1 + σ * K2)) *
          Real.exp (-(χ * (1 + σ * c)) * t) := by
    intro σ hσ t ht
    set w : Fin n → ℝ := fun b ↦ if b = b1 then 1 else if b = b2 then σ else 0
    have hw1 : w b1 = 1 := by simp [w]
    have hw2 : w b2 = σ := by simp [w, Ne.symm hb]
    have hsum : ∀ g : Fin n → ℝ, ∑ b, w b * g b = g b1 + σ * g b2 := by
      intro g
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b1),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hb, Finset.mem_univ b2⟩)]
      have : ∑ x ∈ (Finset.univ.erase b1).erase b2, w x * g x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have h1 := Finset.mem_erase.mp hx
          have h2 := Finset.mem_erase.mp h1.2
          simp [w, h1.1, h2.1]
      rw [this, hw1, hw2]; ring
    have hwne : ∀ b, w b ≠ 0 → b = b1 ∨ b = b2 := by
      intro b hwb
      by_contra hc'; push Not at hc'
      exact hwb (by simp [w, hc'.1, hc'.2])
    have hk : ∀ z, ∑ b, w b * I.response z b = (1 + σ * c) * ∑ b, w b * z b := by
      intro z
      rw [hsum, hsum, (mixing z).1, (mixing z).2]
      rcases hσ with rfl | rfl <;> ring
    have := C.eigen_mode F w ht (fun b hwb ↦ by
        rcases hwne b hwb with rfl | rfl
        · exact hη1
        · exact hη2) hk (fun b ↦ if b = b1 then K1 else K2)
      (fun v hv j ↦ held v hv.1 j) (fun v hv j ↦ held_rate v hv.1 j)
      (fun v hv b hwb ↦ by
        rcases hwne b hwb with rfl | rfl
        · simp [hK1 v hv.1]
        · simp [Ne.symm hb, hK2 v hv.1]) hτ.ne'
    rw [hsum, hsum, hsum] at this
    simp only [Ne.symm hb, ite_true, ite_false] at this
    rw [this]
    simp only [χ]
    ring_nf
  refine ⟨fun t ht ↦ ⟨by simpa using hmode 1 (Or.inl rfl) t ht, ?_⟩, fun hc hne ↦ ?_⟩
  · have := hmode (-1) (Or.inr rfl) t ht
    simp only [neg_mul, one_mul] at this
    rw [show C.forecast F b1 t - C.forecast F b2 t = C.forecast F b1 t + -C.forecast F b2 t by ring,
      this]
    ring_nf
  · have hκ : 0 < χ * (c - 1) := by
      simp only [χ]; apply mul_pos (by positivity) (by linarith)
    have hexp : Tendsto (fun t ↦ Real.exp (χ * (c - 1) * t)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hκ)
    have hpos : 0 < |C.forecast F b1 0 - C.forecast F b2 0 - I.τ a * (K1 - K2)| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    refine (hexp.const_mul_atTop hpos).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := hmode (-1) (Or.inr rfl) t ht
    rw [show C.forecast F b1 t - C.forecast F b2 t - I.τ a * (K1 - K2) =
        C.forecast F b1 t + -1 * C.forecast F b2 t - I.τ a * (K1 + -1 * K2) by ring, this]
    rw [show -(χ * (1 + -1 * c)) * t = χ * (c - 1) * t by ring]
    rw [show I.τ a * (K1 + -1 * K2) + (C.forecast F b1 0 + -1 * C.forecast F b2 0 -
        I.τ a * (K1 + -1 * K2)) * Real.exp (χ * (c - 1) * t) - I.τ a * (K1 + -1 * K2) =
        (C.forecast F b1 0 - C.forecast F b2 0 - I.τ a * (K1 - K2)) *
          Real.exp (χ * (c - 1) * t) by ring]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]

/-- 13.18 clause 10 ((P6)); ORDER O27. Every part moving for the target test; activity held at a
constant reference target for the crossing clocks. Admission-free: reals (any target function for
the path test). Own conditions as displayed. Supplied step: none. Conclusion (P6): with the hub's
transformed input 𝒥_h and the rest of the pool 𝒫_¬h>0, the rival's target [𝒥_i/(𝒫_¬h+𝒥_h)−g]_+ is at
most α exactly when 𝒥_h ≥ 𝒥_i/(g+α)−𝒫_¬h, and is zero (saturation: further hub input has no effect)
once 𝒥_h ≥ 𝒥_i/g−𝒫_¬h; from x₀<α<𝒯 the constant-target reference crosses up at
ν^{−1}log[(𝒯−x₀)/(𝒯−α)], from x₀>α>𝒯 down at ν^{−1}log[(x₀−𝒯)/(α−𝒯)]; a reference path with any
integrable target is x₀e^{−νt}+ν∫_0^te^{−ν(t−w)}𝒯(w)dw, so exclusion through [0,H] is that
expression staying below α. The example: 𝒥_i=1, 𝒫_¬h=2, g=1/10, α=1/5 give the exclusion threshold
4/3; hub inputs 2 and 1/2 give rival targets 3/20 and 3/10, the latter crossing from 1/10 at log2
(ν=1); clipping begins at 8; the drive u+3min(2u,1)|v|/(1+|v|) takes the hub cue u=1/2 from 1/2 at
zero value to 2 at learned value 1. -/
@[clause "13.18" 10]
theorem result_13_18_clause_10 :
    (∀ (Ji Ph Jh g α : ℝ), 0 < Ph → 0 ≤ Jh → 0 < g + α → 0 ≤ α →
      (max (Ji / (Ph + Jh) - g) 0 ≤ α ↔ Ji / (g + α) - Ph ≤ Jh)) ∧
    (∀ (Ji Ph Jh g : ℝ), 0 < Ph → 0 ≤ Jh → 0 < g → Ji / g - Ph ≤ Jh →
      max (Ji / (Ph + Jh) - g) 0 = 0) ∧
    (∀ (ν Tg x0 α : ℝ), 0 < ν → x0 < α → α < Tg →
      Tg + (x0 - Tg) * Real.exp (-ν * ((1 / ν) * Real.log ((Tg - x0) / (Tg - α)))) = α) ∧
    (∀ (ν Tg x0 α : ℝ), 0 < ν → Tg < α → α < x0 →
      Tg + (x0 - Tg) * Real.exp (-ν * ((1 / ν) * Real.log ((x0 - Tg) / (α - Tg)))) = α) ∧
    (∀ {d ν : ℝ} (x Tg : ℝ → ℝ), 0 ≤ d → IntervalIntegrable Tg volume 0 d →
      ContinuousOn x (Icc 0 d) → (∀ s ∈ Icc 0 d, x s = x 0 + ∫ w in (0:ℝ)..s, ν * (Tg w - x w)) →
      x d = x 0 * Real.exp (-ν * d) + ν * ∫ w in (0:ℝ)..d, Real.exp (-ν * (d - w)) * Tg w) ∧
    ((1 : ℝ) / (1/10 + 1/5) - 2 = 4/3 ∧ (1 : ℝ) / (2 + 2) - 1/10 = 3/20 ∧
      (1 : ℝ) / (2 + 1/2) - 1/10 = 3/10 ∧ ((3/10 : ℝ) - 1/10) / (3/10 - 1/5) = 2 ∧
      (1 : ℝ) / (1/10) - 2 = 8 ∧
      (1/2 : ℝ) + 3 * min (2 * (1/2)) 1 * (|(0:ℝ)| / (1 + |(0:ℝ)|)) = 1/2 ∧
      (1/2 : ℝ) + 3 * min (2 * (1/2)) 1 * (|(1:ℝ)| / (1 + |(1:ℝ)|)) = 2) := by
  refine ⟨fun Ji Ph Jh g α hPh hJh hgα hα ↦ ?_, fun Ji Ph Jh g hPh hJh hg hcl ↦ ?_,
    fun ν Tg x0 α hν hx hαT ↦ ?_, fun ν Tg x0 α hν hT hαx ↦ ?_,
    fun x Tg hd hT hx heq ↦ trace_retention hd Tg x hT hx heq, by norm_num⟩
  · have hP : 0 < Ph + Jh := by linarith
    rw [max_le_iff, sub_le_iff_le_add, div_le_iff₀ hP, div_sub' (ne_of_gt hgα),
      div_le_iff₀ hgα]
    constructor
    · rintro ⟨h1, -⟩; nlinarith
    · intro h; exact ⟨by nlinarith, hα⟩
  · have hP : 0 < Ph + Jh := by linarith
    apply max_eq_right
    rw [sub_nonpos, div_le_iff₀ hP]
    rw [div_sub' (ne_of_gt hg), div_le_iff₀ hg] at hcl
    nlinarith
  · have hpos : 0 < (Tg - x0) / (Tg - α) := div_pos (by linarith) (by linarith)
    rw [show -ν * ((1 / ν) * Real.log ((Tg - x0) / (Tg - α))) =
      -Real.log ((Tg - x0) / (Tg - α)) by field_simp, Real.exp_neg, Real.exp_log hpos]
    have : Tg - α ≠ 0 := by linarith
    have : Tg - x0 ≠ 0 := by linarith
    field_simp
    ring
  · have hpos : 0 < (x0 - Tg) / (α - Tg) := div_pos (by linarith) (by linarith)
    rw [show -ν * ((1 / ν) * Real.log ((x0 - Tg) / (α - Tg))) =
      -Real.log ((x0 - Tg) / (α - Tg)) by field_simp, Real.exp_neg, Real.exp_log hpos]
    have : α - Tg ≠ 0 := by linarith
    have : x0 - Tg ≠ 0 := by linarith
    field_simp
    ring

/-- 13.18 clause 11; ORDER O27. Value moving with the endogenous presence of one credited content
(gain, attention and acts moving: the presence depends on the full value/attention loop); the
identity response, no other content's forecast change on [0,t]. Admission-and-adapter: a learning
application on the mind's own noise (its verified continuing reference of every draw). Own
conditions: a draw z, the hub content, element b, horizon a, t ∈ [0,H], presence bounds 0<C₋ ≤ c ≤
C₊ and delivery bounds 0 ≤ K ≤ K₊ on [0,t]. Supplied step: none; the reference. Conclusion: |v(t)| ≤
e^{ηC₊²/2}max{|v(0)|e^{−ηc(0)²/2},τK₊/C₋}: presence bounded above and away from zero and bounded
delivery bound the value despite feedback. -/
@[clause "13.18" 11]
theorem result_13_18_clause_11 (S : StateLearning Ω N n T Λ J)
    (identity_response : ∀ z, S.experiment.mind.response z = z) (z : Ω) (h : Fin N) (b : Fin n)
    (a : T) {t Cm CM KM : ℝ} (ht : 0 ≤ t) (htH : t ≤ S.horizon) (hCm : 0 < Cm)
    (one_credited : ∀ s ∈ Icc 0 t, S.run.refForecast z (Finset.univ.erase h) a b s = 0)
    (hp : ∀ s ∈ Icc 0 t, Cm ≤ S.run.refPresence z h s ∧ S.run.refPresence z h s ≤ CM)
    (hK : ∀ s ∈ Icc 0 t, 0 ≤ S.experiment.mind.drift.reward ((S.run.reference z).input s) b ∧
      S.experiment.mind.drift.reward ((S.run.reference z).input s) b ≤ KM) :
    |S.run.refValue z h b a t| ≤ Real.exp (S.experiment.mind.η b * CM ^ 2 / 2) *
      max (|S.run.refValue z h b a 0| *
          Real.exp (-(S.experiment.mind.η b * S.run.refPresence z h 0 ^ 2 / 2)))
        (S.experiment.mind.τ a * KM / Cm) :=
  ((result_13_14_clause_12 S identity_response).1 z h b a t ht htH one_credited).2.2 Cm CM KM hCm
    hp hK

/-- 13.18 clause 12 ((P7)–(P8)); ORDER O27. Value moving; presences, attention and acts held in the
named omission and recovery comparisons. Admission-free: reals (the held solution (H2)). Own
conditions as displayed. Supplied step: none; reference limits, not noisy ones. Conclusion (P7):
with one pattern F present, 𝒮=F^TF>0, χ=η𝒮/τ>0 and a changed constant delivery K̃, the explicit
v_i(t)=v⁰_i+(F_i/𝒮)(τK̃−F^Tv⁰)(1−e^{−χt}) tends to v⁰_i−F_i(F^Tv⁰)/𝒮+τK̃F_i/𝒮 (the entering contrast
perpendicular to F plus the calibrated forecast), falls, stays or rises as K̃ is below, at or above
the entering forecast rate, and reaches a relative tail ε ∈ (0,1) at t=τlog(1/ε)/(η𝒮); omission on
(𝔥,𝔭,…,𝔭) from hub value V and uncredited goods leaves the hub at Vm𝔭²/(𝔥²+m𝔭²)>0 and every good at
−V𝔥𝔭/(𝔥²+m𝔭²)<0. (P8) A good present alone at 𝔭 with delivery K recovers as
τK/𝔭+(v⁰−τK/𝔭)e^{−η𝔭²t/τ}, solving its held equation, while an absent hub keeps its value. -/
@[clause "13.18" 12]
theorem result_13_18_clause_12 :
    (∀ {Sf χ τ Kt v0i Fi P0 : ℝ}, 0 < Sf → 0 < χ →
      Tendsto (fun t ↦ v0i + Fi / Sf * (τ * Kt - P0) * (1 - Real.exp (-χ * t))) atTop
        (𝓝 (v0i - Fi * P0 / Sf + τ * Kt * Fi / Sf))) ∧
    (∀ {ε χ : ℝ}, 0 < ε → ε < 1 → 0 < χ → Real.exp (-χ * (Real.log (1 / ε) / χ)) = ε) ∧
    (∀ {m : ℕ} {V h p : ℝ}, 0 < m → 0 < p → 0 < V → 0 < h →
      let Sf := h ^ 2 + m * p ^ 2
      V - h * (h * V) / Sf = V * m * p ^ 2 / Sf ∧ 0 < V * m * p ^ 2 / Sf ∧
      0 - p * (h * V) / Sf = -(V * h * p / Sf) ∧ -(V * h * p / Sf) < 0) ∧
    (∀ {η τ p K v0 : ℝ}, 0 < τ → p ≠ 0 →
      let f := fun t ↦ τ * K / p + (v0 - τ * K / p) * Real.exp (-(η * p ^ 2 / τ) * t)
      f 0 = v0 ∧ ∀ t, HasDerivAt f (p * η * (K - p * f t / τ)) t) := by
  refine ⟨fun {Sf χ τ Kt v0i Fi P0} hS hχ ↦ ?_, fun {ε χ} hε hε1 hχ ↦ ?_,
    fun {m V h p} hm hp hV hh ↦ ?_, fun {η τ p K v0} hτ hp ↦ ?_⟩
  · have he : Tendsto (fun t ↦ Real.exp (-χ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -χ < 0))
    have := (((he.const_sub 1).const_mul (Fi / Sf * (τ * Kt - P0))).const_add v0i)
    convert this using 2
    field_simp
    ring
  · rw [show -χ * (Real.log (1 / ε) / χ) = -Real.log (1 / ε) by field_simp, Real.exp_neg,
      Real.exp_log (by positivity)]
    simp
  · intro Sf
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have hS : 0 < Sf := by positivity
    refine ⟨by field_simp; ring, by positivity, by ring, by
      have : 0 < V * h * p / Sf := by positivity
      linarith⟩
  · intro f
    refine ⟨by simp [f], fun t ↦ ?_⟩
    have h0 : HasDerivAt (fun t : ℝ ↦ -(η * p ^ 2 / τ) * t) (-(η * p ^ 2 / τ)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(η * p ^ 2 / τ))
    have := ((h0.exp).const_mul (v0 - τ * K / p)).const_add (τ * K / p)
    convert this using 1
    simp only [f]
    field_simp
    ring

/-- 13.18 clause 14 ((P9) and the price-only witness); ORDER O27. Value moving; presences, attention
and acts held in the matched two-world comparison (identical primary inputs, zero entering banks,
the repeated templates). Admission-free: the algebra of the selected banks. Own conditions: m goods,
𝔭,𝔭₀,𝔥,τ>0. Supplied step: none. Conclusion (P9): the priced world exceeds the unpriced one on the
hub by τ𝔥𝔰/𝔡 and falls short on every good by τ𝔥²𝔰/(𝔭𝔡), goods' differences surviving; with price
added and goods' presence 𝔭 against 𝔭₀ unpriced, a priced good is lower exactly when
𝔥²𝔰/𝔡>K_i(1−𝔭/𝔭₀). The witness on both sides (two goods, deliveries 1, τ=1): price drive 1/4 gives
(𝔭,𝔥)=(31/90,1/90), goods 310/107>5/2 and hub 20/107; price drive 2 gives (3/20,2/5), goods
60/137<5/2 and hub 320/137. -/
@[clause "13.18" 14]
theorem result_13_18_clause_14 :
    (∀ {m : ℕ} {p p0 h τ : ℝ}, 0 < p → 0 < p0 → 0 < h → 0 < τ → ∀ (K : Fin m → ℝ) (i : Fin m),
      hubStar m p h τ 0 K - 0 = τ * h * (∑ k, K k) / (p ^ 2 + m * h ^ 2) ∧
      goodStar m p h τ 0 K i - τ * K i / p =
        -(τ * h ^ 2 * (∑ k, K k) / (p * (p ^ 2 + m * h ^ 2))) ∧
      (goodStar m p h τ 0 K i < τ * K i / p0 ↔
        K i * (1 - p / p0) < h ^ 2 * (∑ k, K k) / (p ^ 2 + m * h ^ 2))) ∧
    ((1 / (2 + (1/4 : ℝ)) - 1/10 = 31/90 ∧ (1/4 : ℝ) / (2 + 1/4) - 1/10 = 1/90 ∧
        goodStar 2 (31/90) (1/90) 1 0 ![1, 1] 0 = 310/107 ∧
        hubStar 2 (31/90) (1/90) 1 0 ![1, 1] = 20/107 ∧ (5/2 : ℝ) < 310/107 ∧
        1 * 1 / (2/5 : ℝ) = 5/2) ∧
      (1 / (2 + (2:ℝ)) - 1/10 = 3/20 ∧ (2:ℝ) / (2 + 2) - 1/10 = 2/5 ∧
        goodStar 2 (3/20) (2/5) 1 0 ![1, 1] 0 = 60/137 ∧
        hubStar 2 (3/20) (2/5) 1 0 ![1, 1] = 320/137 ∧ (60/137 : ℝ) < 5/2)) :=
  ⟨fun hp hp0 hh hτ K i ↦ two_worlds hp hp0 hh hτ K i, price_only_witness⟩

/-- 13.18 clause 15; ORDER O27. Value moving; presences, attention and acts held in the priced
templates with a separately present social feature (presence 𝔣) in every priced context.
Admission-free: the algebra of the selected bank. Own conditions: m goods, 𝔭>0. Supplied step: none.
Conclusion: from a zero bank v_h*=τ𝔥𝔰/𝔡_soc, v_soc*=τ𝔣𝔰/𝔡_soc and v_i*=τ[K_i−(𝔥²+𝔣²)𝔰/𝔡_soc]/𝔭,
𝔡_soc=𝔭²+m(𝔥²+𝔣²), calibrate every context and keep the zero entering null contrasts: the feature
acquires credit only through its own presence and response. -/
@[clause "13.18" 15]
theorem result_13_18_clause_15 {m : ℕ} {p h f τ : ℝ} (hp : 0 < p) (K : Fin m → ℝ) :
    let d := p ^ 2 + m * (h ^ 2 + f ^ 2)
    let s := ∑ k, K k
    let vh := τ * h * s / d
    let vf := τ * f * s / d
    let v := fun i ↦ τ * (K i - (h ^ 2 + f ^ 2) * s / d) / p
    (∀ i, h * vh + f * vf + p * v i = τ * K i) ∧ f * vh - h * vf = 0 ∧
      p * vh - h * ∑ i, v i = 0 :=
  social_feature hp K

/-- 13.18 clause 16 ((P10)); ORDER O27. Every part moving (the increments include every effect of
the price presentation). Admission-free: reals. Own conditions: none. Supplied step: none.
Conclusion (P10): on a positive branch J'/P'−J/P=(PΔJ−JΔP)/(P(P+ΔP)), the useful-support versus
pool-load test; at P=1, J=1/5, g=1/10 the increments (1/5,3/10) raise the target 1/10 to 27/130
while (0,3/10) lower it to 7/130. -/
@[clause "13.18" 16]
theorem result_13_18_clause_16 :
    (∀ P Jv dJ dP : ℝ, P ≠ 0 → P + dP ≠ 0 →
      (Jv + dJ) / (P + dP) - Jv / P = (P * dJ - Jv * dP) / (P * (P + dP))) ∧
    (1/5 : ℝ) / 1 - 1/10 = 1/10 ∧ (1/5 + 1/5 : ℝ) / (1 + 3/10) - 1/10 = 27/130 ∧
      (1/5 : ℝ) / (1 + 3/10) - 1/10 = 7/130 :=
  share_test

/-! ### 13.19 -/

/-- 13.19 clause 1 ((VF1)–(VF2)); ORDER O27. Every part moving. Admission-and-adapter: experiment on
the mind's own noise and its run on the mind's own driver on every draw. Own conditions: a word w, a
declared fixed read ℓ_τb of its value coordinates (𝔉=Σ_{τ,b}ℓ_τbv_wb(τ)), t ≥ 0; for the
instantaneous part an input u, mode q, state s with positive presence c(r_w)>0 and a sign ς.
Supplied step: none. Conclusion (VF2): on the actual run of every draw, 𝔉(t)−𝔉(0)=𝒢(t)+𝒩(t),
𝒢(t)=∫_0^tc(r_w)Σ_{τ,b}ℓ_τbη_bk_b(δ(τ))ds the systematic change and 𝒩(t)=Σ_{τ,b}ℓ_τb𝒩_wbτ(t) the
run's own accumulated value innovations (zero at the start); the endpoint weakens, balances or
strengthens exactly as 𝒢+𝒩 is negative, zero or positive. At a state with c(r_w)>0 the drift of
ςv_wb(τ) is positive (negative) exactly when ςk_b(δ(τ)) is: the fear direction of one element is the
sign of ςk_b(δ), whatever the other elements do. -/
theorem result_13_19_clause_1 (E : StateExperiment Ω N n T Λ J) :
    (∀ (z : Ω) (t : ℝ), 0 ≤ t → ∀ (w : Fin N) (ℓ : T → Fin n → ℝ),
      let G := E.own.data.toPhysicalNoiseData.globalData z
      let Fr := fun s ↦ ∑ a, ∑ b, ℓ a b * mindValue (G.state s) w b a
      let Gz := ∫ s in (0:ℝ)..t, E.mind.presence (mindTrace (G.state s) w) *
        ∑ a, ∑ b, ℓ a b * (E.mind.η b *
          E.mind.response (assembledResidual E.mind.drift (G.input s) (G.state s) a) b)
      let Nz := ∑ a, ∑ b, ℓ a b * G.driver t.toNNReal (.inr (.inr (.inl (w, b, a))))
      Fr t - Fr 0 = Gz + Nz ∧ (Fr t < Fr 0 ↔ Gz + Nz < 0) ∧ (Fr t = Fr 0 ↔ Gz + Nz = 0) ∧
        (Fr 0 < Fr t ↔ 0 < Gz + Nz)) ∧
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (w : Fin N) (b : Fin n) (a : T) (ς : ℝ),
      0 < E.mind.presence (mindTrace s w) →
      (0 < ς * assembledDrift E.mind.drift u q s (.inr (.inr (.inl (w, b, a)))) ↔
        0 < ς * E.mind.response (assembledResidual E.mind.drift u s a) b) ∧
      (ς * assembledDrift E.mind.drift u q s (.inr (.inr (.inl (w, b, a)))) < 0 ↔
        ς * E.mind.response (assembledResidual E.mind.drift u s a) b < 0)) := by
  refine ⟨fun z t ht w ℓ ↦ ?_, fun u q s w b a ς hpos ↦ ?_⟩
  · intro G Fr Gz Nz
    have h : Fr t - Fr 0 = Gz + Nz := actual_read_accounting G t ht w ℓ
    refine ⟨h, ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩,
      ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩, ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩⟩
  · have hpη : 0 < E.mind.presence (mindTrace s w) * E.mind.η b :=
      mul_pos hpos (E.admission.learning_positive b)
    obtain ⟨hp, hη, hr, -⟩ := instance_drift_fields E.mind
    rw [valueDrift_eq, hp, hη, hr]
    set R := E.mind.response (assembledResidual E.mind.drift u s a) b
    have e : ς * (E.mind.presence (mindTrace s w) * E.mind.η b * R) =
        E.mind.presence (mindTrace s w) * E.mind.η b * (ς * R) := by ring
    rw [e]
    refine ⟨mul_pos_iff_of_pos_left hpη, fun h1 ↦ ?_, fun h1 ↦ mul_neg_of_pos_of_neg hpη h1⟩
    by_contra hc; push Not at hc
    have := mul_nonneg hpη.le hc; linarith

/-- 13.19 clause 2 ((VF3)); ORDER O27. Every part moving; the identity response on the element under
discussion only (`identity_response`, k_b(δ)=δ_b; the other elements' responses are unrestricted).
Admission: an admitted instance I. Own conditions: an input u with no primary delivery on element b,
a mode q, a state s, the word w, a horizon τ and a sign ς (𝔉=ςv_wb(τ)). Supplied step: none.
Conclusion (VF3): the systematic fear rate is ς·b^v_wbτ=ςη_bc_w[𝒥_b−Π_b/τ]=η_bc_w[𝒽_w𝔉+ς𝒥_{−w,b}],
𝒥_b=Σ_jċ_jv_jb, Π_b=Σ_jc_jv_jb, 𝒽_j=ċ_j−c_j/τ, 𝒥_{−w,b}=Σ_{j≠w}𝒽_jv_jb with every other value and
presence current; at c_w>0 it is negative exactly when 𝒽_w𝔉+ς𝒥_{−w,b}<0 (correction) and positive
exactly when it is >0 (reinforcement); at c_w=0 it is zero. The strict example (linear presence,
λ=τ=1, r_w=1/10, v_wb=1, |𝒥_{−w,b}|<1/20, ċ_w=x_w−r_w): x_w=3/10 gives a rate above η_b/200,
x_w=1/10 one below −η_b/200. -/
theorem result_13_19_clause_2 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (b : Fin n) (identity_response : ∀ δ : Fin n → ℝ, I.response δ b = δ b) :
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (w : Fin N) (a : T) (ς : ℝ),
      I.drift.reward u b = 0 →
      let c := fun j ↦ I.presence (mindTrace s j)
      let dc := fun j ↦ assembledPresenceRate I.drift s j
      let h := fun j ↦ dc j - c j / I.τ a
      let Jo := ∑ j ∈ Finset.univ.erase w, h j * mindValue s j b a
      let Fz := ς * mindValue s w b a
      let rate := ς * assembledDrift I.drift u q s (.inr (.inr (.inl (w, b, a))))
      rate = ς * I.η b * c w *
          ((∑ j, dc j * mindValue s j b a) - (∑ j, c j * mindValue s j b a) / I.τ a) ∧
        rate = I.η b * c w * (h w * Fz + ς * Jo) ∧
        (0 < c w → (rate < 0 ↔ h w * Fz + ς * Jo < 0) ∧ (0 < rate ↔ 0 < h w * Fz + ς * Jo)) ∧
        (c w = 0 → rate = 0)) ∧
    (∀ η Jo : ℝ, 0 < η → |Jo| < 1/20 →
      η / 200 < η * (1/10) * (((3/10 - 1/10) - 1/10 / 1) * 1 + Jo) ∧
      η * (1/10) * (((1/10 - 1/10) - 1/10 / 1) * 1 + Jo) < -(η / 200)) := by
  refine ⟨fun u q s w a ς h0 ↦ ?_, fun η Jo hη hJ ↦ ?_⟩
  · intro c dc h Jo Fz rate
    have hsum : ∑ j, h j * mindValue s j b a =
        (∑ j, dc j * mindValue s j b a) - (∑ j, c j * mindValue s j b a) / I.τ a := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [h]; ring
    have hsplit : ∑ j, h j * mindValue s j b a = h w * mindValue s w b a + Jo :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ w)).symm
    have hd : assembledDrift I.drift u q s (.inr (.inr (.inl (w, b, a)))) =
        c w * I.η b * ∑ j, h j * mindValue s j b a := by
      rw [valueDrift_eq]
      change I.presence _ * I.η b * I.response _ b = _
      rw [identity_response]
      change _ * _ * (I.drift.reward u b + _) = _
      rw [h0, zero_add]
      rfl
    have hr1 : rate = ς * I.η b * c w *
        ((∑ j, dc j * mindValue s j b a) - (∑ j, c j * mindValue s j b a) / I.τ a) := by
      simp only [rate]; rw [hd, hsum]; ring
    have hr2 : rate = I.η b * c w * (h w * Fz + ς * Jo) := by
      simp only [rate, Fz]; rw [hd, hsplit]; ring
    refine ⟨hr1, hr2, fun hc ↦ ?_, fun hc ↦ by rw [hr2, hc, mul_zero, zero_mul]⟩
    have hηc : 0 < I.η b * c w := mul_pos (A.learning_positive b) hc
    rw [hr2]
    refine ⟨⟨fun h1 ↦ ?_, fun h1 ↦ mul_neg_of_pos_of_neg hηc h1⟩, mul_pos_iff_of_pos_left hηc⟩
    by_contra hn; push Not at hn
    have := mul_nonneg hηc.le hn; linarith
  · obtain ⟨h1, h2⟩ := abs_lt.mp hJ
    constructor <;> nlinarith

/-- 13.19 clause 3 ((VF4)–(VF5)); ORDER O27. Every part moving; the identity response on the element
under discussion only (`identity_response`). Admission-and-adapter: a learning application on the
mind's own noise: for (VF4) the experiment's run on the mind's own driver on every draw, for (VF5)
its verified continuing (full-learning) reference of every draw. Own conditions: the word w, element
b, horizon τ, a sign ς (𝔉=ςv_wb(τ)), t ≥ 0 (t ≤ H on the reference), no primary delivery to element
b on [0,t] (`no_delivery`). Supplied step: none. Conclusion (VF4): on the actual run,
𝔉(t)=e^{𝓛(t)}[𝔉(0)+ςη_b∫_0^te^{−𝓛}c_w𝒥_{−w,b}+ς𝒩̃(t)], 𝓛=η_b[c_w²−c_w(0)²]/2−(η_b/τ)∫_0^tc_w²,
𝒥_{−w,b}=Σ_{j≠w}(ċ_j−c_j/τ)v_jb the other contents' current, learning forecast and
𝒩̃(t)=e^{−𝓛(t)}𝒩(t)−∫_0^te^{−𝓛}μ𝒩, μ=−η_bc_w(ċ_w−c_w/τ), the integration-by-parts value of the
transformed innovation ∫_0^te^{−𝓛}d𝒩 (adapted integrand); and 𝔉(t) is below, equal to or above 𝔉(0)
exactly as ςη_b∫e^{−𝓛}c_w𝒥_{−w,b}+ς𝒩̃ is below, equal to or above [e^{−𝓛(t)}−1]𝔉(0). (VF5) On the
reference, with every endogenous quantity its own, the same identity holds without 𝒩̃, and
weakening, balance and strengthening are exactly ςη_b∫_0^te^{−𝓛}c_w𝒥_{−w,b} <, = or >
[e^{−𝓛(t)}−1]𝔉(0). -/
theorem result_13_19_clause_3 (S : StateLearning Ω N n T Λ J) (w : Fin N) (b : Fin n) (a : T)
    (identity_response : ∀ δ : Fin n → ℝ, S.experiment.mind.response δ b = δ b) (ς : ℝ) :
    (∀ (z : Ω) {t : ℝ}, 0 ≤ t →
      let G := S.experiment.own.data.toPhysicalNoiseData.globalData z
      (∀ s ∈ Icc 0 t, S.experiment.mind.drift.reward (G.input s) b = 0) →
      let η := S.experiment.mind.η b
      let τ := S.experiment.mind.τ a
      let p := fun s ↦ S.experiment.mind.presence (mindTrace (G.state s) w)
      let pr := fun s ↦ assembledPresenceRate S.experiment.mind.drift (G.state s) w
      let Jo := fun s ↦ ∑ j ∈ Finset.univ.erase w,
        (assembledPresenceRate S.experiment.mind.drift (G.state s) j -
          S.experiment.mind.presence (mindTrace (G.state s) j) / τ) * mindValue (G.state s) j b a
      let 𝓛 := fun s ↦ η * (p s ^ 2 - p 0 ^ 2) / 2 - η / τ * ∫ u in (0:ℝ)..s, p u ^ 2
      let μ := fun s ↦ -(η * p s * (pr s - p s / τ))
      let ξ := fun s : ℝ ↦ G.driver s.toNNReal (.inr (.inr (.inl (w, b, a))))
      let Nt := Real.exp (-𝓛 t) * ξ t - ∫ s in (0:ℝ)..t, Real.exp (-𝓛 s) * μ s * ξ s
      let Fo := ς * ∫ s in (0:ℝ)..t, Real.exp (-𝓛 s) * (η * p s * Jo s)
      let F0 := ς * mindValue (G.state 0) w b a
      let Ft := ς * mindValue (G.state t) w b a
      Ft = Real.exp (𝓛 t) * (F0 + (Fo + ς * Nt)) ∧
        (Ft < F0 ↔ Fo + ς * Nt < (Real.exp (-𝓛 t) - 1) * F0) ∧
        (Ft = F0 ↔ Fo + ς * Nt = (Real.exp (-𝓛 t) - 1) * F0) ∧
        (F0 < Ft ↔ (Real.exp (-𝓛 t) - 1) * F0 < Fo + ς * Nt)) ∧
    (∀ (z : Ω) {t : ℝ}, 0 ≤ t → t ≤ S.horizon →
      (∀ s ∈ Icc 0 t, S.experiment.mind.drift.reward ((S.run.reference z).input s) b = 0) →
      let η := S.experiment.mind.η b
      let τ := S.experiment.mind.τ a
      let p := fun s ↦ S.run.refPresence z w s
      let 𝓛 := fun s ↦ η * (p s ^ 2 - p 0 ^ 2) / 2 - η / τ * ∫ u in (0:ℝ)..s, p u ^ 2
      let Fo := ς * ∫ s in (0:ℝ)..t,
        Real.exp (-𝓛 s) * (η * p s * S.run.refForecast z (Finset.univ.erase w) a b s)
      let F0 := ς * S.run.refValue z w b a 0
      let Ft := ς * S.run.refValue z w b a t
      Ft = Real.exp (𝓛 t) * (F0 + Fo) ∧ (Ft < F0 ↔ Fo < (Real.exp (-𝓛 t) - 1) * F0) ∧
        (Ft = F0 ↔ Fo = (Real.exp (-𝓛 t) - 1) * F0) ∧
        (F0 < Ft ↔ (Real.exp (-𝓛 t) - 1) * F0 < Fo)) := by
  have hc : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt S.run.data.toPhysicalNoiseData.data.presence
      (presenceDifferential S.run.data.toPhysicalNoiseData.data r) {r | 0 ≤ r} r :=
    fun r hr ↦ canonicalPresence_hasFDeriv S.experiment.mind.drift
      S.experiment.admission.presence_differentiable r hr
  refine ⟨fun z t ht ↦ ?_, fun z t ht htH nd ↦ ?_⟩
  · intro G nd η τ p pr Jo 𝓛 μ ξ Nt Fo F0 Ft
    have hcG : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt G.data.presence
        (presenceDifferential G.data r) {r | 0 ≤ r} r :=
      fun r hr ↦ canonicalPresence_hasFDeriv S.experiment.mind.drift
        S.experiment.admission.presence_differentiable r hr
    have h : mindValue (G.state t) w b a = Real.exp (𝓛 t) * (mindValue (G.state 0) w b a +
        (∫ s in (0:ℝ)..t, Real.exp (-𝓛 s) * (η * p s * Jo s)) + Nt) :=
      actual_integrating_factor G hcG w b a identity_response ht nd
    have hF : Ft = Real.exp (𝓛 t) * (F0 + (Fo + ς * Nt)) := by
      simp only [Ft, F0, Fo]; rw [h]; ring
    exact ⟨hF, endpoint_tests hF⟩
  · intro η τ p 𝓛 Fo F0 Ft
    have h : S.run.refValue z w b a t = Real.exp (𝓛 t) * (S.run.refValue z w b a 0 +
        ∫ s in (0:ℝ)..t, Real.exp (-𝓛 s) * (η * p s *
          (S.experiment.mind.drift.reward ((S.run.reference z).input s) b +
            S.run.refForecast z (Finset.univ.erase w) a b s))) :=
      reference_integrating_factor S.run z w b a identity_response hc ht htH
    have hI : (∫ s in (0:ℝ)..t, Real.exp (-𝓛 s) * (η * p s *
        (S.experiment.mind.drift.reward ((S.run.reference z).input s) b +
          S.run.refForecast z (Finset.univ.erase w) a b s))) =
        ∫ s in (0:ℝ)..t, Real.exp (-𝓛 s) * (η * p s *
          S.run.refForecast z (Finset.univ.erase w) a b s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht] at hs; simp only [nd s hs, zero_add]
    rw [hI] at h
    have hF : Ft = Real.exp (𝓛 t) * (F0 + Fo) := by
      simp only [Ft, F0, Fo]; rw [h]; ring
    exact ⟨hF, endpoint_tests hF⟩


/-- 13.19 clause 4 ((VF6)); ORDER O27. Value moving with the endogenous presence of the word (gain,
attention and acts moving: the presence is the reference's own); the identity response on element b
only; no other content's forecast on [0,H] (`one_content`, one contribution to this element's
forecast). Admission-and-adapter: a learning application on the mind's own noise (its verified
continuing reference of every draw). Own conditions: a draw z, the word w, element b, horizon τ, H ≤
the run's horizon, no primary delivery to b on [0,H]. Supplied step: none; the reference. Conclusion
(VF6): v(t)=e^{𝓛(t)}v(0), 𝓛=η_b[c(t)²−c(0)²]/2−(η_b/τ)ℋ(t), ℋ=∫_0^tc²; for an entering fear ς with
ςv(0)>0 the sign is retained and the fear weakens exactly when c(t)²−c(0)²<(2/τ)ℋ(t), strengthens
exactly when the reverse strict inequality holds, and equal presence with positive exposure weakens
it whichever sign v carries; between examination endpoints t₁ ≤ t₂ the factors multiply,
v(t₂)=e^{η_b[c(t₂)²−c(t₁)²]/2−(η_b/τ)∫_{t₁}^{t₂}c²}v(t₁); and along any presence path with bounded
value and bounded derivative whose exposure is unbounded the factor e^{𝓛(t)} tends to 0 (the
isolated magnitude tends to zero; repetition alone does not supply the exposure). -/
theorem result_13_19_clause_4 (S : StateLearning Ω N n T Λ J) (z : Ω) (w : Fin N) (b : Fin n)
    (a : T) (identity_response : ∀ δ : Fin n → ℝ, S.experiment.mind.response δ b = δ b) {H : ℝ}
    (hH : H ≤ S.horizon)
    (no_delivery : ∀ s ∈ Icc 0 H,
      S.experiment.mind.drift.reward ((S.run.reference z).input s) b = 0)
    (one_content : ∀ s ∈ Icc 0 H, S.run.refForecast z (Finset.univ.erase w) a b s = 0) :
    let η := S.experiment.mind.η b
    let τ := S.experiment.mind.τ a
    let p := fun s ↦ S.run.refPresence z w s
    let 𝓛 := fun s ↦ η * (p s ^ 2 - p 0 ^ 2) / 2 - η / τ * ∫ u in (0:ℝ)..s, p u ^ 2
    (∀ t ∈ Icc 0 H, S.run.refValue z w b a t = Real.exp (𝓛 t) * S.run.refValue z w b a 0) ∧
    (∀ t ∈ Icc 0 H, ∀ ς : ℝ, 0 < ς * S.run.refValue z w b a 0 →
      0 < ς * S.run.refValue z w b a t ∧
      (ς * S.run.refValue z w b a t < ς * S.run.refValue z w b a 0 ↔
        p t ^ 2 - p 0 ^ 2 < 2 / τ * ∫ u in (0:ℝ)..t, p u ^ 2) ∧
      (ς * S.run.refValue z w b a 0 < ς * S.run.refValue z w b a t ↔
        2 / τ * ∫ u in (0:ℝ)..t, p u ^ 2 < p t ^ 2 - p 0 ^ 2) ∧
      (p t = p 0 → 0 < ∫ u in (0:ℝ)..t, p u ^ 2 →
        ς * S.run.refValue z w b a t < ς * S.run.refValue z w b a 0)) ∧
    (∀ t1 t2, 0 ≤ t1 → t1 ≤ t2 → t2 ≤ H → S.run.refValue z w b a t2 =
      Real.exp (η * (p t2 ^ 2 - p t1 ^ 2) / 2 - η / τ * ∫ u in t1..t2, p u ^ 2) *
        S.run.refValue z w b a t1) ∧
    (∀ {Cmax Dmax : ℝ} {Cp Dp : ℝ → ℝ}, (∀ s, 0 ≤ s → HasDerivAt Cp (Dp s) s) →
      (∀ s, 0 ≤ s → |Dp s| ≤ Dmax) → (∀ s, 0 ≤ s → |Cp s| ≤ Cmax) →
      Tendsto (fun t ↦ ∫ u in (0:ℝ)..t, Cp u ^ 2) atTop atTop →
      Tendsto (fun t ↦ Real.exp (η * (Cp t ^ 2 - Cp 0 ^ 2) / 2 - η / τ * ∫ u in (0:ℝ)..t, Cp u ^ 2))
        atTop (𝓝 0)) := by
  intro η τ p 𝓛
  have hη : 0 < η := S.experiment.admission.learning_positive b
  have hτ : 0 < τ := S.experiment.admission.horizon_positive a
  have hc : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt S.run.data.toPhysicalNoiseData.data.presence
      (presenceDifferential S.run.data.toPhysicalNoiseData.data r) {r | 0 ≤ r} r :=
    fun r hr ↦ canonicalPresence_hasFDeriv S.experiment.mind.drift
      S.experiment.admission.presence_differentiable r hr
  have hform : ∀ t ∈ Icc 0 H,
      S.run.refValue z w b a t = Real.exp (𝓛 t) * S.run.refValue z w b a 0 := by
    intro t ht
    have h : S.run.refValue z w b a t = Real.exp (𝓛 t) * (S.run.refValue z w b a 0 +
        ∫ s in (0:ℝ)..t, Real.exp (-𝓛 s) * (η * p s *
          (S.experiment.mind.drift.reward ((S.run.reference z).input s) b +
            S.run.refForecast z (Finset.univ.erase w) a b s))) :=
      reference_integrating_factor S.run z w b a identity_response hc ht.1 (ht.2.trans hH)
    have h0 : (∫ s in (0:ℝ)..t, Real.exp (-𝓛 s) * (η * p s *
        (S.experiment.mind.drift.reward ((S.run.reference z).input s) b +
          S.run.refForecast z (Finset.univ.erase w) a b s))) = ∫ _ in (0:ℝ)..t, (0:ℝ) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs
        have hs' : s ∈ Icc 0 H := ⟨hs.1, hs.2.trans ht.2⟩
        simp only [no_delivery s hs', one_content s hs', add_zero, mul_zero]
    rw [h, h0, intervalIntegral.integral_zero, add_zero]
  have hpc : Continuous p := (learningRun_presence_continuous S.run z w).1
  have hsq : ∀ t1 t2, IntervalIntegrable (fun u ↦ p u ^ 2) volume t1 t2 :=
    fun _ _ ↦ (hpc.pow 2).intervalIntegrable _ _
  refine ⟨hform, fun t ht ς hς ↦ ?_, fun t1 t2 h1 h12 h2 ↦ ?_, fun hder hD hC hinf ↦
    (exposure_limits hη hτ hder hD hC).1 hinf⟩
  · have e : ς * S.run.refValue z w b a t = Real.exp (𝓛 t) * (ς * S.run.refValue z w b a 0) := by
      rw [hform t ht]; ring
    have hL : 𝓛 t = η / 2 * ((p t ^ 2 - p 0 ^ 2) - 2 / τ * ∫ u in (0:ℝ)..t, p u ^ 2) := by
      simp only [𝓛]; ring
    have hη2 : 0 < η / 2 := by positivity
    have he := Real.exp_pos (𝓛 t)
    rw [e]
    refine ⟨mul_pos he hς, ⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun hp0 hH0 ↦ ?_⟩
    · have h1 : Real.exp (𝓛 t) < 1 := by
        by_contra hc'; push Not at hc'; nlinarith
      have h2 : 𝓛 t < 0 := Real.exp_lt_one_iff.1 h1
      rw [hL] at h2
      by_contra hc'; push Not at hc'
      have := mul_nonneg hη2.le (sub_nonneg.mpr hc'); linarith
    · have h2 : 𝓛 t < 0 := by rw [hL]; exact mul_neg_of_pos_of_neg hη2 (by linarith)
      have h1 : Real.exp (𝓛 t) < 1 := Real.exp_lt_one_iff.2 h2
      nlinarith
    · have h1 : 1 < Real.exp (𝓛 t) := by
        by_contra hc'; push Not at hc'; nlinarith
      have h2 : 0 < 𝓛 t := Real.one_lt_exp_iff.1 h1
      rw [hL] at h2
      have := (mul_pos_iff_of_pos_left hη2).mp h2; linarith
    · have h2 : 0 < 𝓛 t := by rw [hL]; exact mul_pos hη2 (by linarith)
      have h1 : 1 < Real.exp (𝓛 t) := Real.one_lt_exp_iff.2 h2
      nlinarith
    · have h2 : 𝓛 t < 0 := by
        rw [hL, hp0, sub_self, zero_sub]
        exact mul_neg_of_pos_of_neg hη2 (neg_neg_of_pos (by positivity))
      have h1 : Real.exp (𝓛 t) < 1 := Real.exp_lt_one_iff.2 h2
      nlinarith
  · rw [hform t2 ⟨h1.trans h12, h2⟩, hform t1 ⟨h1, h12.trans h2⟩, ← mul_assoc, ← Real.exp_add]
    congr 2
    have hsplit := intervalIntegral.integral_interval_sub_left (hsq 0 t2) (hsq 0 t1)
    simp only [𝓛]
    rw [← hsplit]
    ring

/-- 13.19 clause 5 ((VF7)); ORDER O27. Value moving; presences, attention and acts held in the named
held-presence, identity-response, noise-free comparison (`held`, `held_rate`: every content at a
fixed presence vector F, 𝒮=ΣF_j²>0), no primary delivery to element b. Admission: an admitted
instance I. Own conditions: a value comparison C of I at horizon τ, t ≥ 0. Supplied step: none;
noise-free. Conclusion (VF7): Π_b(t)=Π_b(0)e^{−η_b𝒮t/τ} and
v_ib(t)=v_ib(0)−(F_i/𝒮)Π_b(0)(1−e^{−η_b𝒮t/τ}); for F_i>0 and t>0 the fear read ςv_ib increases
exactly when ςΠ_b(0)<0, so even at steady presence a coordinate need not approach its own zero. The
example F=(1/5,1/10), v_b(0)=(1,−1): the forecast is 1/10, 𝒮=1/20, the first value falls by
(2/5)(1−e^{−χt}) and the second by (1/5)(1−e^{−χt}) (more negative, strengthening its negative-coded
fear); exchanging the signs gives the forecast −1/10, under which the positive second value rises.
-/
theorem result_13_19_clause_5 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I) {a : T}
    (C : ValueComparison I a) (identity_response : ∀ z, I.response z = z) (F : Fin N → ℝ)
    (b : Fin n) {t : ℝ} (ht : 0 ≤ t)
    (held : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path w) j) = F j)
    (held_rate : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C.path w) j = 0)
    (hS : 0 < ∑ j, F j ^ 2) (no_delivery : ∀ w ∈ Icc 0 t, I.drift.reward (C.input w) b = 0) :
    let S := ∑ j, F j ^ 2
    let χ := I.η b * S / I.τ a
    let P0 := C.forecast F b 0
    C.forecast F b t = P0 * Real.exp (-χ * t) ∧
    (∀ i, mindValue (C.path t) i b a =
      mindValue (C.path 0) i b a - F i / S * P0 * (1 - Real.exp (-χ * t))) ∧
    (∀ i (ς : ℝ), 0 < F i → 0 < t →
      (ς * mindValue (C.path 0) i b a < ς * mindValue (C.path t) i b a ↔ ς * P0 < 0)) ∧
    ((1/5 : ℝ) * 1 + 1/10 * (-1) = 1/10 ∧ (1/5 : ℝ) ^ 2 + (1/10) ^ 2 = 1/20 ∧
      (1/5 : ℝ) / (1/20) * (1/10) = 2/5 ∧ (1/10 : ℝ) / (1/20) * (1/10) = 1/5 ∧
      (1/5 : ℝ) * (-1) + 1/10 * 1 = -(1/10)) := by
  intro S χ P0
  have hKi : IntervalIntegrable (fun w ↦ I.drift.reward (C.input w) b) volume 0 t :=
    (intervalIntegrable_const (c := (0:ℝ))).congr (fun w hw ↦ by
      rw [uIoc_of_le ht] at hw; rw [no_delivery w ⟨hw.1.le, hw.2⟩])
  obtain ⟨h1, h2⟩ := C.held identity_response F b ht held held_rate hS.ne' hKi
  have hτ := A.horizon_positive a
  have hF : C.forecast F b t = P0 * Real.exp (-χ * t) := by
    rw [h2, intervalIntegral.integral_congr (g := fun _ ↦ (0:ℝ)) (fun w hw ↦ by
        rw [uIcc_of_le ht] at hw; simp only [no_delivery w hw, mul_zero]),
      intervalIntegral.integral_zero, mul_zero, add_zero]
    simp only [P0, χ, S]; ring
  have hv : ∀ i, mindValue (C.path t) i b a =
      mindValue (C.path 0) i b a - F i / S * P0 * (1 - Real.exp (-χ * t)) := by
    intro i; rw [h1 i, hF]; ring
  refine ⟨hF, hv, fun i ς hFi htp ↦ ?_, by norm_num⟩
  have hχ : 0 < χ := by have := A.learning_positive b; positivity
  have he : 0 < 1 - Real.exp (-χ * t) := by
    have : Real.exp (-χ * t) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    linarith
  have hc : 0 < F i / S * (1 - Real.exp (-χ * t)) := by positivity
  have e : ς * mindValue (C.path t) i b a - ς * mindValue (C.path 0) i b a =
      F i / S * (1 - Real.exp (-χ * t)) * -(ς * P0) := by rw [hv i]; ring
  constructor
  · intro h
    have : 0 < F i / S * (1 - Real.exp (-χ * t)) * -(ς * P0) := by linarith
    have := (mul_pos_iff_of_pos_left hc).mp this; linarith
  · intro h
    have : 0 < F i / S * (1 - Real.exp (-χ * t)) * -(ς * P0) := mul_pos hc (by linarith)
    linarith


/-- 13.19 clause 6 ((VF8) and the determinate local directions); ORDER O27. Every part moving for
the balance; the remaining displayed arguments fixed for each local direction. Admission: an
admitted instance I (positive gain, positive value rates, 0<β<1, positive horizons). Own conditions:
an input u with no primary delivery, a mode q, a state s. Supplied step: none; noise-free, a balance
condition, not a mode that is shown to exist or to attract. Conclusion (VF8): the complete drift
vanishes exactly when x_i=𝒯_i, every trace equals its activity, every structural bracket
(1−β)c_j(e_i−Σ_ℓW_iℓx_ℓ)+βx_i(c_j−W_ij) vanishes and c_i·k(−Π(τ)/τ)=0 for every content and horizon
(the gain M>0 cancels); an active receiver's row is then exactly
W_ij=[(1−β)e_i+βx_i]c_j/[βx_i+(1−β)Σ_ℓc_ℓx_ℓ]; at a state with no presence rate and some positive
presence the value condition is k(−Π/τ)=0, and when k vanishes only at zero it is Π=0 on every
element: several present values can cancel ((1,1)·(1,−1)=0) while an isolated present content's
value is forced to zero. Locally, on the identity element the fear rate ςη_bc(𝒥_b−Π_b/τ) has
derivative ςη_bc in 𝒥_b, −ςη_bc/τ in Π_b and ςη_bcΠ_b/τ² in τ. At a handoff the share change is
(𝒫Δ_j−ψ_jΔ𝒫)/(𝒫𝒫'), the receiving numerator (𝒫−ψ_i)Δ_i−ψ_iΔ_ℓ ≥ 0, the departing one
(𝒫−ψ_ℓ)Δ_ℓ−ψ_ℓΔ_i ≤ 0, and [·−g]_+ keeps weak directions. The example: D=u(1+q)+q with u=(3,1,1),
q:(1,0,0)→(0,1,0) changes the transformed inputs (7,1,1)→(3,3,1), the pool 10→8 (σ=1), the receiving
share 1/10→3/8, the departing 7/10→3/8, the third target 9/100→23/200 (up 1/40, g=1/100); a retained
pulse gives pool 12 and third target 11/150 (down 1/60); at x=(1/5,2/5,1/10), α=1/20, ι=3/10 only
content 2 qualifies. -/
theorem result_13_19_clause_6 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I) :
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ), (∀ b, I.drift.reward u b = 0) →
      (assembledDrift I.drift u q s = 0 ↔
        (∀ i, mindActivity s i = normalizedTarget I.activity.σ I.activity.g
          (assembledInputs I.drift u q s) i) ∧
        (∀ i l, mindTrace s i l = mindActivity s i) ∧
        (∀ i j, structuralBracket I.drift u q s i j = 0) ∧
        (∀ i b a, I.presence (mindTrace s i) * I.response (fun b' ↦
          -∑ j, I.presence (mindTrace s j) / I.τ a * mindValue s j b' a) b = 0))) ∧
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ), PhysicalMindState s → ∀ i,
      0 < mindActivity s i → ((∀ j, structuralBracket I.drift u q s i j = 0) ↔
        ∀ j, mindRelation s i j = ((1 - I.β) * I.drive (u i) (q i) (mindValue s i) +
          I.β * mindActivity s i) / (I.β * mindActivity s i + (1 - I.β) * presenceLoad I.drift s) *
            I.presence (mindTrace s j))) ∧
    (∀ (u : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (a : T) (i : Fin N),
      (∀ b, I.drift.reward u b = 0) → (∀ j, assembledPresenceRate I.drift s j = 0) →
      0 < I.presence (mindTrace s i) →
      ((∀ b, I.presence (mindTrace s i) * I.response (assembledResidual I.drift u s a) b = 0) ↔
        I.response (assembledResidual I.drift u s a) = 0) ∧
      ((∀ z, I.response z = 0 → z = 0) → (∀ y, y = 0 → I.response y = 0) →
        ((∀ b, I.presence (mindTrace s i) * I.response (assembledResidual I.drift u s a) b = 0) ↔
          ∀ b, ∑ j, I.presence (mindTrace s j) * mindValue s j b a = 0))) ∧
    ((1 : ℝ) * 1 + 1 * (-1) = 0 ∧ ∀ c v : ℝ, c ≠ 0 → c * v = 0 → v = 0) ∧
    (∀ ς η c τ P Jb : ℝ,
      HasDerivAt (fun x ↦ ς * η * c * (x - P / τ)) (ς * η * c) Jb ∧
      HasDerivAt (fun y ↦ ς * η * c * (Jb - y / τ)) (-(ς * η * c / τ)) P ∧
      (τ ≠ 0 → HasDerivAt (fun r ↦ ς * η * c * (Jb - P / r)) (ς * η * c * P / τ ^ 2) τ)) ∧
    (∀ P Pp ψ ψp : ℝ, P ≠ 0 → Pp ≠ 0 →
      ψp / Pp - ψ / P = (P * (ψp - ψ) - ψ * (Pp - P)) / (P * Pp)) ∧
    (∀ P ψi ψl Δi Δl : ℝ, 0 ≤ ψi → 0 ≤ ψl → ψi ≤ P → ψl ≤ P → 0 ≤ Δi → Δl ≤ 0 →
      0 ≤ (P - ψi) * Δi - ψi * Δl ∧ (P - ψl) * Δl - ψl * Δi ≤ 0) ∧
    (∀ x y g : ℝ, x ≤ y → max (x - g) 0 ≤ max (y - g) 0) ∧
    ((3:ℝ) * (1 + 1) + 1 = 7 ∧ (1:ℝ) * (1 + 0) + 0 = 1 ∧ (3:ℝ) * (1 + 0) + 0 = 3 ∧
      (1:ℝ) * (1 + 1) + 1 = 3 ∧ (1:ℝ) + (7 + 1 + 1) = 10 ∧ (1:ℝ) + (3 + 3 + 1) = 8 ∧
      (1:ℝ) / 10 < 3 / 8 ∧ (3:ℝ) / 8 < 7 / 10 ∧ (1:ℝ) / 10 - 1 / 100 = 9 / 100 ∧
      (1:ℝ) / 8 - 1 / 100 = 23 / 200 ∧ (23:ℝ) / 200 - 9 / 100 = 1 / 40 ∧
      (1:ℝ) + (7 + 3 + 1) = 12 ∧ (1:ℝ) / 12 - 1 / 100 = 11 / 150 ∧ (9:ℝ) / 100 - 11 / 150 = 1 / 60 ∧
      (1:ℝ) / 20 ≤ 1 / 10 ∧ (1:ℝ) / 5 < 3 / 10 ∧ (3:ℝ) / 10 ≤ 2 / 5 ∧ (1:ℝ) / 10 < 3 / 10) := by
  refine ⟨fun u q s h0 ↦ (drift_zero_iff A u q s).trans (by simp only [h0, zero_sub]),
    fun u q s hs i hx ↦ ?_, fun u s a i h0 hrate hpos ↦ ?_, ⟨by norm_num, fun c v hc h ↦
      (mul_eq_zero.mp h).resolve_left hc⟩, fun ς η c τ P Jb ↦ ⟨?_, ?_, fun hτ ↦ ?_⟩,
    fun P Pp ψ ψp hP hPp ↦ by field_simp; ring, fun P ψi ψl Δi Δl h1 h2 h3 h4 h5 h6 ↦
      ⟨by nlinarith, by nlinarith⟩, fun x y g h ↦ max_le_max (by linarith) le_rfl, by norm_num⟩
  · have hL : 0 ≤ presenceLoad I.drift s :=
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg (A.presence_nonnegative _ (fun l ↦ hs.2 j l)) (hs.1 j)
    exact active_row_balance I.drift u q s i A.binding_positive A.binding_lt_one hx hL
  · obtain ⟨-, h2, h3⟩ := settled_value_condition I.drift u s a hrate
      (A.horizon_positive a).ne' i hpos
    refine ⟨h2, fun hz hy ↦ (h3 hz hy).trans ?_⟩
    simp only [h0, mul_zero]
    exact Iff.rfl
  · simpa using ((hasDerivAt_id Jb).sub_const (P / τ)).const_mul (ς * η * c)
  · have h := (((hasDerivAt_id P).div_const τ).const_sub Jb).const_mul (ς * η * c)
    have e : ς * η * c * -(1 / τ) = -(ς * η * c / τ) := by ring
    rw [e] at h
    exact h
  · have h := (((hasDerivAt_inv hτ).const_mul P).const_sub Jb).const_mul (ς * η * c)
    have e : ς * η * c * -(P * -(τ ^ 2)⁻¹) = ς * η * c * P / τ ^ 2 := by ring
    rw [e] at h
    simpa only [div_eq_mul_inv] using h

/-- 13.19 clause 7 (VF1.5, the attention gate); ORDER O27, restated O29 on the mind's own noise.
Every part moving. Admission-and-adapter: a learning application on the mind's own noise (its
verified continuing reference of every draw and corridor control), the truncation containing the
corridor (`hC`: radius at least B+C, clamp at least U, horizon at least H) and the input known
within its bound (`hεu`: the control's input-exit allowance ε_u is zero, so its world event has full
mass); the attention read locally Lipschitz (`hY`). Own conditions: the word w and a start `finish`
of the excluded interval. Supplied step: none. Conclusion: for an attention read Y_w=x_w+χ𝔉_w with
χ>0, the whole-interval bounds x_w ≤ x₊, 𝔉_w ≤ 𝔉₊ and x₊+χ𝔉₊<ι give Y_w<ι, so no return qualifies;
and on one measurable event of mass at least 1−ε (ε the control's failure allowance), on which the
run is the mind's run on its own noise through H almost surely (`OnOwnNoise`: the bridge's state,
its noise the instance's amplitude at its own state, input and focus), a reference attention score
below the threshold minus its computed score error E_Y throughout [finish,H] excludes every native
selection of w at or after finish through H, and w's focus pulse is zero from finish+ρ through H
(ρ the focus pause: the last pulse already issued lasts at most another ρ): every new return is
excluded by the native gate, not by a value decrease alone. -/
theorem result_13_19_clause_7 (S : StateLearning Ω N n T Λ J) (hC : S.Contained)
    (hεu : S.control.εu = 0) (hY : LocallyLipschitz S.run.data.reads.attention) (w : Fin N)
    {finish : ℝ} :
    (∀ (x Fz xp Fp χ ι : ℝ), 0 < χ → x ≤ xp → Fz ≤ Fp → xp + χ * Fp < ι → x + χ * Fz < ι) ∧
    MeasurableSet S.run.good ∧ 1 - S.run.control.failure ≤ S.run.data.μ.real S.run.good ∧
    (∀ᵐ z ∂S.run.data.μ, z ∈ S.run.good → S.experiment.OnOwnNoise z S.horizon) ∧
    ((∀ z ∈ S.run.good, ∀ t ∈ Icc finish (S.horizon : ℝ),
      S.run.refAttention z w t < S.run.data.reads.attentionBar - S.run.control.scoreError _ hY) →
      (∀ z ∈ S.run.good, ∀ k t, finish ≤ t → ((S.run.focus z).search k).event ≠ some (t, w)) ∧
      ∀ z ∈ S.run.good, ∀ t ∈ Icc 0 (S.horizon : ℝ), finish + S.run.data.pause true ≤ t →
        (S.run.data.toPhysicalNoiseData.globalData z).pulse t w = 0) := by
  obtain ⟨hm, hp, hown, -⟩ := S.own_tube hC hεu
  exact ⟨fun x Fz xp Fp χ ι hχ hx hF h ↦ by nlinarith, hm, hp, hown,
    fun hend ↦ ⟨learningRun_focus_excluded S.run hY w hend,
      learningRun_focus_pulse_end S.run hY w hend⟩⟩


/-- 13.19 (VF9), the history certificate on the run's own allowance; ORDER O27. Tagged to the entry
(clause 8's note says what (VF9) adds). Every part moving. Admission-and-adapter: a learning
application on the mind's own noise, the truncation containing the corridor (`hC`) and the input
known within its bound (`hεu`). Own conditions: the word w and a declared read ℓ_τb. Supplied step:
none. Conclusion: on one event of mass at least 1−ε, on which the run is the mind's run on its own
noise through H almost surely, at every t ∈ [0,H] the read's change lies in [𝒢(t)−b_𝔉,𝒢(t)+b_𝔉], 𝒢
the systematic change of (VF2) and b_𝔉=Σ_{τ,b}|ℓ_τb|·b_wbτ with b_wbτ the run's own raw allowance of
that value coordinate's innovation at the control's levels; hence 𝒢(t)<−b_𝔉 ensures weakening and
𝒢(t)>b_𝔉 strengthening on that same event (simultaneous-event implications, not conditional
probabilities). -/
theorem result_13_19_history_certificate (S : StateLearning Ω N n T Λ J) (hC : S.Contained)
    (hεu : S.control.εu = 0) :
    MeasurableSet S.run.good ∧ 1 - S.run.control.failure ≤ S.run.data.μ.real S.run.good ∧
    (∀ᵐ z ∂S.run.data.μ, z ∈ S.run.good → S.experiment.OnOwnNoise z S.horizon) ∧
    ∀ z ∈ S.run.good, ∀ t ∈ Icc 0 (S.horizon : ℝ), ∀ (w : Fin N) (ℓ : T → Fin n → ℝ),
      let G := S.run.data.toPhysicalNoiseData.globalData z
      let Fr := fun s ↦ ∑ a, ∑ b, ℓ a b * mindValue (G.state s) w b a
      let Gz := ∫ s in (0:ℝ)..t, G.data.presence (mindTrace (G.state s) w) *
        ∑ a, ∑ b, ℓ a b * (G.data.η b *
          G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b)
      let bF := ∑ a, ∑ b, |ℓ a b| * S.run.data.toPhysicalNoiseData.driver.allow
        S.run.control.levels (.inr (.inr (.inl (w, b, a))))
      Fr t - Fr 0 ∈ Icc (Gz - bF) (Gz + bF) ∧ (Gz < -bF → Fr t < Fr 0) ∧
        (bF < Gz → Fr 0 < Fr t) := by
  obtain ⟨hm, hp, hown, -⟩ := S.own_tube hC hεu
  refine ⟨hm, hp, hown, fun z hz t ht w ℓ ↦ ?_⟩
  intro G Fr Gz bF
  have hacc : Fr t - Fr 0 = Gz + ∑ a, ∑ b, ℓ a b * G.driver t.toNNReal
      (.inr (.inr (.inl (w, b, a)))) := actual_read_accounting G t ht.1 w ℓ
  have hn := learning_good_noise S.run.control z hz
  have hle : t.toNNReal ≤ S.horizon := Real.toNNReal_le_iff_le_coe.mpr ht.2
  have hξ : ∀ j, |G.driver t.toNNReal j| ≤
      S.run.data.toPhysicalNoiseData.driver.allow S.run.control.levels j := by
    intro j
    simp only [G, PhysicalNoiseData.globalData]
    split_ifs with hg
    · exact hn _ hle j
    · simpa using (abs_nonneg _).trans (hn 0 zero_le j)
  have hN : |∑ a, ∑ b, ℓ a b * G.driver t.toNNReal (.inr (.inr (.inl (w, b, a))))| ≤ bF := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hξ _) (abs_nonneg _)
  obtain ⟨h1, h2⟩ := abs_le.mp hN
  exact ⟨⟨by linarith, by linarith⟩, fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- 13.19 clause 9 ((VF10)); ORDER O27. Every part moving. Admission-and-adapter: a learning
application on the mind's own noise with its verified continuing full-learning reference (𝓡_H=0) and
corridor control, the truncation containing the corridor (`hC`) and the input known within its bound
(`hεu`). Own conditions: the word w and a declared read ℓ_τb. Supplied step: none. Conclusion
(VF10): on one event of mass at least 1−ε (ε the control's failure allowance), on which the run is
the mind's run on its own noise through H almost surely, at every t ∈ [0,H]:
|[𝔉(t)−𝔉(0)]−[𝔉̄(t)−𝔉̄(0)]| ≤ ‖ℓ‖₁(E+d₀), E=2(d₀+d_w+K(Δ_u+Δ_q))e^{2KH} the corridor's computed
error and d₀ the entering error; a reference change beyond ‖ℓ‖₁(E+d₀) in absolute value transfers
its direction; 𝔉̄(t)>‖ℓ‖₁E keeps the actual read positive (the entering-sign magnitude reading); and
for χ ≥ 0 the actual attention read x_w+χ𝔉 is within (1+χ‖ℓ‖₁)E of the reference's, so a reference
gap γ>(1+χ‖ℓ‖₁)E below ι keeps the actual read below ι. -/
theorem result_13_19_clause_9 (S : StateLearning Ω N n T Λ J) (hC : S.Contained)
    (hεu : S.control.εu = 0) :
    MeasurableSet S.run.good ∧ 1 - S.run.control.failure ≤ S.run.data.μ.real S.run.good ∧
    (∀ᵐ z ∂S.run.data.μ, z ∈ S.run.good → S.experiment.OnOwnNoise z S.horizon) ∧
    ∀ z ∈ S.run.good, ∀ t ∈ Icc 0 (S.horizon : ℝ), ∀ (w : Fin N) (ℓ : T → Fin n → ℝ),
      let E := S.run.control.error
      let d0 := S.run.control.d0
      let L1 := ∑ a, ∑ b, |ℓ a b|
      let Fr := fun s ↦ ∑ a, ∑ b, ℓ a b * S.run.coordinate z (.inr (.inr (.inl (w, b, a)))) s
      let Fb := fun s ↦ ∑ a, ∑ b, ℓ a b * S.run.refCoordinate z (.inr (.inr (.inl (w, b, a)))) s
      |(Fr t - Fr 0) - (Fb t - Fb 0)| ≤ L1 * (E + d0) ∧
      (L1 * (E + d0) < Fb t - Fb 0 → Fr 0 < Fr t) ∧
      (Fb t - Fb 0 < -(L1 * (E + d0)) → Fr t < Fr 0) ∧
      (L1 * E < Fb t → 0 < Fr t) ∧
      (∀ χ ι γ : ℝ, 0 ≤ χ → (1 + χ * L1) * E < γ →
        S.run.refCoordinate z (.inr (.inl w)) t + χ * Fb t ≤ ι - γ →
        S.run.coordinate z (.inr (.inl w)) t + χ * Fr t < ι) := by
  obtain ⟨hm, hp, hown, htube⟩ := S.own_tube hC hεu
  refine ⟨hm, hp, hown, fun z hz t ht w ℓ ↦ ?_⟩
  intro E d0 L1 Fr Fb
  set ℓ' : T × Fin n → ℝ := fun k ↦ ℓ k.1 k.2
  have hsum : ∀ g : T → Fin n → ℝ, ∑ a, ∑ b, ℓ a b * g a b = ∑ k : T × Fin n, ℓ' k * g k.1 k.2 :=
    fun g ↦ (Fintype.sum_prod_type' (fun a b ↦ ℓ a b * g a b)).symm
  have hL1 : L1 = ∑ k : T × Fin n, |ℓ' k| := (Fintype.sum_prod_type' (fun a b ↦ |ℓ a b|)).symm
  have hE : 0 ≤ E := (abs_nonneg _).trans ((htube z hz t ht).2 (.inr (.inl w)))
  have hL : 0 ≤ L1 := Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg _
  have h0 : ∀ j, |S.run.coordinate z j 0 - S.run.refCoordinate z j 0| ≤ d0 := by
    intro j
    have e1 : S.run.coordinate z j 0 = (S.run.data.toPhysicalNoiseData.start z).val j := by
      simp only [LearningRun.coordinate]
      rw [physicalGlobal_state_zero]; rfl
    have e2 : S.run.refCoordinate z j 0 = (S.run.reference z).start.val j := by
      simp only [LearningRun.refCoordinate]
      rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem _ _ ⟨le_rfl, S.run.horizon.coe_nonneg⟩,
        learningReference_initial]
    rw [e1, e2, ← Real.norm_eq_abs, ← Pi.sub_apply]
    exact (norm_le_pi_norm _ j).trans (S.run.control.start_bound z)
  have hrt := read_of_margin ℓ' (fun k ↦ S.run.coordinate z (.inr (.inr (.inl (w, k.2, k.1)))) t)
    (fun k ↦ S.run.refCoordinate z (.inr (.inr (.inl (w, k.2, k.1)))) t)
    (fun k ↦ (htube z hz t ht).2 _)
  have hr0 := read_of_margin ℓ' (fun k ↦ S.run.coordinate z (.inr (.inr (.inl (w, k.2, k.1)))) 0)
    (fun k ↦ S.run.refCoordinate z (.inr (.inr (.inl (w, k.2, k.1)))) 0) (fun k ↦ h0 _)
  rw [← hL1] at hrt hr0
  have hFt : |Fr t - Fb t| ≤ L1 * E := by simp only [Fr, Fb, hsum]; exact hrt
  have hF0 : |Fr 0 - Fb 0| ≤ L1 * d0 := by simp only [Fr, Fb, hsum]; exact hr0
  have hdiff : |(Fr t - Fr 0) - (Fb t - Fb 0)| ≤ L1 * (E + d0) := by
    rw [show (Fr t - Fr 0) - (Fb t - Fb 0) = (Fr t - Fb t) - (Fr 0 - Fb 0) by ring, mul_add]
    exact (abs_sub _ _).trans (add_le_add hFt hF0)
  obtain ⟨hd1, hd2⟩ := abs_le.mp hdiff
  obtain ⟨ht1, ht2⟩ := abs_le.mp hFt
  refine ⟨hdiff, fun h ↦ by linarith, fun h ↦ by linarith, fun h ↦ by linarith,
    fun χ ι γ hχ hγ href ↦ ?_⟩
  obtain ⟨hx1, hx2⟩ := abs_le.mp ((htube z hz t ht).2 (.inr (.inl w)))
  have : χ * (Fr t - Fb t) ≤ χ * (L1 * E) := mul_le_mul_of_nonneg_left ht2 hχ
  nlinarith


/-! ### 13.20 -/

/-- 13.20 clause 1 ((MX1)); ORDER O27. Every part moving. Admission-and-adapter: experiment on the
mind's own noise and its run on the mind's own driver on every draw. Own conditions: the two
represented point contents m₁₀₀, m₆₀ (nonprimary contents, not added to κ), element b, horizon τ.
Supplied step: none. Conclusion (MX1): at every state the contrast drift is
(c_{m₁₀₀}−c_{m₆₀})η_bk_b(𝒦+Σ_z𝒽_zv_z); with no primary delivery the residual is Σ_z𝒽_zv_z, the
complete changing forecast of the already valued contents; and on the actual run of every draw
v_{m₁₀₀,b}(t)−v_{m₆₀,b}(t)=v_{m₁₀₀,b}(0)−v_{m₆₀,b}(0)+η_b∫_0^t(c_{m₁₀₀}−c_{m₆₀})k_b(δ)ds
+𝒩_{100,b}(t)−𝒩_{60,b}(t): the exact accounting identity, not an explicit solution. -/
@[clause "13.20" 1]
theorem result_13_20_clause_1 (E : StateExperiment Ω N n T Λ J) (m100 m60 : Fin N) (b : Fin n)
    (a : T) :
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ),
      assembledDrift E.mind.drift u q s (.inr (.inr (.inl (m100, b, a)))) -
          assembledDrift E.mind.drift u q s (.inr (.inr (.inl (m60, b, a)))) =
        (E.mind.presence (mindTrace s m100) - E.mind.presence (mindTrace s m60)) * E.mind.η b *
          E.mind.response (assembledResidual E.mind.drift u s a) b) ∧
    (∀ (u : Fin N → ℝ) (s : MindState (Fin N) n T Λ), (∀ b', E.mind.drift.reward u b' = 0) →
      assembledResidual E.mind.drift u s a = fun b' ↦ ∑ k, (assembledPresenceRate E.mind.drift s k -
        E.mind.presence (mindTrace s k) / E.mind.τ a) * mindValue s k b' a) ∧
    ∀ (z : Ω) (t : ℝ), 0 ≤ t →
      let G := E.own.data.toPhysicalNoiseData.globalData z
      mindValue (G.state t) m100 b a - mindValue (G.state t) m60 b a =
        (mindValue (G.state 0) m100 b a - mindValue (G.state 0) m60 b a) +
        (∫ s in (0:ℝ)..t, (E.mind.presence (mindTrace (G.state s) m100) -
          E.mind.presence (mindTrace (G.state s) m60)) * E.mind.η b *
            E.mind.response (assembledResidual E.mind.drift (G.input s) (G.state s) a) b) +
        (G.driver t.toNNReal (.inr (.inr (.inl (m100, b, a)))) -
          G.driver t.toNNReal (.inr (.inr (.inl (m60, b, a))))) := by
  refine ⟨fun u q s ↦ ?_, fun u s h0 ↦ ?_, fun z t ht ↦ ?_⟩
  · obtain ⟨hp, hη, hr, -⟩ := instance_drift_fields E.mind
    rw [valueDrift_eq, valueDrift_eq, hp, hη, hr]; ring
  · funext b'
    change E.mind.drift.reward u b' + ∑ k, (assembledPresenceRate E.mind.drift s k -
      E.mind.presence (mindTrace s k) / E.mind.τ a) * mindValue s k b' a = _
    rw [h0, zero_add]
  · intro G
    have h : (mindValue (G.state t) m100 b a - mindValue (G.state t) m60 b a) -
        (mindValue (G.state 0) m100 b a - mindValue (G.state 0) m60 b a) =
      (∫ s in (0:ℝ)..t, (E.mind.presence (mindTrace (G.state s) m100) -
          E.mind.presence (mindTrace (G.state s) m60)) * E.mind.η b *
        E.mind.response (assembledResidual E.mind.drift (G.input s) (G.state s) a) b) +
      (G.driver t.toNNReal (.inr (.inr (.inl (m100, b, a)))) -
        G.driver t.toNNReal (.inr (.inr (.inl (m60, b, a))))) :=
      actual_pair_contrast G t ht m100 m60 b a
    linarith

/-- 13.20 clause 2 ((MX2)); ORDER O27. Value moving at every element's own positive rate; presences,
attention, acts and the event/input schedule held in the named learning corner: two prior quantity
episodes C₁, C₂ with the same constant complete presence pattern F (𝒮=ΣF_z²>0), identity response,
no innovations, zero entering values on element b, and constant deliveries 𝒦₁, 𝒦₂ of element b (the
larger quantity's extra appetitive rate Δ𝒦=𝒦₂−𝒦₁). Admission: an admitted instance I. Own
conditions: t ≥ 0. Supplied step: none; noise-free. Conclusion (MX2): for every content m,
v⁽²⁾_mb(t)−v⁽¹⁾_mb(t)=τF_mΔ𝒦/𝒮·(1−e^{−η_b𝒮t/τ}): a possible acquired quantity order, not the
experiment's exchange schedule. -/
@[clause "13.20" 2]
theorem result_13_20_clause_2 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I) {a : T}
    (C1 C2 : ValueComparison I a) (identity_response : ∀ z, I.response z = z) (F : Fin N → ℝ)
    (b : Fin n) {K1 K2 t : ℝ} (ht : 0 ≤ t)
    (held1 : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C1.path w) j) = F j)
    (held2 : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C2.path w) j) = F j)
    (rate1 : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C1.path w) j = 0)
    (rate2 : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C2.path w) j = 0)
    (hS : 0 < ∑ j, F j ^ 2)
    (hK1 : ∀ w ∈ Icc 0 t, I.drift.reward (C1.input w) b = K1)
    (hK2 : ∀ w ∈ Icc 0 t, I.drift.reward (C2.input w) b = K2)
    (zero1 : ∀ j, mindValue (C1.path 0) j b a = 0) (zero2 : ∀ j, mindValue (C2.path 0) j b a = 0) :
    ∀ m, mindValue (C2.path t) m b a - mindValue (C1.path t) m b a =
      I.τ a * F m * (K2 - K1) / (∑ j, F j ^ 2) *
        (1 - Real.exp (-(I.η b * (∑ j, F j ^ 2) / I.τ a) * t)) := by
  intro m
  have h1 := result_13_18_clause_8 A C1 identity_response F b ht held1 rate1 hS.ne' hK1
  have h2 := result_13_18_clause_8 A C2 identity_response F b ht held2 rate2 hS.ne' hK2
  dsimp only at h1 h2
  have hP1 : C1.forecast F b 0 = 0 := by simp [ValueComparison.forecast, zero1]
  have hP2 : C2.forecast F b 0 = 0 := by simp [ValueComparison.forecast, zero2]
  rw [h1.1 m, h2.1 m, hP1, hP2, zero1 m, zero2 m]
  field_simp
  ring

/-- 13.20 clause 3 (MX1.2, the binding's acquisition); ORDER O27. Every part moving (both II
writers, the nonconstant gain M, the full histories inside the coefficients). Admission-and-adapter:
a learning application on the mind's own noise (its verified continuing reference of every draw).
Own conditions: a draw z, a binding (i,z') from an offer's medium or flavour z' to its task i, t ∈
[0,H]. Supplied step: none; the reference. Conclusion: the binding obeys Ẇ_iz'=𝓕_iz'−𝓛_iz'W_iz' with
𝓛=M[(1−β)c_z'x_z'+βx_i] and 𝓕=Mc_z'[(1−β)(e_i−Σ_{j≠z'}W_ijx_j)+βx_i], so
W(t)=e^{−∫_0^t𝓛}[W(0)+∫_0^te^{∫_0^s𝓛}𝓕]; with 𝓕 ≥ d_F ≥ 0, 𝓛 ≤ L_W (L_W>0) and W(0) ≥ 0, W(t) ≥
d_F(1−e^{−L_Wt})/L_W; and with 𝓛=0 (𝓛 ≥ 0, so 𝓛 ≤ 0 is 𝓛=0) W(t)−W(0) ≥ d_Ft. -/
@[clause "13.20" 3]
theorem result_13_20_clause_3 (S : StateLearning Ω N n T Λ J) (z : Ω) (i k : Fin N) {t : ℝ}
    (ht : 0 ≤ t) (htH : t ≤ S.horizon) :
    (∀ s, S.run.refDrift z s (.inl (i, k)) =
      S.run.refForcing z i k s - S.run.refLoss z i k s * S.run.refCoordinate z (.inl (i, k)) s) ∧
    S.run.refCoordinate z (.inl (i, k)) t =
      Real.exp (-∫ u in (0:ℝ)..t, S.run.refLoss z i k u) *
        (S.run.refCoordinate z (.inl (i, k)) 0 + ∫ s in (0:ℝ)..t,
          Real.exp (∫ u in (0:ℝ)..s, S.run.refLoss z i k u) * S.run.refForcing z i k s) ∧
    (∀ {LW dF : ℝ}, 0 < LW → 0 ≤ dF → (∀ s ∈ Icc 0 t, S.run.refLoss z i k s ≤ LW) →
      (∀ s ∈ Icc 0 t, dF ≤ S.run.refForcing z i k s) → 0 ≤ S.run.refCoordinate z (.inl (i, k)) 0 →
      dF / LW * (1 - Real.exp (-LW * t)) ≤ S.run.refCoordinate z (.inl (i, k)) t) ∧
    (∀ {dF : ℝ}, (∀ s ∈ Icc 0 t, S.run.refLoss z i k s = 0) →
      (∀ s ∈ Icc 0 t, dF ≤ S.run.refForcing z i k s) →
      dF * t ≤ S.run.refCoordinate z (.inl (i, k)) t - S.run.refCoordinate z (.inl (i, k)) 0) := by
  refine ⟨fun s ↦ learningRun_drift_forcing_loss S.run z i k s, ?_,
    fun {LW dF} hL hd hloss hforce h0 ↦ ?_, fun {dF} hloss hforce ↦ ?_⟩
  · have h := learningRun_relation_variation S.run z i k le_rfl ht htH
    simp only [sub_zero, add_zero] at h
    exact h
  · have h := (learningRun_relation_exp_bounds S.run z i k le_rfl ht htH hL).1 hloss hforce hd h0
    simp only [sub_zero] at h
    have : 0 ≤ S.run.refCoordinate z (.inl (i, k)) 0 * Real.exp (-LW * t) :=
      mul_nonneg h0 (Real.exp_pos _).le
    linarith
  · have h := learningRun_relation_lower S.run z i k (rate := dF) le_rfl ht htH (fun s hs ↦ by
      rw [learningRun_drift_forcing_loss, hloss s hs, zero_mul, sub_zero]; exact hforce s hs)
    simpa using h

/-- 13.20 clause 4 ((MX3)–(MX4)); ORDER O27, restated O29 on the mind's own noise. Every part moving
(changing values, native focus pulses, every relation update and the full pool inside the bounds).
Admission-and-adapter: a learning application on the mind's own noise (its verified continuing
reference, corridor control and native action schedule), the truncation containing the corridor
(`hC`: radius at least B+C, clamp at least U, horizon at least H) and the input known within its
bound (`hεu`: the control's input-exit allowance ε_u is zero, so its world event has full mass). Own
conditions: for (MX3) an activity path solving x=x(0)+∫ν(𝒯−x) on [0,h] (the deterministic I drift
with no reflection push) with its target and entering value enclosed; for (MX4) a winner w with
score margin m; for the native transfer the reference score margins on a window [L,U] and the actual
release eligibility. Supplied step: none. Conclusion (MX3): X⁻(t)=𝒯⁻+(x⁻−𝒯⁻)e^{−νt} ≤ x(t) ≤
X⁺(t)=𝒯⁺+(x⁺−𝒯⁺)e^{−νt}, and sup_{[0,h]}X⁺=max{x⁺,X⁺(h)}. (MX4) A winner score below ω at the start
and ≥ ω+m at h with every rival ≤ ω−m on [0,h] first reaches ω at some t* ≤ h, before which it is
below ω, and no rival reaches ω by t*: it therefore wins by h. On the run: one measurable event of
mass at least 1−ε (ε the control's failure allowance), on which the run is the mind's run on its own
noise through H almost surely (`OnOwnNoise`: the bridge's state, its noise the instance's amplitude
at its own state, input and focus); reference score margins of the computed size (winner ≥
threshold+E, rivals and the pre-window below threshold−E) and the actual release in the window put
every draw of that event in the native act with label w and time in [L,U], so that act has
probability at least 1−ε. -/
@[clause "13.20" 4]
theorem result_13_20_clause_4 (S : StateLearning Ω N n T Λ J) (hC : S.Contained)
    (hεu : S.control.εu = 0) :
    (∀ {ν h Tm TM xm xM : ℝ}, 0 < ν → ∀ (x Tg : ℝ → ℝ), IntervalIntegrable Tg volume 0 h →
      ContinuousOn x (Icc 0 h) → (∀ s ∈ Icc 0 h, x s = x 0 + ∫ w in (0:ℝ)..s, ν * (Tg w - x w)) →
      (∀ w ∈ Icc 0 h, Tm ≤ Tg w ∧ Tg w ≤ TM) → xm ≤ x 0 ∧ x 0 ≤ xM →
      (∀ t ∈ Icc 0 h, Tm + (xm - Tm) * Real.exp (-ν * t) ≤ x t ∧
        x t ≤ TM + (xM - TM) * Real.exp (-ν * t)) ∧
      ∀ t ∈ Icc 0 h, TM + (xM - TM) * Real.exp (-ν * t) ≤
        max xM (TM + (xM - TM) * Real.exp (-ν * h))) ∧
    (∀ {ι : Type} {h ω m : ℝ}, 0 ≤ h → 0 < m → ∀ (Ow : ℝ → ℝ) (Or : ι → ℝ → ℝ),
      ContinuousOn Ow (Icc 0 h) → Ow 0 < ω → ω + m ≤ Ow h →
      (∀ j, ∀ t ∈ Icc 0 h, Or j t ≤ ω - m) →
      ∃ ts ∈ Icc 0 h, Ow ts = ω ∧ (∀ s ∈ Ico 0 ts, Ow s < ω) ∧ ∀ j, ∀ s ∈ Icc 0 ts, Or j s < ω) ∧
    MeasurableSet S.run.good ∧ 1 - S.run.control.failure ≤ S.run.data.μ.real S.run.good ∧
    (∀ᵐ z ∂S.run.data.μ, z ∈ S.run.good → S.experiment.OnOwnNoise z S.horizon) ∧
    (∀ (k : ℕ) (w : Fin N) {L U : ℝ} (m : ∀ z ∈ S.run.good, LearningWindowMargins S.run z w L U),
      (∀ z (hz : z ∈ S.run.good), (m z hz).phase ≤ (S.run.schedule z).release k ∧
        (S.run.schedule z).release k ≤ U) →
      S.run.good ⊆ S.run.act k w L U ∧
        1 - S.run.control.failure ≤ S.run.data.μ.real (S.run.act k w L U)) := by
  obtain ⟨hgm, hgp, hown, -⟩ := S.own_tube hC hεu
  exact ⟨fun hν x Tg hT hx heq hTb hx0 ↦ target_comparison hν x Tg hT hx heq hTb hx0,
    fun hh hm Ow Or hc h0 hw hr ↦ first_crossing_certificate hh hm Ow Or hc h0 hw hr, hgm, hgp,
    hown,
    fun k w _ _ m hrel ↦ ⟨learningRun_window_on_good S.run k w m hrel,
      learningRun_window_probability S.run k w m hrel⟩⟩

/-- 13.20 clause 5 ((MX5)–(MX7) and the evaluated read corner); ORDER O27. Value bank and targets
held in the named read corner (innovations removed, the attention mode specified; omitted II/III and
pulse changes are charged by clause 10). Admission-free: reals. Own conditions as displayed.
Supplied step: none. Conclusion (MX5): from x⁰<ϑ<𝒯 the crossing is at t=−ν^{−1}log𝒜, 𝒜=(𝒯−ϑ)/(𝒯−x⁰)
∈ (0,1), and the larger 𝒜 crosses strictly earlier. (MX6) From zero entering activity with
𝒯_i=ℐ_i/𝒫−g>ϑ_i>0, seven crosses first exactly when 𝒵=ϑ₆(ℐ₇−g𝒫)−ϑ₇(ℐ₆−g𝒫)>0, and
𝒵^pts−𝒵^dir=ϑ₆Δℐ₇−ϑ₇Δℐ₆−g(ϑ₆−ϑ₇)Δ𝒫=:𝓗_med, so (MX7) 𝓗_med>𝒢=−𝒵^dir is the strict reversal boundary.
The table (ν=1, g=1/100, σ=1, ω=1/10, ϑ=(1/10,11/100)): targets (3/10,3/20), (1/5,8/25),
(309/1100,159/1100), (159/500,127/500); crossing ratios 𝒯/(𝒯−ϑ) = 3/2, 15/4; 2, 32/21; 309/199,
159/38; 159/109, 127/72; 𝒵 = −9/50, 1/5, −1809/10000, −479/2000; the learned-points increment 19/50
exceeds 9/50; and at h=11/20 the main-arm winner/rival margins are at least 0.02691 and 0.01538 (the
smallest exact one 1/10−(1−e^{−11/20})/5>0.01538), so an action-score error below 0.01 keeps both
winners. -/
@[clause "13.20" 5]
theorem result_13_20_clause_5 :
    ((∀ {ν Tg x0 th : ℝ}, 0 < ν → x0 < th → th < Tg →
      0 < (Tg - th) / (Tg - x0) ∧ (Tg - th) / (Tg - x0) < 1 ∧
      Tg + (x0 - Tg) * Real.exp (-ν * (-(1 / ν) * Real.log ((Tg - th) / (Tg - x0)))) = th) ∧
    (∀ {ν A6 A7 : ℝ}, 0 < ν → 0 < A6 → 0 < A7 →
      (-(1 / ν) * Real.log A7 < -(1 / ν) * Real.log A6 ↔ A6 < A7)) ∧
    (∀ {P g I6 I7 th6 th7 : ℝ}, 0 < P → 0 < th6 → 0 < th7 → th6 < I6 / P - g →
      th7 < I7 / P - g →
      ((I6 / P - g - th6) / (I6 / P - g - 0) < (I7 / P - g - th7) / (I7 / P - g - 0) ↔
        0 < th6 * (I7 - g * P) - th7 * (I6 - g * P))) ∧
    (∀ P g I6 I7 th6 th7 dP dI6 dI7 : ℝ,
      (th6 * ((I7 + dI7) - g * (P + dP)) - th7 * ((I6 + dI6) - g * (P + dP))) -
        (th6 * (I7 - g * P) - th7 * (I6 - g * P)) =
      th6 * dI7 - th7 * dI6 - g * (th6 - th7) * dP)) ∧
    ((31/10 : ℝ) / 10 - 1/100 = 3/10 ∧ (8/5 : ℝ) / 10 - 1/100 = 3/20 ∧
      (21/5 : ℝ) / 20 - 1/100 = 1/5 ∧ (33/5 : ℝ) / 20 - 1/100 = 8/25 ∧
      (16/5 : ℝ) / 11 - 1/100 = 309/1100 ∧ (17/10 : ℝ) / 11 - 1/100 = 159/1100 ∧
      (41/5 : ℝ) / 25 - 1/100 = 159/500 ∧ (33/5 : ℝ) / 25 - 1/100 = 127/500) ∧
    ((3/10 : ℝ) / (3/10 - 1/10) = 3/2 ∧ (3/20 : ℝ) / (3/20 - 11/100) = 15/4 ∧
      (1/5 : ℝ) / (1/5 - 1/10) = 2 ∧ (8/25 : ℝ) / (8/25 - 11/100) = 32/21 ∧
      (309/1100 : ℝ) / (309/1100 - 1/10) = 309/199 ∧ (159/1100 : ℝ) / (159/1100 - 11/100) = 159/38 ∧
      (159/500 : ℝ) / (159/500 - 1/10) = 159/109 ∧ (127/500 : ℝ) / (127/500 - 11/100) = 127/72) ∧
    ((1/10 : ℝ) * (8/5 - 1/100 * 10) - 11/100 * (31/10 - 1/100 * 10) = -9/50 ∧
      (1/10 : ℝ) * (33/5 - 1/100 * 20) - 11/100 * (21/5 - 1/100 * 20) = 1/5 ∧
      (1/10 : ℝ) * (17/10 - 1/100 * 11) - 11/100 * (16/5 - 1/100 * 11) = -1809/10000 ∧
      (1/10 : ℝ) * (33/5 - 1/100 * 25) - 11/100 * (41/5 - 1/100 * 25) = -479/2000 ∧
      (1/5 : ℝ) - (-9/50) = 19/50 ∧ (9/50 : ℝ) < 19/50) ∧
    (2691/100000 ≤ 3/10 * (1 - Real.exp (-(11/20))) - 1/10 ∧
      2691/100000 ≤ 11/100 - 3/20 * (1 - Real.exp (-(11/20))) ∧
      1538/100000 ≤ 8/25 * (1 - Real.exp (-(11/20))) - 1/100 - 1/10 ∧
      1538/100000 < 1/10 - (1 - Real.exp (-(11/20))) / 5 ∧ (1/100 : ℝ) < 1538/100000) := by
  obtain ⟨hlo, hhi⟩ := exp_neg_eleven_twentieths
  refine ⟨crossing_quantities, by norm_num, by norm_num, by norm_num, ?_⟩
  refine ⟨by linarith, by linarith, by linarith, by linarith, by norm_num⟩

/-- 13.20 clause 6 ((MX8)); ORDER O27. Every part moving (the actual choices are the native runs').
Admission-free: any probability space coupling the two arms' preparations, with measurable actual
seven-choice events A_d, A_p and reference ones B_d, B_p (other reports and no report by the
deadline counted as not seven). Own conditions: none. Supplied step: none. Conclusion (MX8):
|Pr(Z_pts=1)−Pr(Z_dir=1)−(π₊−π₋)| ≤ Pr(Z_pts≠Z̄_pts)+Pr(Z_dir≠Z̄_dir), π₊ the forward and π₋ the
reverse reversal mass, with no independence or product-of-means assumption; each disagreement mass
is at most E[ε_χ] for conditional disagreement bounds ε_χ. With no reverse types the native increase
is positive once the forward mass exceeds the two disagreement masses. -/
@[clause "13.20" 6]
theorem result_13_20_clause_6 {Ω' : Type*} [MeasurableSpace Ω'] (μ : Measure Ω')
    [IsProbabilityMeasure μ] {Ad Ap Bd Bp : Set Ω'} (hAd : MeasurableSet Ad)
    (hAp : MeasurableSet Ap) (hBd : MeasurableSet Bd) (hBp : MeasurableSet Bp) :
    |μ.real Ap - μ.real Ad - (μ.real (Bp \ Bd) - μ.real (Bd \ Bp))| ≤
      μ.real (symmDiff Ap Bp) + μ.real (symmDiff Ad Bd) ∧
    (μ.real (Bd \ Bp) = 0 → μ.real (symmDiff Ap Bp) + μ.real (symmDiff Ad Bd) < μ.real (Bp \ Bd) →
      μ.real Ad < μ.real Ap) := by
  have h := population_identity μ hAd hAp hBd hBp
  refine ⟨h, fun h0 hlt ↦ ?_⟩
  rw [h0, sub_zero, abs_le] at h
  linarith [h.1]

/-- 13.20 clause 7 (the two nulls); ORDER O27. Every part moving. Admission-and-adapter: experiment
on the mind's own noise and its run on the mind's own driver on every draw. Own conditions (first
null): a point content m with zero entering value and zero complete III credit through t; (second
null) the outcome-recall changes Δ_Fℐ_i, Δ_F𝒫 at matched requirements. Supplied step: none.
Conclusion: (first) on the actual run v_mb(t)=𝒩_mb(t), its own innovation: no learned-medium-value
increment, even with a nonzero innovation; (second) ϑ₇Δ_Fℐ₆−ϑ₆Δ_Fℐ₇+g(ϑ₆−ϑ₇)Δ_F𝒫>𝒵^pts makes the
recalled 𝒵 negative, a strict reversal back to six in the read corner. -/
@[clause "13.20" 7]
theorem result_13_20_clause_7 (E : StateExperiment Ω N n T Λ J) :
    (∀ (z : Ω) (t : ℝ), 0 ≤ t → ∀ (m : Fin N) (b : Fin n) (a : T),
      let G := E.own.data.toPhysicalNoiseData.globalData z
      mindValue (G.state 0) m b a = 0 →
      (∫ s in (0:ℝ)..t, E.mind.presence (mindTrace (G.state s) m) * E.mind.η b *
        E.mind.response (assembledResidual E.mind.drift (G.input s) (G.state s) a) b) = 0 →
      mindValue (G.state t) m b a = G.driver t.toNNReal (.inr (.inr (.inl (m, b, a))))) ∧
    (∀ th6 th7 g P I6 I7 dP dI6 dI7 : ℝ,
      th6 * (I7 - g * P) - th7 * (I6 - g * P) < th7 * dI6 - th6 * dI7 + g * (th6 - th7) * dP →
      th6 * ((I7 + dI7) - g * (P + dP)) - th7 * ((I6 + dI6) - g * (P + dP)) < 0) := by
  refine ⟨fun z t ht m b a ↦ ?_, fun th6 th7 g P I6 I7 dP dI6 dI7 h ↦ ?_⟩
  · intro G h0 hc
    have h : mindValue (G.state t) m b a - mindValue (G.state 0) m b a =
        (∫ s in (0:ℝ)..t, E.mind.presence (mindTrace (G.state s) m) * E.mind.η b *
          E.mind.response (assembledResidual E.mind.drift (G.input s) (G.state s) a) b) +
        G.driver t.toNNReal (.inr (.inr (.inl (m, b, a)))) := actual_value_accounting G t ht m b a
    linarith
  · have e : th6 * ((I7 + dI7) - g * (P + dP)) - th7 * ((I6 + dI6) - g * (P + dP)) =
        (th6 * (I7 - g * P) - th7 * (I6 - g * P)) -
          (th7 * dI6 - th6 * dI7 + g * (th6 - th7) * dP) := by ring
    linarith

/-- 13.20 clause 8 ((MX9) and the dependence directions); ORDER O27. Every part moving for the
balance; the remaining displayed arguments fixed for each local direction. Admission: an admitted
instance I. Own conditions as displayed. Supplied step: none; a balance condition, not a fixed point
shown to exist or attract. Conclusion (MX9): the complete drift vanishes exactly when x_i=𝒯_i,
r_i=x_i, every structural bracket vanishes and c_i·k(𝒦−Π/τ)=0 (M>0 cancels); an active receiver's
row is W_ij=c_j[βx_i+(1−β)e_i]/[βx_i+(1−β)Σ_zc_zx_z], an inactive one's balances exactly when every
presence is zero or its prediction equals its drive; with no presence rate, some positive presence
and k^{−1}(0)={0}, the value balance is Π=τ𝒦, choosing no individual value. Directions: the writer's
first variation is ΔC·ηk+CΔηk+Cη(J_kΔδ) with Δδ=Δ𝒦+Σ_z[(ΔĊ_z−ΔC_z/τ)v_z+𝒽_zΔv_z]+ΠΔτ/τ²; a
normalized share ψ/𝒫 varies by Δψ/𝒫−ψΔ𝒫/𝒫²; at a handoff the receiving numerator is ≥ 0 and the
departing one ≤ 0; the example q:(1,0,0)→(0,1,0) gives (7,1,1)→(3,3,1), shares 1/10→3/8, 7/10→3/8,
third 1/10→1/8, and a retained pulse pool 12 with third share 1/12; the own share can stay zero
(e_i:1→2 against −4); and in the affine corner ∂t/∂ϑ=1/[ν(𝒯−ϑ)], ∂t/∂x⁰=−1/[ν(𝒯−x⁰)],
∂t/∂𝒯=(x⁰−ϑ)/[ν(𝒯−ϑ)(𝒯−x⁰)]. -/
@[clause "13.20" 8]
theorem result_13_20_clause_8 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I) :
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ),
      assembledDrift I.drift u q s = 0 ↔
        (∀ i, mindActivity s i = normalizedTarget I.activity.σ I.activity.g
          (assembledInputs I.drift u q s) i) ∧
        (∀ i l, mindTrace s i l = mindActivity s i) ∧
        (∀ i j, structuralBracket I.drift u q s i j = 0) ∧
        (∀ i b a, I.presence (mindTrace s i) * I.response (fun b' ↦ I.drift.reward u b' -
          ∑ j, I.presence (mindTrace s j) / I.τ a * mindValue s j b' a) b = 0)) ∧
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ), PhysicalMindState s → ∀ i,
      0 < mindActivity s i → ((∀ j, structuralBracket I.drift u q s i j = 0) ↔
        ∀ j, mindRelation s i j = ((1 - I.β) * I.drive (u i) (q i) (mindValue s i) +
          I.β * mindActivity s i) / (I.β * mindActivity s i + (1 - I.β) * presenceLoad I.drift s) *
            I.presence (mindTrace s j))) ∧
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N), mindActivity s i = 0 →
      ((∀ j, structuralBracket I.drift u q s i j = 0) ↔
        (∀ j, I.presence (mindTrace s j) = 0) ∨
          ∑ l, mindRelation s i l * mindActivity s l = I.drive (u i) (q i) (mindValue s i))) ∧
    (∀ (u : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (a : T) (i : Fin N),
      (∀ j, assembledPresenceRate I.drift s j = 0) → 0 < I.presence (mindTrace s i) →
      (∀ z, I.response z = 0 → z = 0) → (∀ y, y = 0 → I.response y = 0) →
      ((∀ b, I.presence (mindTrace s i) * I.response (assembledResidual I.drift u s a) b = 0) ↔
        ∀ b, (∑ j, I.presence (mindTrace s j) * mindValue s j b a) = I.τ a * I.drift.reward u b)) ∧
    (∀ {C η : ℝ → ℝ} {δ : ℝ → Fin n → ℝ} {p C' η' : ℝ} {δ' : Fin n → ℝ}
        {Dk : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} (b : Fin n),
      HasDerivAt C C' p → HasDerivAt η η' p → HasDerivAt δ δ' p →
      HasFDerivAt I.response Dk (δ p) →
      HasDerivAt (fun p ↦ C p * η p * I.response (δ p) b)
        (C' * η p * I.response (δ p) b + C p * η' * I.response (δ p) b + C p * η p * Dk δ' b) p) ∧
    (∀ {K τ : ℝ → ℝ} {Cp Dp vp : Fin N → ℝ → ℝ} {p K' τ' : ℝ} {C' D' v' : Fin N → ℝ},
      τ p ≠ 0 → HasDerivAt K K' p → HasDerivAt τ τ' p → (∀ j, HasDerivAt (Cp j) (C' j) p) →
      (∀ j, HasDerivAt (Dp j) (D' j) p) → (∀ j, HasDerivAt (vp j) (v' j) p) →
      HasDerivAt (fun p ↦ K p + ∑ j, (Dp j p - Cp j p / τ p) * vp j p)
        (K' + ∑ j, ((D' j - C' j / τ p) * vp j p + (Dp j p - Cp j p / τ p) * v' j) +
          (∑ j, Cp j p * vp j p) * τ' / τ p ^ 2) p) ∧
    (∀ {f P : ℝ → ℝ} {f' P' p : ℝ}, HasDerivAt f f' p → HasDerivAt P P' p → P p ≠ 0 →
      HasDerivAt (fun p ↦ f p / P p) (f' / P p - f p * P' / P p ^ 2) p) ∧
    (∀ P ψi ψl Δi Δl : ℝ, 0 ≤ ψi → 0 ≤ ψl → ψi ≤ P → ψl ≤ P → 0 ≤ Δi → Δl ≤ 0 →
      0 ≤ (P - ψi) * Δi - ψi * Δl ∧ (P - ψl) * Δl - ψl * Δi ≤ 0) ∧
    ((3:ℝ) * (1 + 1) + 1 = 7 ∧ (1:ℝ) * (1 + 1) + 1 = 3 ∧ (1:ℝ) + (7 + 1 + 1) = 10 ∧
      (1:ℝ) + (3 + 3 + 1) = 8 ∧ (1:ℝ) / 10 < 3 / 8 ∧ (3:ℝ) / 8 < 7 / 10 ∧ (1:ℝ) / 10 < 1 / 8 ∧
      (1:ℝ) + (7 + 3 + 1) = 12 ∧ max ((1:ℝ) + -4) 0 = 0 ∧ max ((2:ℝ) + -4) 0 = 0) ∧
    (∀ {ν Tg x0 th : ℝ}, 0 < ν → x0 < th → th < Tg →
      HasDerivAt (fun y ↦ -(1 / ν) * Real.log ((Tg - y) / (Tg - x0))) (1 / (ν * (Tg - th))) th ∧
      HasDerivAt (fun y ↦ -(1 / ν) * Real.log ((Tg - th) / (Tg - y))) (-(1 / (ν * (Tg - x0)))) x0 ∧
      HasDerivAt (fun y ↦ -(1 / ν) * Real.log ((y - th) / (y - x0)))
        ((x0 - th) / (ν * (Tg - th) * (Tg - x0))) Tg) := by
  refine ⟨fun u q s ↦ drift_zero_iff A u q s, fun u q s hs i hx ↦ ?_,
    fun u q s i hx ↦ inactive_row_balance I.drift u q s i A.binding_lt_one hx,
    fun u s a i hrate hpos hz hy ↦ (settled_value_condition I.drift u s a hrate
      (A.horizon_positive a).ne' i hpos).2.2 hz hy,
    fun b hC hη hδ hk ↦ valueWriter_variation b hC hη hδ hk,
    fun hτ hK hτd hC hD hv ↦ surprise_variation hτ hK hτd hC hD hv,
    fun {f P f' P' p} hf hP hP0 ↦ ?_, fun P ψi ψl Δi Δl h1 h2 h3 h4 h5 h6 ↦
      ⟨by nlinarith, by nlinarith⟩, by norm_num,
    fun {ν Tg x0 th} hν h1 h2 ↦ crossing_time_partials hν h1 h2⟩
  · have hL : 0 ≤ presenceLoad I.drift s :=
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg (A.presence_nonnegative _ (fun l ↦ hs.2 j l)) (hs.1 j)
    exact active_row_balance I.drift u q s i A.binding_positive A.binding_lt_one hx hL
  · have := hf.div hP hP0
    convert this using 1
    field_simp

/-- 13.20 clause 10 ((MX10)); ORDER O27. Every part moving. Admission-and-adapter: a learning
application on the mind's own noise, the truncation containing the corridor (`hC`) and the input
known within its bound (`hεu`). Own conditions: an action read ℓ_O and a flavour read ℓ_F of the
value coordinates. Supplied step: none. Conclusion (MX10): on one event of mass at least 1−ε, on
which the run is the mind's run on its own noise through H almost surely, at every t ∈ [0,H]: every
affine action score x_i+γ_Oℓ_O^Tv_i (γ_O ≥ 0) is within L_OE, L_O=1+γ_O‖ℓ_O‖₁, of the reference's,
so a reference margin m_O>L_OE keeps every winner above and every rival below the threshold; a
flavour contrast L_van−L_pis is within 2‖ℓ_F‖₁E, so a reference liking difference beyond 2‖ℓ_F‖₁E
keeps the actual preference; and an acquired point contrast whose reference gap exceeds 2E keeps its
order. -/
@[clause "13.20" 10]
theorem result_13_20_clause_10 (S : StateLearning Ω N n T Λ J) (hC : S.Contained)
    (hεu : S.control.εu = 0) :
    MeasurableSet S.run.good ∧ 1 - S.run.control.failure ≤ S.run.data.μ.real S.run.good ∧
    (∀ᵐ z ∂S.run.data.μ, z ∈ S.run.good → S.experiment.OnOwnNoise z S.horizon) ∧
    ∀ z ∈ S.run.good, ∀ t ∈ Icc 0 (S.horizon : ℝ), ∀ (ℓ : T → Fin n → ℝ),
      let E := S.run.control.error
      let L1 := ∑ a, ∑ b, |ℓ a b|
      let Fr := fun i ↦ ∑ a, ∑ b, ℓ a b * S.run.coordinate z (.inr (.inr (.inl (i, b, a)))) t
      let Fb := fun i ↦ ∑ a, ∑ b, ℓ a b * S.run.refCoordinate z (.inr (.inr (.inl (i, b, a)))) t
      (∀ (i : Fin N) (γ : ℝ), 0 ≤ γ →
        |(S.run.coordinate z (.inr (.inl i)) t + γ * Fr i) -
          (S.run.refCoordinate z (.inr (.inl i)) t + γ * Fb i)| ≤ (1 + γ * L1) * E) ∧
      (∀ i j : Fin N, |(Fr i - Fr j) - (Fb i - Fb j)| ≤ 2 * L1 * E) ∧
      (∀ i j : Fin N, 2 * L1 * E < Fb i - Fb j → Fr j < Fr i) ∧
      (∀ (i j : Fin N) (b : Fin n) (a : T),
        2 * E < S.run.refCoordinate z (.inr (.inr (.inl (i, b, a)))) t -
          S.run.refCoordinate z (.inr (.inr (.inl (j, b, a)))) t →
        S.run.coordinate z (.inr (.inr (.inl (j, b, a)))) t <
          S.run.coordinate z (.inr (.inr (.inl (i, b, a)))) t) := by
  obtain ⟨hm, hp, hown, htube⟩ := S.own_tube hC hεu
  refine ⟨hm, hp, hown, fun z hz t ht ℓ ↦ ?_⟩
  intro E L1 Fr Fb
  have hread : ∀ i, |Fr i - Fb i| ≤ L1 * E := fun i ↦
    read2_of_margin ℓ (fun a b ↦ S.run.coordinate z (.inr (.inr (.inl (i, b, a)))) t)
      (fun a b ↦ S.run.refCoordinate z (.inr (.inr (.inl (i, b, a)))) t)
      (fun a b ↦ (htube z hz t ht).2 _)
  have hcon : ∀ i j : Fin N, |(Fr i - Fr j) - (Fb i - Fb j)| ≤ 2 * L1 * E := by
    intro i j
    rw [show (Fr i - Fr j) - (Fb i - Fb j) = (Fr i - Fb i) - (Fr j - Fb j) by ring,
      show 2 * L1 * E = L1 * E + L1 * E by ring]
    exact (abs_sub _ _).trans (add_le_add (hread i) (hread j))
  refine ⟨fun i γ hγ ↦ ?_, hcon, fun i j h ↦ ?_, fun i j b a h ↦
    contrast_of_margin ((htube z hz t ht).2 _) ((htube z hz t ht).2 _) h⟩
  · have hx := (htube z hz t ht).2 (.inr (.inl i))
    rw [show (S.run.coordinate z (.inr (.inl i)) t + γ * Fr i) -
        (S.run.refCoordinate z (.inr (.inl i)) t + γ * Fb i) =
        (S.run.coordinate z (.inr (.inl i)) t - S.run.refCoordinate z (.inr (.inl i)) t) +
          γ * (Fr i - Fb i) by ring, add_mul, one_mul]
    refine (abs_add_le _ _).trans (add_le_add hx ?_)
    rw [abs_mul, abs_of_nonneg hγ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hread i) hγ
  · have := abs_le.mp (hcon i j)
    linarith [this.1]

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory Filter Real
open scoped BigOperators Topology NNReal

/-- 13.16, clause 3; ORDER L41. C2 verifies all activity/trace entrances and equations; its
leading credit integral is exactly eta a b V (2 lambda tau minus 3)/(4 lambda tau). Scope: the
named held comparison. two_trace_comparison: P: a b lam t. E: none. two_trace_leading_credit:
P: a b lam eta tau V. E: hlam, htau. The complete typed inventory and scope are on L41.md. U:
none. An underscore prefix on an unused universally quantified binder retains the same P/E
sort. Each universally quantified component states a proved part of the same clause; no
component is a premise. -/
@[clause "13.16" 3]
theorem result_13_16_clause_3_L41 :
    (∀ (a b lam t : ℝ),
      (a*exp (-lam*0)=a ∧ b*(1-exp (-lam*0))=0 ∧
        a*twoTraceShape lam 0=a ∧ b*(1-twoTraceShape lam 0)=0) ∧
      HasDerivAt (fun s ↦ a*exp (-lam*s)) (lam*(0-a*exp (-lam*t))) t ∧
      HasDerivAt (fun s ↦ b*(1-exp (-lam*s)))
        (lam*(b-b*(1-exp (-lam*t)))) t ∧
      HasDerivAt (fun s ↦ a*twoTraceShape lam s)
        (lam*(a*exp (-lam*t)-a*twoTraceShape lam t)) t ∧
      HasDerivAt (fun s ↦ b*(1-twoTraceShape lam s))
        (lam*(b*(1-exp (-lam*t))-b*(1-twoTraceShape lam t))) t) ∧
    (∀ {a b lam eta tau V : ℝ}
        (_hlam : 0<lam) (_htau : 0<tau),
      IntegrableOn (twoTraceCredit a b lam eta tau
        (fun _ ↦ WithLp.toLp 2 ![0,V])) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0,twoTraceCredit a b lam eta tau
        (fun _ ↦ WithLp.toLp 2 ![0,V]) t)=eta*a*b*V*(2*lam*tau-3)/(4*lam*tau)) := by
  exact ⟨@MindFormal.two_trace_comparison,
    @MindFormal.two_trace_leading_credit⟩

/-- 13.16, clause 4; ORDER L41. C3's printed second-order remainder, both opposite numerical
controls, their strict asymptotic signs, and finite native signs after the complete
discrepancy and original own-noise corridor are charged. Scope: the complete entry conditions;
no additional held part. native_two_trace_certificate: P: Ω, [MeasurableSpace Ω], N n, T Λ J,
[Fintype T], [Fintype Λ], [Fintype J], A, content, bval, q, a b lam eta tau V εin, v u f, Δ.
E: hA, hinput, ha, hb, hlam, heta, htau, hV, verified, hv, hu, veq, ueq, u0, entrance, hΔ,
hΔ0, mismatch. The complete typed inventory and scope are on L41.md. U: none. An underscore
prefix on an unused universally quantified binder retains the same P/E sort. Each universally
quantified component states a proved part of the same clause; no component is a premise. -/
@[clause "13.16" 4]
theorem result_13_16_clause_4_L41 {Ω : Type*} [MeasurableSpace Ω]
    {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (A : StateLearning Ω N n T Λ J) (hA : A.Contained) (hinput : A.control.εu=0)
    (content : Fin 2 → Fin N) (bval : Fin n) (q : T)
    {a b lam eta tau V εin : ℝ} (ha : 0<a) (hb : 0 ≤ b)
    (hlam : 0<lam) (heta : 0 ≤ eta) (htau : 0<tau) (hV : 0<V)
    (v u f : Ω → ℝ → EuclideanSpace ℝ (Fin 2)) (Δ : Ω → ℝ → ℝ)
    (verified : ∀ z t j,v z t j=
      A.run.refCoordinate z (.inr (.inr (.inl (content j,bval,q)))) t)
    (hv : ∀ z ∈ A.run.good,AbsolutelyContinuousOnInterval (v z) 0 A.horizon)
    (hu : ∀ z ∈ A.run.good,AbsolutelyContinuousOnInterval (u z) 0 A.horizon)
    (veq : ∀ z ∈ A.run.good,∀ᵐ t,t ∈ Ioo 0 (A.horizon:ℝ) → HasDerivAt (v z) (f z t) t)
    (ueq : ∀ z,∀ t ∈ Ici (0:ℝ),HasDerivAt (u z)
      (twoTraceWriter a b lam eta tau t (u z t)) t)
    (u0 : ∀ z,u z 0=WithLp.toLp 2 ![0,V])
    (entrance : ∀ z ∈ A.run.good,‖v z 0-u z 0‖ ≤ εin)
    (hΔ : ∀ z ∈ A.run.good,IntervalIntegrable (Δ z) volume 0 (A.horizon:ℝ))
    (hΔ0 : ∀ z ∈ A.run.good,∀ t ∈ Icc 0 (A.horizon:ℝ),0 ≤ Δ z t)
    (mismatch : ∀ z ∈ A.run.good,∀ᵐ t,t ∈ Ioo 0 (A.horizon:ℝ) →
      ‖f z t-twoTraceWriter a b lam eta tau t (v z t)‖ ≤ Δ z t) :
    let H : ℝ := A.horizon
    let lead := eta*a*b*V*(2*lam*tau-3)/(4*lam*tau)
    let B := eta^2*V*exp (eta*(a^2+b^2))*(a^2+b^2)*a*sqrt (a^2+b^2)*
      (1/2+21/(8*(lam*tau))+3/(lam*tau)^2)
    let tail := eta*a*b*V*((1/2:ℝ)*(1+lam*H)^2*exp (-2*lam*H)+
      (lam*H+2)*exp (-lam*H)/(lam*tau))
    let motion := fun z ↦ A.run.control.error+(εin+∫ s in (0:ℝ)..H,Δ z s)*
      exp (∫ s in (0:ℝ)..H,eta*‖twoTracePresence a b lam s‖*
        (‖twoTraceVelocity a b lam s‖+‖twoTracePresence a b lam s‖/tau))
    let actual := fun z ↦ A.run.coordinate z (.inr (.inr (.inl (content 0,bval,q)))) H
    MeasurableSet A.run.good ∧ 1-A.run.control.failure ≤ A.run.data.μ.real A.run.good ∧
    (∀ᵐ z ∂A.run.data.μ,z ∈ A.run.good → A.experiment.OnOwnNoise z A.horizon) ∧
    ∀ z ∈ A.run.good,
      (∃ r : ℝ,Tendsto (fun t ↦ u z t 0) atTop (𝓝 (lead+r)) ∧ |r| ≤ B) ∧
      |actual z-lead| ≤ B+tail+motion z ∧
      (B+tail+motion z<lead → 0<actual z) ∧
      (lead< -(B+tail+motion z) → actual z<0) ∧
      (a=1/10 → b=1/10 → eta=1/1000 → lam*tau=2 → H=20/lam → motion z<V/10000000 →
        ∃ limit : ℝ,Tendsto (fun t ↦ u z t 0) atTop (𝓝 limit) ∧ 0<limit ∧ 0<actual z) ∧
      (a=1/10 → b=1/10 → eta=1/1000 → lam*tau=1 → H=20/lam → motion z<V/10000000 →
        ∃ limit : ℝ,Tendsto (fun t ↦ u z t 0) atTop (𝓝 limit) ∧ limit<0 ∧ actual z<0) := by
  exact MindFormal.native_two_trace_certificate A hA hinput content bval q ha hb hlam heta htau
    hV v u f Δ verified hv hu veq ueq u0 entrance hΔ hΔ0 mismatch

/-- 13.17, clause 3; ORDER L41. A2 and A3 on both original own-noise histories: complete pool
enclosures give hit, joint-below-awareness and charged conditional intervals and signed
differences. Acts are explicitly held. Scope: the complete entry conditions; no additional
held part. native_history_awareness_contrast: P: Ω, [MeasurableSpace Ω], N n, T Λ J, [Fintype
T], [Fintype Λ], [Fintype J], E, H, i d, a, query, good, ε, jl ju pl pu owner, lo hi, Flo Fhi.
E: horizon, acts_held, hm, hgood, jl0, pl0, bounds, owner_bound, subbar, lo_eq, hi_eq, hlo,
hhi, passage_lo, passage_hi. The complete typed inventory and scope are on L41.md. U: none. An
underscore prefix on an unused universally quantified binder retains the same P/E sort. Each
universally quantified component states a proved part of the same clause; no component is a
premise. -/
@[clause "13.17" 3]
theorem result_13_17_clause_3_L41 {Ω : Type*} [MeasurableSpace Ω]
    {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (E : Fin 2 → StateExperiment Ω N n T Λ J) (H : ℝ≥0) (i d : Fin N) (a : ℝ)
    (horizon : ∀ k,H ≤ (E k).horizon)
    (query : Fin N → ℝ)
    (acts_held : ∀ k z t,((E k).own.data.toPhysicalNoiseData.globalData z).input t=query)
    (good : Fin 2 → Set Ω) (hm : ∀ k,MeasurableSet (good k)) (ε : Fin 2 → ℝ)
    (hgood : ∀ k,1-ε k ≤ (E k).ground.μ.real (good k))
    (jl ju pl pu owner : Fin 2 → ℝ → ℝ)
    (jl0 : ∀ k,∀ t  ∈  Icc 0 (H:ℝ),0 ≤ jl k t)
    (pl0 : ∀ k,∀ t  ∈  Icc 0 (H:ℝ),0<pl k t)
    (bounds : ∀ k,∀ z  ∈  good k,∀ t  ∈  Icc 0 (H:ℝ),
      let G := (E k).own.data.toPhysicalNoiseData.globalData z
      jl k t ≤ G.J t i ∧ G.J t i ≤ ju k t ∧
      pl k t ≤ G.data.activity.σ+∑ j  ∈  Finset.univ.erase i,G.J t j ∧
      G.data.activity.σ+∑ j  ∈  Finset.univ.erase i,G.J t j ≤ pu k t)
    (owner_bound : ∀ k,∀ z  ∈  good k,∀ t  ∈  Icc 0 (H:ℝ),
      mindActivity (((E k).own.data.toPhysicalNoiseData.globalData z).state t) d ≤ owner k t)
    (subbar : ∀ k,∀ t  ∈  Icc 0 (H:ℝ),owner k t<a)
    (lo hi : Fin 2 → ℝ → ℝ)
    (lo_eq : ∀ k t,lo k t=max (jl k t/(jl k t+pu k t)-(E k).mind.activity.g) 0)
    (hi_eq : ∀ k t,hi k t=max (ju k t/(ju k t+pl k t)-(E k).mind.activity.g) 0)
    (hlo : ∀ k,IntervalIntegrable (lo k) volume 0 H)
    (hhi : ∀ k,IntervalIntegrable (hi k) volume 0 H)
    (Flo Fhi : Fin 2 → ℝ)
    (passage_lo : ∀ k,Flo k ≤ (E k).ground.μ.real {z | scalarHit a
      (actualScalarOUPath (E k).own.data.toPhysicalNoiseData H i (lo k) (hlo k) z)})
    (passage_hi : ∀ k,(E k).ground.μ.real {z | scalarHit a
      (actualScalarOUPath (E k).own.data.toPhysicalNoiseData H i (hi k) (hhi k) z)} ≤ Fhi k) :
    let hit := fun k ↦ {z | ∃ t  ∈  Icc 0 (H:ℝ),a ≤ 
      mindActivity (((E k).own.data.toPhysicalNoiseData.globalData z).state t) i}
    let below := fun k ↦ {z | ∀ t  ∈  Icc 0 (H:ℝ),
      mindActivity (((E k).own.data.toPhysicalNoiseData.globalData z).state t) d<a}
    let lower := fun k ↦ max 0 (Flo k-ε k)
    let upper := fun k ↦ min 1 (Fhi k+ε k)
    let probability := fun k ↦ (E k).ground.μ.real (hit k)
    let joint := fun k ↦ (E k).ground.μ.real (hit k∩below k)
    let conditional := fun k ↦ joint k/(E k).ground.μ.real (below k)
    (∀ k,∀ᵐ z ∂(E k).ground.μ,∀ t ≤ H,
      (((E k).own.data.toPhysicalNoiseData.globalData z).path t).val=
        (E k).bridge.globalState t z) ∧
    (∀ k,probability k ∈ Icc (lower k) (upper k) ∧
      joint k ∈ Icc (lower k) (upper k) ∧ 1-ε k ≤ (E k).ground.μ.real (below k)) ∧
    probability 1-probability 0 ∈ Icc (lower 1-upper 0) (upper 1-lower 0) ∧
    joint 1-joint 0 ∈ Icc (lower 1-upper 0) (upper 1-lower 0) ∧
    ((∀ k,ε k<1) → conditional 1-conditional 0 ∈ 
      Icc (lower 1-min 1 (upper 0/(1-ε 0))) (min 1 (upper 1/(1-ε 1))-lower 0)) ∧
    (∀ (margin : ℝ), 0 < margin → lower 0 - upper 1 ≥ margin →
      probability 0 - probability 1 ≥ margin) ∧
    (∀ (margin : ℝ), 0 < margin → lower 1 - upper 0 ≥ margin →
      probability 1 - probability 0 ≥ margin) := by
  exact MindFormal.native_history_awareness_contrast E H i d a horizon query acts_held good hm ε
    hgood jl ju pl pu owner jl0 pl0 bounds owner_bound subbar lo hi lo_eq hi_eq hlo hhi Flo Fhi
    passage_lo passage_hi

/-- 13.18, clause 2; ORDER L41. Every positive-duration finite calendar covering all hub templates
converges geometrically to the common calibrated bank selected by the entering null contrast;
the rate and fixed point are derived. Scope: the named held comparison. hub_repeated_contexts:
P: m, p h eta tau, duration, order, K, x. E: hp, hh, he, ht, hd, covers. The complete typed
inventory and scope are on L41.md. U: none. An underscore prefix on an unused universally
quantified binder retains the same P/E sort. Each universally quantified component states a
proved part of the same clause; no component is a premise. -/
@[clause "13.18" 2]
theorem result_13_18_clause_2_L41 {m : ℕ} {p h eta tau : ℝ}
    (hp : 0<p) (hh : 0<h) (he : 0<eta) (ht : 0<tau)
    (duration : Fin m → ℝ) (hd : ∀ i,0<duration i)
    (order : List (Fin m)) (covers : ∀ i,i ∈ order)
    (K : Fin m → ℝ) (x : EuclideanSpace ℝ (Option (Fin m))) :
    let F := hubTemplate h p
    let α := fun i ↦ 1-Real.exp (-eta*‖F i‖^2*duration i/tau)
    let star := hubSelected h p tau (hubNull h p x) K
    let cycle := fun y ↦ order.foldl (fun z i ↦ contextPhase (F i) (α i) tau (K i) z) y
    (∀ i,inner ℝ (F i) star=tau*K i) ∧ hubNull h p star=hubNull h p x ∧
      (∃ q : ℝ,0 ≤ q ∧ q<1 ∧
        (∀ k : ℕ,‖cycle^[k] x-star‖ ≤ q^k*‖x-star‖) ∧
        Tendsto (fun k : ℕ ↦ cycle^[k] x) atTop (𝓝 star)) := by
  exact MindFormal.hub_repeated_contexts hp hh he ht duration hd order covers K x

/-- 13.18, clause 13; ORDER L41. Repeated omission erases every bank acquired from zero on the
template span; an arbitrary entering invisible contrast survives every repetition. Scope: the
named held comparison. hub_omission_erasure: P: m, p h eta tau, duration, order, acquisition,
acquireFraction delivery. E: hp, hh, he, ht, hd, covers. omission_null_survives: P: E,
[NormedAddCommGroup E], [InnerProductSpace ℝ E], ι, F, α, tau, order, x. E: null. The complete
typed inventory and scope are on L41.md. U: none. An underscore prefix on an unused
universally quantified binder retains the same P/E sort. Each universally quantified component
states a proved part of the same clause; no component is a premise. -/
@[clause "13.18" 13]
theorem result_13_18_clause_13_L41 :
    (∀ {m : ℕ} {p h eta tau : ℝ}
        (_hp : 0<p) (_hh : 0<h) (_he : 0<eta) (_ht : 0<tau)
        (duration : Fin m → ℝ) (_hd : ∀ i,0<duration i)
        (order : List (Fin m)) (_covers : ∀ i,i ∈ order)
        (acquisition : List (Fin m)) (acquireFraction delivery : Fin m → ℝ),
      let F := hubTemplate h p
      let α := fun i ↦ 1-Real.exp (-eta*‖F i‖^2*duration i/tau)
      let acquired := acquisition.foldl
        (fun z i ↦ contextPhase (F i) (acquireFraction i) tau (delivery i) z) 0
      let cycle := fun y ↦ order.foldl (fun z i ↦ contextPhase (F i) (α i) tau 0 z) y
      (∃ q : ℝ,0 ≤ q ∧ q<1 ∧ ∀ k : ℕ,‖cycle^[k] acquired‖ ≤ q^k*‖acquired‖) ∧
        Tendsto (fun k : ℕ ↦ cycle^[k] acquired) atTop (𝓝 0)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        {ι : Type*} (F : ι → E) (α : ι → ℝ) (tau : ℝ) (order : List ι) (x : E)
        (_null : ∀ i ∈ order,inner ℝ (F i) x=0),
      ∀ k : ℕ,(fun y ↦ order.foldl (fun z i ↦ contextPhase (F i) (α i) tau 0 z) y)^[k] x=x) := by
  exact ⟨@MindFormal.hub_omission_erasure,
    @MindFormal.omission_null_survives⟩

/-- 13.18, clause 18; ORDER L41. P11 across arbitrary finite template transitions, with complete
coefficient, delivery, entrance and native corridor errors charged before value, contrast and
linear-read transfers. Scope: the complete entry conditions; no additional held part.
native_template_error: P: Ω, [MeasurableSpace Ω], N n, T Λ J, [Fintype T], [Fintype Λ],
[Fintype J], A, b, a, v u C D F, K L, eta tau Vref εin. E: hA, hinput, he, ht, verified, hv,
hu, veq, ueq, ub, entrance, hd, hf. The complete typed inventory and scope are on L41.md. U:
none. An underscore prefix on an unused universally quantified binder retains the same P/E
sort. Each universally quantified component states a proved part of the same clause; no
component is a premise. -/
@[clause "13.18" 18]
theorem result_13_18_clause_18_L41 {Ω : Type*} [MeasurableSpace Ω]
    {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (A : StateLearning Ω N n T Λ J) (hA : A.Contained) (hinput : A.control.εu=0)
    (b : Fin n) (a : T) (v u C D F : Ω → ℝ → EuclideanSpace ℝ (Fin N))
    (K L : Ω → ℝ → ℝ) {eta tau Vref εin : ℝ} (he : 0 ≤ eta) (ht : 0<tau)
    (verified : ∀ z t i,v z t i=A.run.refCoordinate z (.inr (.inr (.inl (i,b,a)))) t)
    (hv : ∀ z ∈ A.run.good,AbsolutelyContinuousOnInterval (v z) 0 A.horizon)
    (hu : ∀ z ∈ A.run.good,AbsolutelyContinuousOnInterval (u z) 0 A.horizon)
    (veq : ∀ z ∈ A.run.good,∀ᵐ t,t ∈ Ioo 0 (A.horizon:ℝ) → HasDerivAt (v z)
      ((eta*(K z t+inner ℝ (D z t) (v z t)-inner ℝ (C z t) (v z t)/tau)) • C z t) t)
    (ueq : ∀ z ∈ A.run.good,∀ᵐ t,t ∈ Ioo 0 (A.horizon:ℝ) → HasDerivAt (u z)
      ((eta*(L z t-inner ℝ (F z t) (u z t)/tau)) • F z t) t)
    (ub : ∀ z ∈ A.run.good,∀ t ∈ Icc 0 (A.horizon:ℝ),‖u z t‖ ≤ Vref)
    (entrance : ∀ z ∈ A.run.good,‖v z 0-u z 0‖ ≤ εin)
    (hd : ∀ z ∈ A.run.good,IntervalIntegrable
      (fun t ↦ eta*(‖C z t‖*‖D z t‖+(‖C z t‖+‖F z t‖)*‖C z t-F z t‖/tau))
      volume 0 (A.horizon:ℝ))
    (hf : ∀ z ∈ A.run.good,IntervalIntegrable
      (fun t ↦ eta*|L z t| *‖C z t-F z t‖+eta*|K z t-L z t| *‖C z t‖)
      volume 0 (A.horizon:ℝ)) :
    let B := fun z ↦ A.run.control.error+
      templateErrorBudget (C z) (D z) (F z) (K z) (L z) eta tau A.horizon Vref εin
    MeasurableSet A.run.good ∧ 1-A.run.control.failure ≤ A.run.data.μ.real A.run.good ∧
    (∀ᵐ z ∂A.run.data.μ,z ∈ A.run.good → A.experiment.OnOwnNoise z A.horizon) ∧
    (∀ z ∈ A.run.good,∀ t ∈ Icc 0 (A.horizon:ℝ),
      (∀ i,|A.run.coordinate z (.inr (.inr (.inl (i,b,a)))) t-u z t i| ≤ B z) ∧
      (∀ i,(B z<u z t i → 0<A.run.coordinate z (.inr (.inr (.inl (i,b,a)))) t) ∧
        (u z t i < -B z → A.run.coordinate z (.inr (.inr (.inl (i,b,a)))) t<0)) ∧
      (∀ i j,2*B z<u z t i-u z t j →
        A.run.coordinate z (.inr (.inr (.inl (j,b,a)))) t<
          A.run.coordinate z (.inr (.inr (.inl (i,b,a)))) t) ∧
      (∀ ℓ : Fin N → ℝ,
        |(∑ i,ℓ i*A.run.coordinate z (.inr (.inr (.inl (i,b,a)))) t)-
          ∑ i,ℓ i*u z t i| ≤ (∑ i,|ℓ i|)*B z)) := by
  exact MindFormal.native_template_error A hA hinput b a v u C D F K L he ht verified hv hu veq
    ueq ub entrance hd hf

/-- 13.19, clause 8; ORDER L41. VF9 forms the combined scalar loading before its source norm,
proves the exact stopped exponential tail and simultaneous native history signs, and includes
zero loading almost surely. Scope: the complete entry conditions; no additional held part.
value_read_tail: P: Ω, [MeasurableSpace Ω], N n, T Λ J, [Fintype T], [Fintype Λ], [Fintype J],
E, w, ℓ, H, b Γ. E: hH, hb. value_read_certificate: P: Ω, [MeasurableSpace Ω], N n, T Λ J,
[Fintype T], [Fintype Λ], [Fintype J], E, w, ℓ, H, b Γ ε, enclosure. E: hH, hb, hm, he, hl.
value_read_zero_loading: P: Ω, [MeasurableSpace Ω], N n, T Λ J, [Fintype T], [Fintype Λ],
[Fintype J], E, w, ℓ, H. E: hH. The complete typed inventory and scope are on L41.md. U: none.
An underscore prefix on an unused universally quantified binder retains the same P/E sort.
Each universally quantified component states a proved part of the same clause; no component is
a premise. -/
theorem result_13_19_clause_8_L41 :
    (∀ {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
        [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)
        (w : Fin N) (ℓ : T → Fin n → ℝ) {H : ℝ≥0} (_hH : H≤E.horizon)
        {b Γ : ℝ} (_hb : 0<b),
      E.ground.μ.real {z | (∃ t≤H,b≤|E.linearNoise (valueReadRow w ℓ) t z|) ∧
        E.LinearLoadingBound (valueReadRow w ℓ) H Γ z} ≤
        (if Γ=0 then 0 else 2*Real.exp (-b^2/(2*(Γ^2*H))))) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
        [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)
        (w : Fin N) (ℓ : T → Fin n → ℝ) {H : ℝ≥0} (_hH : H≤E.horizon)
        {b Γ ε : ℝ} (_hb : 0<b) (enclosure : Set Ω) (_hm : MeasurableSet enclosure)
        (_he : 1-ε≤E.ground.μ.real enclosure)
        (_hl : ∀ z∈enclosure,E.LinearLoadingBound (valueReadRow w ℓ) H Γ z),
      ∃ good : Set Ω,MeasurableSet good ∧ good⊆enclosure ∧
        1-min 1 (ε+(if Γ=0 then 0 else 2*Real.exp (-b^2/(2*(Γ^2*H)))))≤
          E.ground.μ.real good ∧
        ∀ z∈good,∀ t∈Icc 0 (H:ℝ),
          let G := E.own.data.toPhysicalNoiseData.globalData z
          let F := fun s ↦ ∑ a,∑ b,ℓ a b*mindValue (G.state s) w b a
          let drift := ∫ s in (0:ℝ)..t,G.data.presence (mindTrace (G.state s) w)*
            ∑ a,∑ b,ℓ a b*(G.data.η b*
              G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b)
          F t-F 0∈Icc (drift-b) (drift+b) ∧
            (drift< -b → F t<F 0) ∧ (b<drift → F 0<F t)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω]
        {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
        (E : StateExperiment Ω N n T Λ J) (w : Fin N) (ℓ : T → Fin n → ℝ)
        {H : ℝ≥0} (_hH : H≤E.horizon),
      ∀ᵐ z ∂E.ground.μ,E.LinearLoadingBound (valueReadRow w ℓ) H 0 z →
        ∀ t≤H,E.linearNoise (valueReadRow w ℓ) t z=0) := by
  exact ⟨@MindFormal.value_read_tail,
    @MindFormal.value_read_certificate,
    @MindFormal.value_read_zero_loading⟩

end
end MindFormal
set_option linter.style.longLine false


namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators Topology

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

set_option linter.style.longLine false

/-- 13.23 clauses 1–3 and 9–11, VI4.C8/VI4.4; L42.
P: C is any admitted own-noise learning application, a/b the read horizon/element,
window/cue/juice/omitted its finite recording windows, calibration/R0/g/a0 the
stated firing read and tolerance. E: hC and hu close the existing full-history
corridor; within and the three subset tests locate the reads; hLQ/local_bound
bound the COMPLETE prediction on every physical state of its enclosure;
delivery and calibration_bound charge input and read mismatch. baseline, gain,
range_small and range_omitted keep the calibration in its firing range.
cue_margin is the positive-credit/rising-presence reference test, juice_margin
the complete temporal-calibration test, omission/omitted_margin the positive
unmet forecast. No actual signal, act or failure probability is supplied.
The same computed own-noise event protects a positive cue burst, a delivered
response smaller than g*a0, and a nonnegative omission dip below baseline.
All writers, horizons, focus, returns and state-dependent noise remain active. -/
@[clause "13.23" 1 2 3 9 10 11]
theorem result_13_23_windows_L42
    (C : StateLearning Ω N n T Λ J) (hC : C.Contained) (hu : C.control.εu = 0)
    (a : T) (b : Fin n) (window cue juice omitted : Ω → Set ℝ)
    (within : ∀ z, window z ⊆ Icc 0 (C.horizon : ℝ))
    (cue_subset : ∀ z, cue z ⊆ window z)
    (juice_subset : ∀ z, juice z ⊆ window z)
    (omitted_subset : ∀ z, omitted z ⊆ window z)
    {LQ dK dread R0 g a0 : ℝ} (hLQ : 0 ≤ LQ)
    (local_bound : ∀ z ∈ C.run.good, ∀ t ∈ window z,
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s - C.run.refState z t‖ ≤ C.run.control.error →
      |SignalWindows.prediction C.run.data.toPhysicalNoiseData.data s a b -
        SignalWindows.prediction C.run.data.toPhysicalNoiseData.data (C.run.refState z t) a b| ≤
        LQ * ‖s - C.run.refState z t‖)
    (delivery : ∀ z ∈ C.run.good, ∀ t ∈ window z,
      |C.run.data.toPhysicalNoiseData.data.reward
        ((C.run.data.toPhysicalNoiseData.globalData z).input t) b -
        C.run.data.toPhysicalNoiseData.data.reward ((C.reference z).input t) b| ≤ dK)
    (calibration : Ω → ℝ → ℝ)
    (calibration_bound : ∀ z ∈ C.run.good, ∀ t ∈ window z, |calibration z t| ≤ dread)
    (baseline : 0 ≤ R0) (gain : 0 < g) (range_small : g * a0 ≤ R0)
    (cue_margin : ∀ z ∈ C.run.good, ∀ t ∈ cue z,
      LQ * C.run.control.error + dK + dread < C.run.refSurprise z a b t)
    (juice_margin : ∀ z ∈ C.run.good, ∀ t ∈ juice z,
      |C.run.refSurprise z a b t| + (LQ * C.run.control.error + dK + dread) < a0)
    (omission : ∀ z ∈ C.run.good, ∀ t ∈ omitted z,
      C.run.data.toPhysicalNoiseData.data.reward ((C.reference z).input t) b = 0)
    (omitted_margin : ∀ z ∈ C.run.good, ∀ t ∈ omitted z,
      LQ * C.run.control.error + dK + dread <
        SignalWindows.prediction C.run.data.toPhysicalNoiseData.data (C.run.refState z t) a b)
    (range_omitted : ∀ z ∈ C.run.good, ∀ t ∈ omitted z,
      0 ≤ R0 + g * (C.run.refSurprise z a b t - (LQ * C.run.control.error + dK + dread))) :
    MeasurableSet C.run.good ∧
    1 - C.run.control.failure ≤ C.run.data.μ.real C.run.good ∧
    (∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good → C.experiment.OnOwnNoise z C.horizon) ∧
    (∀ z ∈ C.run.good, ∀ t ∈ cue z,
      R0 < SignalWindows.firing C a b calibration R0 g z t ∧
      0 ≤ SignalWindows.firing C a b calibration R0 g z t) ∧
    (∀ z ∈ C.run.good, ∀ t ∈ juice z,
      |SignalWindows.firing C a b calibration R0 g z t - R0| < g * a0 ∧
      0 ≤ SignalWindows.firing C a b calibration R0 g z t) ∧
    (∀ z ∈ C.run.good, ∀ t ∈ omitted z,
      SignalWindows.firing C a b calibration R0 g z t < R0 ∧
      0 ≤ SignalWindows.firing C a b calibration R0 g z t) := by
  obtain ⟨hm,hp,ho,he⟩ := SignalWindows.error C hC hu a b window within hLQ
    local_bound delivery calibration calibration_bound
  exact ⟨hm,hp,ho,
    SignalWindows.positive (fun z hz t ht ↦ he z hz t (cue_subset z ht))
      baseline gain cue_margin,
    SignalWindows.small (fun z hz t ht ↦ he z hz t (juice_subset z ht))
      gain range_small juice_margin,
    SignalWindows.negative (fun z hz t ht ↦ he z hz t (omitted_subset z ht))
      gain omission omitted_margin range_omitted⟩

/-- 13.24 clauses 1 and 3, L42. P: C, eating content i, its horizon a,
ell and gamma are the intervention/read mapping. E: hC/hu close the complete
own-noise history; hg and h_read declare the activity-plus-value read;
h_target bounds the full depleted target and h_liking the continuing eating
bank, throughout the observation; margin is VI5.2's upper bound plus the
computed score error strictly below the action bar. Every native eating slot
is excluded, while other actions and all value/gain/focus dynamics continue.
The catalog's VI5.1 label denotes the source's VI5.2 eating display. -/
theorem result_13_24_eating_L42
    (C : StateLearning Ω N n T Λ J) (hC : C.Contained) (hu : C.control.εu = 0)
    (i : Fin N) (a : T) (ell : Fin n → ℝ) {gamma Tcap Lcap : ℝ} (hg : 0 ≤ gamma)
    (h_read : ∀ r : NativeReadState n T,
      C.run.data.reads.output r = r.val.1 + gamma * ∑ b, ell b * r.val.2 b a)
    (h_target : ∀ z ∈ C.run.good, ∀ t ∈ Ioc 0 (C.horizon : ℝ),
      (C.reference z).target i t ≤ Tcap)
    (h_liking : ∀ z ∈ C.run.good, ∀ t ∈ Icc 0 (C.horizon : ℝ),
      ApproachAndLiking.liking (C.run.refState z t) i a ell ≤ Lcap)
    (margin : ∀ z ∈ C.run.good,
      max (C.run.refAct z i 0) Tcap + gamma * Lcap +
        (1 + gamma * ∑ b, |ell b|) * C.run.control.error < C.run.data.reads.actionBar) :
    MeasurableSet C.run.good ∧
    1 - C.run.control.failure ≤ C.run.data.μ.real C.run.good ∧
    (∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good → C.experiment.OnOwnNoise z C.horizon) ∧
    ∀ z ∈ C.run.good, ∀ k t, ((C.run.schedule z).search k).event ≠ some (t,i) :=
  ApproachAndLiking.excluded C hC hu i a ell hg h_read h_target h_liking margin

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators Topology

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- 13.24 clauses 2 and 4, VI5.4; L42. P: D/C are the depleted/control
applications on the common preparation measure hmu; s, a, ell and window are
the separate sucrose mapping and observation. E: hD/hC and huD/huC close both
full histories; withinD/withinC locate the same reads; positiveD/positiveC
and close are the three reference retention/measurement margins, paying each
computed value-read error once. Both actual liking reads exceed cutoff and
differ by less than tolerance on a measurable joint event of mass at least
1-failureD-failureC. The two original minds are on their own noise there
almost surely. Neither bank, oral delivery, attention nor actions are held.
The catalog's VI5.2 label denotes the source's VI5.1/VI5.4 liking argument. -/
theorem result_13_24_liking_L42
    (D C : StateLearning Ω N n T Λ J) (hD : D.Contained) (hC : C.Contained)
    (huD : D.control.εu = 0) (huC : C.control.εu = 0)
    (hmu : C.run.data.μ = D.run.data.μ)
    (s : Fin N) (a : T) (ell : Fin n → ℝ) (window : Ω → Set ℝ)
    (withinD : ∀ z, window z ⊆ Icc 0 (D.horizon : ℝ))
    (withinC : ∀ z, window z ⊆ Icc 0 (C.horizon : ℝ)) {cutoff tolerance : ℝ}
    (positiveD : ∀ z ∈ D.run.good ∩ C.run.good, ∀ t ∈ window z,
      cutoff + (∑ b, |ell b|) * D.run.control.error <
        ApproachAndLiking.liking (D.run.refState z t) s a ell)
    (positiveC : ∀ z ∈ D.run.good ∩ C.run.good, ∀ t ∈ window z,
      cutoff + (∑ b, |ell b|) * C.run.control.error <
        ApproachAndLiking.liking (C.run.refState z t) s a ell)
    (close : ∀ z ∈ D.run.good ∩ C.run.good, ∀ t ∈ window z,
      |ApproachAndLiking.liking (D.run.refState z t) s a ell -
        ApproachAndLiking.liking (C.run.refState z t) s a ell| +
        (∑ b, |ell b|) * D.run.control.error +
        (∑ b, |ell b|) * C.run.control.error < tolerance) :
    MeasurableSet (D.run.good ∩ C.run.good) ∧
    1 - D.run.control.failure - C.run.control.failure ≤
      D.run.data.μ.real (D.run.good ∩ C.run.good) ∧
    (∀ᵐ z ∂D.run.data.μ, z ∈ D.run.good ∩ C.run.good →
      D.experiment.OnOwnNoise z D.horizon ∧ C.experiment.OnOwnNoise z C.horizon) ∧
    ∀ z ∈ D.run.good ∩ C.run.good, ∀ t ∈ window z,
      cutoff < ApproachAndLiking.liking
        ((D.run.data.toPhysicalNoiseData.globalData z).state t) s a ell ∧
      cutoff < ApproachAndLiking.liking
        ((C.run.data.toPhysicalNoiseData.globalData z).state t) s a ell ∧
      |ApproachAndLiking.liking ((D.run.data.toPhysicalNoiseData.globalData z).state t) s a ell -
        ApproachAndLiking.liking ((C.run.data.toPhysicalNoiseData.globalData z).state t) s a ell| <
          tolerance := by
  obtain ⟨hmD,hpD,hoD,_⟩ := D.own_tube hD huD
  obtain ⟨hmC,hpC,hoC,_⟩ := C.own_tube hC huC
  rw [hmu] at hpC hoC
  refine ⟨hmD.inter hmC,?_,?_,
    ApproachAndLiking.preserved D C s a ell window withinD withinC positiveD positiveC close⟩
  · have h := measureReal_union_add_inter (μ := D.run.data.μ) (s := D.run.good) hmC
    have hu := measureReal_le_one (μ := D.run.data.μ) (s := D.run.good ∪ C.run.good)
    linarith
  · filter_upwards [hoD,hoC] with z hd hc hz
    exact ⟨hd hz.1,hc hz.2⟩

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- 13.25 clause 3 (VI6.1); L42. P: E is any admitted state-dependent-noise
experiment, z a draw, i drawing, ell the declared fixed desirability projection,
s/t the read endpoints and d the credit rate. E: hs/hst locate the interval;
complete_credit is the entry's complete projected omission-credit condition,
not a signal or value-loss hypothesis. The original intrinsic deliveries,
all companion forecasts, every element's own eta and the mixed response stay
inside that condition. The exact III increment and duration loss are proved
on E's own constructed history, with its ORIGINAL innovation increment.
The final implication identifies precisely the innovation allowance needed
for a strict loss; no noise event, chance or native act is assumed. -/
@[clause "13.25" 3]
theorem result_13_25_credit_L42
    (E : StateExperiment Ω N n T Λ J) (z : Ω) (i : Fin N) (ell : T → Fin n → ℝ)
    {s t d : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (complete_credit : ∀ w ∈ Icc s t, OmissionCredit.credit (E.supportHistory z) i ell w ≤ -d) :
    OmissionCredit.value (E.supportHistory z) i ell t -
      OmissionCredit.value (E.supportHistory z) i ell s =
      (∫ w in s..t, OmissionCredit.credit (E.supportHistory z) i ell w) +
        (OmissionCredit.innovation (E.supportHistory z) i ell t -
          OmissionCredit.innovation (E.supportHistory z) i ell s) ∧
    OmissionCredit.value (E.supportHistory z) i ell t -
      OmissionCredit.value (E.supportHistory z) i ell s ≤ -d * (t-s) +
        (OmissionCredit.innovation (E.supportHistory z) i ell t -
          OmissionCredit.innovation (E.supportHistory z) i ell s) ∧
    (OmissionCredit.innovation (E.supportHistory z) i ell t -
        OmissionCredit.innovation (E.supportHistory z) i ell s < d * (t-s) →
      OmissionCredit.value (E.supportHistory z) i ell t <
        OmissionCredit.value (E.supportHistory z) i ell s) :=
  ⟨OmissionCredit.accounting _ i ell hs hst,
    OmissionCredit.loss _ i ell hs hst complete_credit⟩

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
open MarkerOccupation
/-- 13.25 clause 7, VI6.5 and the first VI6.6 bound; L42.
P: C/H/marker/reference declare the preparation, observation and the received
context's external time read of the original whole native record.
E: hC/hu close the full-state corridor; label/center/radius and w/initial/next
are the complete score, rival, eligibility and propagated-release margins.
world/hworld/world_mass and stream/measurability/finiteness/duration charge the
conditional context discrepancy and its failures. Integrability and ranges
are measurement regularity. context_map is stated for EVERY candidate record
meeting those windows, so supplies no actual act or occupation time.
The theorem derives every selected native act, retains own state-dependent
noise, and bounds actual occupation error by (2 sum radius+dstream)/H.
For a reference consisting of finite constant bouts, MarkerOccupation.bouts
identifies its fraction with exactly VI6.5's duration sum. -/
@[clause "13.25" 7]
theorem result_13_25_native_bouts_L42 (C : StateLearning Ω N n T Λ J) (hC : C.Contained)
    (hu : C.control.εu = 0) {K : ℕ} {H dstream epsstream : ℝ} (hH : 0 < H)
    (label : Ω → Fin K → Fin N) (center : Ω → Fin K → ℝ) (radius : Fin K → ℝ)
    (hradius : ∀ q, 0 ≤ radius q)
    (w : ∀ z ∈ C.run.good, ∀ q, LearningWindowMargins C.run z (label z q)
      (center z q-radius q) (center z q+radius q))
    (initial : ∀ z (hz : z ∈ C.run.good) (h : 0 < K), (w z hz ⟨0,h⟩).phase ≤ 0)
    (next : ∀ z (hz : z ∈ C.run.good) (q : Fin K) (h : q.val+1 < K),
      (w z hz ⟨q.val+1,h⟩).phase ≤ center z q-radius q+C.run.data.pause false ∧
      center z q+radius q+C.run.data.pause false ≤ center z ⟨q.val+1,h⟩+radius ⟨q.val+1,h⟩)
    (world : Set Ω) (hworld : MeasurableSet world)
    (world_mass : 1-epsstream ≤ C.run.data.μ.real world)
    (stream : Ω → Set ℝ) (stream_measurable : ∀ z, MeasurableSet (stream z))
    (stream_finite : ∀ z, volume (stream z) ≠ ⊤)
    (stream_duration : ∀ z, volume.real (stream z) ≤ dstream)
    (marker : Ω → (ℕ → ActionSlot (Fin N)) → ℝ → ℝ) (reference : Ω → ℝ → ℝ)
    (actual_integrable : ∀ z, IntervalIntegrable (marker z (fun k ↦ C.run.record k z)) volume 0 H)
    (reference_integrable : ∀ z, IntervalIntegrable (reference z) volume 0 H)
    (actual_range : ∀ z hist t, t ∈ Icc 0 H → marker z hist t ∈ Icc 0 1)
    (reference_range : ∀ z t, t ∈ Icc 0 H → reference z t ∈ Icc 0 1)
    (context_map : ∀ z ∈ world, ∀ hist : ℕ → ActionSlot (Fin N),
      (∀ q, (hist q.val).2 = Sum.inl (label z q) ∧
        (hist q.val).1 ∈ Icc (center z q-radius q) (center z q+radius q)) →
      ∀ t ∈ Ioc 0 H,
        t ∉ ((⋃ q, Icc (center z q-radius q) (center z q+radius q)) ∪ stream z) →
        marker z hist t = reference z t) :
    let good := C.run.good ∩ world
    MeasurableSet good ∧
    1-C.run.control.failure-epsstream ≤ C.run.data.μ.real good ∧
    (∀ᵐ z ∂C.run.data.μ, z ∈ good → C.experiment.OnOwnNoise z C.horizon) ∧
    ∀ z ∈ good,
      (∀ q, (C.run.record q.val z).2 = Sum.inl (label z q) ∧
        (C.run.record q.val z).1 ∈ Icc (center z q-radius q) (center z q+radius q)) ∧
      |nativeFraction C H marker z - fraction H (reference z)| ≤
        (2 * (∑ q, radius q) + dstream)/H := by
  exact MarkerOccupation.native_time C hC hu hH label center radius hradius w initial next
    world hworld world_mass stream stream_measurable stream_finite stream_duration marker
    reference actual_integrable reference_integrable actual_range reference_range context_map
end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators
open MarkerOccupation
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
/-- 13.25 clauses 1, 2 and 8, VI6.6; L42. P: C indexes the promised (0),
unexpected (1) and no-award (2) complete histories; hmu is their matched
preparation measure. K/H/label/center/radius/marker/reference declare each
whole-record context measurement. E: hC/hu and w/initial/next are the
entry's full preparation, retention, qualification, rival and release
margins. world/hworld/world_mass and stream/measurable/finite/duration
are the conditional returned-context mapping and its separate failure bill;
context_map concerns every candidate record meeting the windows.
Integral/range assumptions are measurement regularity; hradius,
dstream_nonnegative are allowance domains. occupation_margin and
population_margin are the entry's reference bout and averaged margins,
including both time errors and individual failure masses. They concern
prepared histories, not actual marker time. Every selected actual act is
derived by MarkerOccupation.native_time. Both actual time contrasts and
both expectation contrasts are strictly positive, with the exact additive
VI6.6 lower bounds on one computed union event. No independence, fixed
bank, frozen companion, first-choice proxy or imposed threshold law is used.
The projected-credit lesson feeding the complete prepared score margins is
result_13_25_credit_L42; context time is obtained by integrating the whole
record, with finite references evaluated by MarkerOccupation.bouts. -/
@[clause "13.25" 1 2 8]
theorem result_13_25_histories_L42 (C : Fin 3 → StateLearning Ω N n T Λ J)
    (hC : ∀ r, (C r).Contained) (hu : ∀ r, (C r).control.εu = 0)
    (mu : Measure Ω) (hmu : ∀ r, (C r).run.data.μ = mu)
    (K : Fin 3 → ℕ) {H : ℝ} (hH : 0 < H) (dstream epsstream : Fin 3 → ℝ)
    (label : (r : Fin 3) → Ω → Fin (K r) → Fin N)
    (center : (r : Fin 3) → Ω → Fin (K r) → ℝ)
    (radius : (r : Fin 3) → Fin (K r) → ℝ) (hradius : ∀ r q, 0 ≤ radius r q)
    (w : ∀ r z, z ∈ (C r).run.good → ∀ q, LearningWindowMargins (C r).run z (label r z q)
      (center r z q-radius r q) (center r z q+radius r q))
    (initial : ∀ r z (hz : z ∈ (C r).run.good) (h : 0 < K r),
      (w r z hz ⟨0,h⟩).phase ≤ 0)
    (next : ∀ r z (hz : z ∈ (C r).run.good) (q : Fin (K r)) (h : q.val+1 < K r),
      (w r z hz ⟨q.val+1,h⟩).phase ≤ center r z q-radius r q+(C r).run.data.pause false ∧
      center r z q+radius r q+(C r).run.data.pause false ≤
        center r z ⟨q.val+1,h⟩+radius r ⟨q.val+1,h⟩)
    (world : Fin 3 → Set Ω) (hworld : ∀ r, MeasurableSet (world r))
    (world_mass : ∀ r, 1-epsstream r ≤ mu.real (world r))
    (stream : Fin 3 → Ω → Set ℝ)
    (stream_measurable : ∀ r z, MeasurableSet (stream r z))
    (stream_finite : ∀ r z, volume (stream r z) ≠ ⊤)
    (stream_duration : ∀ r z, volume.real (stream r z) ≤ dstream r)
    (marker : Fin 3 → Ω → (ℕ → ActionSlot (Fin N)) → ℝ → ℝ)
    (reference : Fin 3 → Ω → ℝ → ℝ)
    (actual_integrable : ∀ r z,
      IntervalIntegrable (marker r z (fun k ↦ (C r).run.record k z)) volume 0 H)
    (reference_integrable : ∀ r z, IntervalIntegrable (reference r z) volume 0 H)
    (actual_range : ∀ r z hist t, t ∈ Icc 0 H → marker r z hist t ∈ Icc 0 1)
    (reference_range : ∀ r z t, t ∈ Icc 0 H → reference r z t ∈ Icc 0 1)
    (context_map : ∀ r z, z ∈ world r → ∀ hist : ℕ → ActionSlot (Fin N),
      (∀ q, (hist q.val).2 = Sum.inl (label r z q) ∧
        (hist q.val).1 ∈ Icc (center r z q-radius r q) (center r z q+radius r q)) →
      ∀ t ∈ Ioc 0 H,
        t ∉ ((⋃ q, Icc (center r z q-radius r q) (center r z q+radius r q)) ∪ stream r z) →
        marker r z hist t = reference r z t)
    (measured_integrable : ∀ r, Integrable (nativeFraction (C r) H (marker r)) mu)
    (prepared_integrable : ∀ r, Integrable (fun z ↦ fraction H (reference r z)) mu)
    (dstream_nonnegative : ∀ r, 0 ≤ dstream r)
    (occupation_margin : ∀ z, ∀ q : Fin 2,
      (2*(∑ k, radius q.succ k)+dstream q.succ)/H +
        (2*(∑ k, radius 0 k)+dstream 0)/H <
      fraction H (reference q.succ z)-fraction H (reference 0 z))
    (population_margin : ∀ q : Fin 2,
      (2*(∑ k, radius q.succ k)+dstream q.succ)/H +
        (2*(∑ k, radius 0 k)+dstream 0)/H +
        ((C q.succ).run.control.failure+epsstream q.succ) +
        ((C 0).run.control.failure+epsstream 0) <
      (∫ z, fraction H (reference q.succ z) ∂mu)-(∫ z, fraction H (reference 0 z) ∂mu)) :
    let good := ⋂ r, (C r).run.good ∩ world r
    let Etime := fun r ↦ (2*(∑ k, radius r k)+dstream r)/H
    MeasurableSet good ∧
    1-∑ r, ((C r).run.control.failure+epsstream r) ≤ mu.real good ∧
    (∀ᵐ z ∂mu, z ∈ good → ∀ r, (C r).experiment.OnOwnNoise z (C r).horizon) ∧
    (∀ z ∈ good, ∀ q : Fin 2,
      fraction H (reference q.succ z)-fraction H (reference 0 z)-Etime q.succ-Etime 0 ≤
        nativeFraction (C q.succ) H (marker q.succ) z-nativeFraction (C 0) H (marker 0) z ∧
      nativeFraction (C 0) H (marker 0) z < nativeFraction (C q.succ) H (marker q.succ) z) ∧
    (∀ q : Fin 2,
      (∫ z, fraction H (reference q.succ z) ∂mu)-(∫ z, fraction H (reference 0 z) ∂mu)-
        Etime q.succ-Etime 0-((C q.succ).run.control.failure+epsstream q.succ)-
        ((C 0).run.control.failure+epsstream 0) ≤
      (∫ z, nativeFraction (C q.succ) H (marker q.succ) z ∂mu)-
        (∫ z, nativeFraction (C 0) H (marker 0) z ∂mu) ∧
      (∫ z, nativeFraction (C 0) H (marker 0) z ∂mu) <
        (∫ z, nativeFraction (C q.succ) H (marker q.succ) z ∂mu)) := by
  exact MarkerHistories.compare C hC hu mu hmu K hH dstream epsstream label center radius
    hradius w initial next world hworld world_mass stream stream_measurable stream_finite
    stream_duration marker reference actual_integrable reference_integrable actual_range
    reference_range context_map measured_integrable prepared_integrable dstream_nonnegative
    occupation_margin population_margin
end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {N n : ℕ} {T Λ J : Type*} [Fintype Λ]
/-- 13.23 clause 5, complete VI4.1; L42. P: d/u/s/a/b are arbitrary
whole-mind drift data, input, state, horizon and element. No holds are made:
all contents' D4 presence velocities and forecasts occur in the signal,
and the value drift is precisely current presence times its own eta times
the full vector response. The companion accounting theorem
actual_value_accounting integrates this same identity on every original
PhysicalGlobalData history, retaining its innovation. -/
@[clause "13.23" 5]
theorem result_13_23_complete_L42 (d : MindDriftData (Fin N) n T Λ)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) (a : T) (b : Fin n) :
    assembledResidual d u s a b = d.reward u b-SignalWindows.prediction d s a b ∧
    assembledDrift d u q s (.inr (.inr (.inl (i,b,a)))) =
      d.presence (mindTrace s i)*d.η b*d.response (assembledResidual d u s a) b :=
  ⟨SignalWindows.residual_eq d u s a b,valueDrift_eq d u q s i b a⟩

/-- 13.23 clause 6, the complete matched-state VI4.1 differential test;
L42. P: the differentiable family K/tau/Cp/Dp/vp and its derivatives at p.
E: h_tau excludes a zero horizon; the derivative hypotheses specify the
matched perturbation. Both the changing presence velocity and bank, every
forecast companion and the horizon term are retained. This is a signed
local dependence identity, not a comparison of whole learning histories. -/
@[clause "13.23" 6]
theorem result_13_23_variation_L42 {K tau : ℝ → ℝ} {Cp Dp vp : Fin N → ℝ → ℝ}
    {p K' tau' : ℝ} {C' D' v' : Fin N → ℝ} (h_tau : tau p ≠ 0)
    (hK : HasDerivAt K K' p) (htau : HasDerivAt tau tau' p)
    (hC : ∀ j, HasDerivAt (Cp j) (C' j) p)
    (hD : ∀ j, HasDerivAt (Dp j) (D' j) p)
    (hv : ∀ j, HasDerivAt (vp j) (v' j) p) :
    HasDerivAt (fun p ↦ K p+∑ j, (Dp j p-Cp j p/tau p)*vp j p)
      (K'+∑ j, ((D' j-C' j/tau p)*vp j p+(Dp j p-Cp j p/tau p)*v' j)+
        (∑ j, Cp j p*vp j p)*tau'/tau p^2) p :=
  surprise_variation h_tau hK htau hC hD hv
end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {N n : ℕ} {T Λ J : Type*} [Fintype Λ]
  {I : EquationInstance N n T Λ J} {a : T}
/-- 13.23 clause 7, VI4.2a; L42. P: C/F/b/t/K declare the existing III
comparison, full pattern, element and plateau. E: hk is identity response;
h_presence/h_presence_rate explicitly hold the complete presence-producing
schedule and its derivative, including absent companions; C removes value
innovations by its existing comparison definition. h_delivery is constant
delivery, entering the zero bank, and ht/hΩ/hη/hτ are the stated domain.
Both acquisition size and the exponentially remaining surprise are derived
from C.held. This does not prescribe a native training calendar. -/
@[clause "13.23" 7]
theorem result_13_23_acquisition_L42 (C : ValueComparison I a) (hk : ∀ z, I.response z = z)
    (F : Fin N → ℝ) (b : Fin n) {t K : ℝ} (ht : 0 ≤ t)
    (h_presence : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path w) j) = F j)
    (h_presence_rate : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C.path w) j = 0)
    (hΩ : ∑ j, F j ^ 2 ≠ 0) (hη : I.η b ≠ 0) (hτ : I.τ a ≠ 0)
    (h_delivery : ∀ w ∈ Icc 0 t, I.drift.reward (C.input w) b = K)
    (entering : ∀ j, mindValue (C.path 0) j b a = 0) :
    (∀ i, mindValue (C.path t) i b a =
      I.τ a*F i*K/(∑ j, F j^2)*(1-Real.exp (-(I.η b*(∑ j,F j^2)/I.τ a)*t))) ∧
    assembledResidual I.drift (C.input t) (C.path t) a b =
      K*Real.exp (-(I.η b*(∑ j,F j^2)/I.τ a)*t) := by
  exact ValuePlateaux.zero C hk F b ht h_presence h_presence_rate hΩ hη hτ h_delivery entering

/-- 13.25 clause 4, VI6.2; L42. P: the existing comparison C, distinct
drawing/award contents d/h, presences P/Q, element b, duration t and intrinsic
K. E: hk, h_presence, h_presence_rate, h_delivery are exactly the named
identity, complete fixed-pattern and constant-delivery holds; C removes
innovations. hdh/ht/hΩ/hη/hτ are domains. Both banks keep learning with their
own eta; the complete forecast residual, including intrinsic K, is solved.
The two-content pattern sets every other credited presence to zero only
in this corner, never in the native occupation statements. -/
@[clause "13.25" 4]
theorem result_13_25_omission_corner_L42 (C : ValueComparison I a) (hk : ∀ z, I.response z = z)
    (d h : Fin N) (hdh : d ≠ h) {P Q t K : ℝ} (ht : 0 ≤ t)
    (h_presence : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path w) j) =
      (if j=d then P else if j=h then Q else 0))
    (h_presence_rate : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C.path w) j = 0)
    (b : Fin n) (hΩ : P^2+Q^2 ≠ 0) (hη : I.η b ≠ 0) (hτ : I.τ a ≠ 0)
    (h_delivery : ∀ w ∈ Icc 0 t, I.drift.reward (C.input w) b = K) :
    let Z := P*mindValue (C.path 0) d b a+Q*mindValue (C.path 0) h b a-I.τ a*K
    let e := Real.exp (-(I.η b*(P^2+Q^2)/I.τ a)*t)
    mindValue (C.path t) d b a = mindValue (C.path 0) d b a-P*Z/(P^2+Q^2)*(1-e) ∧
    mindValue (C.path t) h b a = mindValue (C.path 0) h b a-Q*Z/(P^2+Q^2)*(1-e) ∧
    assembledResidual I.drift (C.input t) (C.path t) a b = -Z/I.τ a*e := by
  exact ValuePlateaux.two C hk d h hdh ht h_presence h_presence_rate b hΩ hη hτ h_delivery
end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {noise : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
/-- 13.24 clauses 5 and 6, VI5.3; L42. P: the existing comparison C,
draw z, eating content i, element projection ell and read gamma/omega.
E: h_bank holds the projected bank; h_target holds the COMPLETE activity
target, not its input term. below is the initially subthreshold condition.
The score curve follows from I; the crossing formula, positive time and
exclusion of every earlier crossing follow from that curve. A finite
observation contains the crossing precisely when its time lies in its
horizon. These holds are confined to this read corner. -/
theorem result_13_24_corner_L42 (C : LearningRun Ω N n T Λ J noise) (z : Ω) (i : Fin N)
    (a : T) (ell : Fin n → ℝ) (gamma target bank omega : ℝ)
    (h_bank : ∀ t ∈ Icc 0 (C.horizon : ℝ),
      ApproachAndLiking.liking (C.refState z t) i a ell = bank)
    (h_target : ∀ t ∈ Ioc 0 (C.horizon : ℝ), (C.reference z).target i t = target)
    (below : C.refAct z i 0 < omega-gamma*bank) :
    let nu := C.data.toPhysicalNoiseData.data.activity.ν
    let score := fun t ↦ target+(C.refAct z i 0-target)*Real.exp (-nu*t)+gamma*bank
    (∀ t ∈ Icc 0 (C.horizon : ℝ),
      C.refAct z i t+gamma*ApproachAndLiking.liking (C.refState z t) i a ell = score t) ∧
    (omega-gamma*bank < target →
      let tc := (1/nu)*Real.log ((target-C.refAct z i 0)/(target-(omega-gamma*bank)))
      0 < tc ∧ score tc = omega ∧ ∀ t, 0 ≤ t → t < tc → score t < omega) ∧
    (target ≤ omega-gamma*bank → ∀ t, 0 ≤ t → score t < omega) := by
  exact ⟨ApproachCorner.curve C z i a ell gamma target bank h_bank h_target,
    ApproachCorner.crossing C.data.toPhysicalNoiseData.data.activity.ν_pos below⟩
end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {N n : ℕ} {T Λ J : Type*} [Fintype Λ]
  {I : EquationInstance N n T Λ J} {a : T}
/-- 13.25 clause 5, VI6.3; L42. P: existing III comparison C, drawing d,
award h and projected element b. E: hk/h_presence/h_presence_rate/h_delivery
are the fixed complete-pattern, identity and intrinsic-delivery holds;
ht/hdh/hP/hQ/hA/h_eta/h_tau are domains, calibration is PD=tau K. The
matched no-award course is D because its III drift vanishes. The expected
arm's actual comparison banks are substituted into VI6.3: the award stays
positive, decreases when Q,t are positive, and its drawing loss has the
stated separate element rate. No award bank is frozen. -/
@[clause "13.25" 5]
theorem result_13_25_retained_L42 (C : ValueComparison I a) (hk : ∀ z, I.response z = z)
    (d h : Fin N) (hdh : d ≠ h) {P Q t K : ℝ} (ht : 0 ≤ t)
    (h_presence : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path w) j) =
      (if j=d then P else if j=h then Q else 0))
    (h_presence_rate : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C.path w) j = 0)
    (b : Fin n) (hP : 0 < P) (hQ : 0 ≤ Q) (hA : 0 < mindValue (C.path 0) h b a)
    (h_eta : 0 < I.η b) (h_tau : 0 < I.τ a)
    (h_delivery : ∀ w ∈ Icc 0 t, I.drift.reward (C.input w) b = K)
    (calibration : P*mindValue (C.path 0) d b a=I.τ a*K) :
    let D := mindValue (C.path 0) d b a
    let A := mindValue (C.path 0) h b a
    let e := Real.exp (-(I.η b*(P^2+Q^2)/I.τ a)*t)
    D-mindValue (C.path t) d b a=P*Q*A/(P^2+Q^2)*(1-e) ∧
    mindValue (C.path t) h b a=A*(P^2/(P^2+Q^2)+Q^2/(P^2+Q^2)*e) ∧
    0 < mindValue (C.path t) h b a ∧
    (0 < Q → 0 < t → mindValue (C.path t) h b a < A) := by
  obtain ⟨hd,hh,_⟩ := ValuePlateaux.two C hk d h hdh ht h_presence h_presence_rate b
    (ne_of_gt (by positivity : 0 < P^2+Q^2)) h_eta.ne' h_tau.ne' h_delivery
  dsimp only
  rw [hd,hh]
  exact ValuePlateaux.retained hP hQ hA h_eta h_tau ht calibration

/-- 13.25 clause 6, VI6.4; L42. P: the same existing comparison, element,
comparison entering drawing bank D and expected-arm training offset delta.
E: the complete presence, derivative, identity and intrinsic-delivery holds,
the domain hypotheses and calibration PD=tau K; entering records the
actual difference accumulated before omission. The exact finite-time gap
retains that offset and the award's learning. A positive projected loss must
be tested with this expression, element by element at its own eta. -/
@[clause "13.25" 6]
theorem result_13_25_offset_L42 (C : ValueComparison I a) (hk : ∀ z, I.response z = z)
    (d h : Fin N) (hdh : d ≠ h) {P Q t K D delta : ℝ} (ht : 0 ≤ t)
    (h_presence : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path w) j) =
      (if j=d then P else if j=h then Q else 0))
    (h_presence_rate : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C.path w) j = 0)
    (b : Fin n) (hΩ : P^2+Q^2 ≠ 0) (hη : I.η b ≠ 0) (hτ : I.τ a ≠ 0)
    (h_delivery : ∀ w ∈ Icc 0 t, I.drift.reward (C.input w) b = K)
    (calibration : P*D=I.τ a*K) (entering : mindValue (C.path 0) d b a=D+delta) :
    D-mindValue (C.path t) d b a = -delta+
      P*(P*delta+Q*mindValue (C.path 0) h b a)/(P^2+Q^2)*
        (1-Real.exp (-(I.η b*(P^2+Q^2)/I.τ a)*t)) := by
  obtain ⟨hd,_,_⟩ := ValuePlateaux.two C hk d h hdh ht h_presence h_presence_rate b
    hΩ hη hτ h_delivery
  rw [hd,entering]
  exact ValuePlateaux.calibrated calibration
end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {noise : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
/-- 13.23 clause 8, VI4.2b; L42. P: existing verified reference C,
draw z, cue i, trace l and horizon/element a,b. E: h_target is the fixed
complete cue target; h_activity_zero/h_trace_zero, h_equal_rates,
h_presence/h_derivative, h_identity, h_delivery and h_companions are
exactly this onset corner's entering, linear-presence, equal-rate,
identity, no-delivery and absent-forecast holds. hTc/hbank give the learned positive cue; h_tau is the positive horizon. I and D4 derive the onset profile; III derives the
continuing-learning exponential bank and complete signal. Its unique
positive sign-turn root is reused from 13.15 without freezing that bank. -/
@[clause "13.23" 8]
theorem result_13_23_onset_L42 (C : LearningRun Ω N n T Λ J noise) (z : Ω) (i : Fin N) (l : Λ)
    (a : T) (b : Fin n) {Tc : ℝ}
    (h_target : ∀ t ∈ Ioc 0 (C.horizon : ℝ), (C.reference z).target i t = Tc)
    (h_activity_zero : C.refAct z i 0 = 0)
    (h_trace_zero : mindTrace (C.refState z 0) i l = 0)
    (h_equal_rates : C.data.toPhysicalNoiseData.data.rate l =
      C.data.toPhysicalNoiseData.data.activity.ν)
    (h_presence : ∀ r, C.data.toPhysicalNoiseData.data.presence r = r l)
    (h_derivative : ∀ r k, C.data.toPhysicalNoiseData.data.presenceDerivative r k =
      if k=l then 1 else 0)
    (h_identity : ∀ v, C.data.toPhysicalNoiseData.data.response v = v)
    (h_delivery : ∀ s ∈ Icc 0 (C.horizon : ℝ),
      C.data.toPhysicalNoiseData.data.reward ((C.reference z).input s) b = 0)
    (h_companions : ∀ s ∈ Icc 0 (C.horizon : ℝ), ∀ j, j ≠ i →
      (assembledPresenceRate C.data.toPhysicalNoiseData.data (C.refState z s) j-
        C.refPresence z j s/C.data.toPhysicalNoiseData.data.τ a)*C.refValue z j b a s = 0)
    (hTc : 0 < Tc) (hbank : 0 < C.refValue z i b a 0)
    (h_tau : 0 < C.data.toPhysicalNoiseData.data.τ a) :
    let nu := C.data.toPhysicalNoiseData.data.activity.ν
    let eta := C.data.toPhysicalNoiseData.data.η b
    let tau := C.data.toPhysicalNoiseData.data.τ a
    (∀ t ∈ Icc 0 (C.horizon : ℝ),
      C.refPresence z i t = OnsetCredit.presence Tc nu t ∧
      C.refValue z i b a t = C.refValue z i b a 0 *
        Real.exp (eta*(OnsetCredit.presence Tc nu t)^2/2-
          eta*OnsetCredit.squareIntegral Tc nu t/tau) ∧
      C.refSurprise z a b t = C.refValue z i b a t *
        (OnsetCredit.velocity Tc nu t-OnsetCredit.presence Tc nu t/tau)) ∧
    ∃ zs, Real.log (1+nu*tau) < zs ∧ Real.exp zs=1+(1+nu*tau)*zs ∧
      ∀ t : ℝ, 0 < t → t ≤ C.horizon →
        (0 < C.refSurprise z a b t ↔ t < zs/nu) ∧
        (C.refSurprise z a b t < 0 ↔ zs/nu < t) := by
  intro nu eta tau
  have hv := OnsetCredit.value C z i l a b h_target h_activity_zero h_trace_zero
    h_equal_rates h_presence h_derivative h_identity h_delivery h_companions
  have hp := OnsetCredit.onset C z i l h_target h_activity_zero h_trace_zero
    h_equal_rates h_presence h_derivative
  refine ⟨fun t ht ↦ ⟨(hp t ht).1,hv t ht⟩,?_⟩
  obtain ⟨_,zs,hl,he,hs,_⟩ := result_13_15_clause_3 hTc
    C.data.toPhysicalNoiseData.data.activity.ν_pos
    h_tau
  refine ⟨zs,hl,he,fun t ht hH ↦ ?_⟩
  have hI : t ∈ Icc 0 (C.horizon : ℝ) := ⟨ht.le,hH⟩
  have hpos : 0 < C.refValue z i b a t := by
    rw [(hv t hI).1]
    exact mul_pos hbank (Real.exp_pos _)
  rw [(hv t hI).2,mul_comm]
  exact hs t _ ht hpos
end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {N n : ℕ} {T Λ J : Type*} [Fintype Λ]
/-- 13.23 clause 6, the explicit matched-state signed test; L42.
P: the differentiable reward, horizon, complete presences, velocities and
banks and their perturbations. E: the horizon is nonzero and hK/htau/hC/hD/hv
specify these matched perturbations. The positive and negative directions
are exactly the signs of the full computed variation, including every
companion and the horizon contribution. No whole-history ordering is claimed. -/
@[clause "13.23" 6]
theorem result_13_23_signed_L42 {K tau : ℝ → ℝ} {Cp Dp vp : Fin N → ℝ → ℝ}
    {p K' tau' : ℝ} {C' D' v' : Fin N → ℝ} (h_tau : tau p ≠ 0)
    (hK : HasDerivAt K K' p) (htau : HasDerivAt tau tau' p)
    (hC : ∀ j, HasDerivAt (Cp j) (C' j) p)
    (hD : ∀ j, HasDerivAt (Dp j) (D' j) p)
    (hv : ∀ j, HasDerivAt (vp j) (v' j) p) :
    let signal := fun q ↦ K q+∑ j, (Dp j q-Cp j q/tau q)*vp j q
    let change := K'+∑ j, ((D' j-C' j/tau p)*vp j p+(Dp j p-Cp j p/tau p)*v' j)+
      (∑ j, Cp j p*vp j p)*tau'/tau p^2
    deriv signal p=change ∧ (0 < deriv signal p ↔ 0 < change) ∧
      (deriv signal p < 0 ↔ change < 0) := by
  intro signal change
  have hd : deriv signal p=change :=
    (surprise_variation h_tau hK htau hC hD hv).deriv
  exact ⟨hd,by rw [hd],by rw [hd]⟩

/-- 13.25 clause 5, VI6.3's complete projected comparison; L42.
P: the existing expected and comparison histories E/C, drawing/award d/h,
projection ell, intrinsic reward K, P/Q and duration. E: hk holds identity
response; h_presence_E/C and h_rate_E/C hold their complete patterns;
h_delivery_E/C holds intrinsic delivery; entering matches the prepared
drawing banks and calibration is PD=tau K, element by element. The domain
conditions are ht/hP/hΩ/hη/hτ. Both histories retain III, and the comparison
bank's constancy is proved from its equation. The resulting projected gap
sums the separately rated terms and permits signed projection weights. -/
@[clause "13.25" 5]
theorem result_13_25_projected_L42 {I : EquationInstance N n T Λ J} {a : T}
    (E C : ValueComparison I a) (hk : ∀ z, I.response z = z)
    (d h : Fin N) (hdh : d ≠ h) (ell K : Fin n → ℝ) {P Q t : ℝ} (ht : 0 ≤ t)
    (hP : P ≠ 0) (hΩ : P^2+Q^2 ≠ 0) (hη : ∀ b, I.η b ≠ 0) (hτ : I.τ a ≠ 0)
    (h_presence_E : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (E.path w) j) =
      (if j=d then P else if j=h then Q else 0))
    (h_presence_C : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path w) j) =
      (if j=d then P else if j=h then 0 else 0))
    (h_rate_E : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (E.path w) j = 0)
    (h_rate_C : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C.path w) j = 0)
    (h_delivery_E : ∀ w ∈ Icc 0 t, ∀ b, I.drift.reward (E.input w) b = K b)
    (h_delivery_C : ∀ w ∈ Icc 0 t, ∀ b, I.drift.reward (C.input w) b = K b)
    (entering : ∀ b, mindValue (E.path 0) d b a=mindValue (C.path 0) d b a)
    (calibration : ∀ b, P*mindValue (C.path 0) d b a=I.τ a*K b) :
    (∀ b, mindValue (C.path t) d b a=mindValue (C.path 0) d b a) ∧
    (∑ b, ell b*mindValue (C.path t) d b a)-
        (∑ b, ell b*mindValue (E.path t) d b a)=
      ∑ b, ell b*(P*Q*mindValue (E.path 0) h b a/(P^2+Q^2)*
        (1-Real.exp (-(I.η b*(P^2+Q^2)/I.τ a)*t))) :=
  ValuePlateaux.projected E C hk d h hdh ell K ht hP hΩ hη hτ h_presence_E
    h_presence_C h_rate_E h_rate_C h_delivery_E h_delivery_C entering calibration
end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000 in
-- Elaborate the full raw application family and its probability integrals.
/-- 13.18: VH5.8's universal conditional finite certificate, using its complete H11 alternative for
arbitrary mixed responses. The whole-state allowance and original own-noise failure bill yield
simultaneous finite coordinates, signs/null intervals, contrasts, arbitrary local
read/support/pool observables, complete drift signs, native focus/action prefixes, deferrals,
awareness crossing brackets, two-world errors and seeded preparation mass.
Zero-state/empty-record acquisition and the separately declared attention/grouping preparations
are included; infinite limits remain reference-only.
P: Ω, l55_inst1, N, n, T, Λ, J, l55_inst4,
l55_inst5, l55_inst6, Case, l55_inst8, E, H, refData, R, stream, allowance, loading, mismatch,
d0, L, delta, clearance, failure, μ, l55_inst32.
E: hH, h_allowance, h_stream, h_mass, h_start,
h_d0, h_L, h_delta, h_mismatch, h_budget, h_drift, h_loading, h_clearance, hlaw.
All implicit
type/measure/finiteness instances are P. Inner local read moduli, reference envelope/margin,
template-tail comparison and preparation-law identification conditions are E; their queried
observables, windows, labels and laws are P. No U. -/
@[clause "13.18" 18]
theorem result_13_18_finite_witness_family_L55
    {Ω : Type*}
    [l55_inst1 : MeasurableSpace Ω]
    {N n : ℕ}
    {T Λ J : Type*}
    [l55_inst4 : Fintype T]
    [l55_inst5 : Fintype Λ]
    [l55_inst6 : Fintype J]
    {Case : Type*}
    [l55_inst8 : Fintype Case]
    (E : (a : Case) → StateExperiment Ω N n T Λ J)
    (H : (a : Case) → ℝ≥0)
    (hH : (a : Case) → (H a) ≤ (E a).horizon)
    (refData : (a : Case) → MindDriftData (Fin N) n T Λ)
    (R : (a : Case) → Ω → LearningReference (refData a) (H a))
    (stream : (a : Case) → Set Ω)
    (allowance loading : (a : Case) → CoordinateIndex (Fin N) n T Λ → ℝ)
    (mismatch : (a : Case) → Ω → ℝ → ℝ)
    (d0 L delta clearance : (a : Case) → ℝ)
    (h_allowance : (a : Case) → ∀ c, 0 < (allowance a) c)
    (h_stream : (a : Case) → MeasurableSet (stream a))
    (failure : (a : Case) → ℝ)
    (h_mass : (a : Case) → 1-(failure a) ≤ (E a).ground.μ.real (stream a))
    (h_start : (a : Case) → ∀ ω ∈ (stream a), ‖((E a).start.state ω).val-((R a) ω).start.val‖ ≤ (d0 a))
    (h_d0 : (a : Case) → 0 ≤ (d0 a))
    (h_L : (a : Case) → 0 ≤ (L a))
    (h_delta : (a : Case) → 0 ≤ (delta a))
    (h_mismatch : (a : Case) → ∀ ω ∈ (stream a), IntervalIntegrable ((mismatch a) ω) volume 0 (H a))
    (h_budget : (a : Case) → ∀ ω ∈ (stream a), ∀ t : HorizonTime ((H a) : ℝ),
      (∫ z in (0 : ℝ)..(t : ℝ), (mismatch a) ω z) ≤ (delta a))
    (h_drift : (a : Case) → ∀ ω ∈ (stream a), ∀ t : HorizonTime ((H a) : ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-((R a) ω).path t‖ ≤ (clearance a) →
      ‖assembledDrift (E a).mind.drift (((E a).supportHistory ω).input t)
          (((E a).supportHistory ω).pulse t) s -
        learningForcing (refData a) (H a).coe_nonneg ((R a) ω).input ((R a) ω).mode ((R a) ω).path t‖ ≤
        (L a)*‖s-((R a) ω).path t‖+(mismatch a) ω t)
    (h_loading : (a : Case) → ∀ ω ∈ (stream a), ∀ t : HorizonTime ((H a) : ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-((R a) ω).path t‖ ≤ (clearance a) → ∀ c,
      ∑ j, ((E a).mind.amplitude (s,((E a).supportHistory ω).input t,
        ((E a).supportHistory ω).pulse t) c j)^2 ≤ (loading a) c^2)
    (h_clearance : (a : Case) → 2*((d0 a)+‖(allowance a)‖+(delta a))*Real.exp (2*(L a)*(H a)) < (clearance a))
    (μ : Measure Ω)
    [l55_inst32 : IsProbabilityMeasure μ]
    (hlaw : ∀ a, (E a).ground.μ=μ) :
    let D := (fun a ↦ 2*(d0 a+‖allowance a‖+delta a)*Real.exp (2*L a*H a))
    let bill := (fun a ↦ min 1 (failure a+∑ c ∈ Finset.univ.filter (fun c ↦ loading a c ≠ 0), 2*Real.exp (-(allowance a c^2/(2*loading a c^2*H a)))))
    ∃ good : Set Ω, MeasurableSet good ∧ (∀ a, good ⊆ stream a) ∧
      1-min 1 (∑ a, bill a) ≤ μ.real good ∧
      (∀ ω ∈ good,
        (∀ a, (∀ t : HorizonTime ((H a) : ℝ),
        ‖((E a).supportHistory ω).state t-((R a) ω).path t‖ ≤ (D a) ∧
        (∀ c, |((E a).supportHistory ω).state t c-((R a) ω).path t c| ≤ (D a)) ∧
        (∀ c d, |(((E a).supportHistory ω).state t c-((E a).supportHistory ω).state t d)-
          (((R a) ω).path t c-((R a) ω).path t d)| ≤ 2*(D a)) ∧
        (∀ (F : MindState (Fin N) n T Λ → ℝ) (A : ℝ), 0 ≤ A →
          (∀ s, PhysicalMindState s → ‖s-((R a) ω).path t‖ ≤ (clearance a) →
            |F s-F (((R a) ω).path t)| ≤ A*‖s-((R a) ω).path t‖) →
          |F (((E a).supportHistory ω).state t)-F (((R a) ω).path t)| ≤ A*(D a)) ∧
        (∀ i, mindActivity (((R a) ω).path t) i+(D a) < (E a).mind.reads.awarenessBar →
          ((E a).supportHistory ω).x t i < (E a).mind.reads.awarenessBar) ∧
        (∀ i, (E a).mind.reads.awarenessBar+(D a) ≤ mindActivity (((R a) ω).path t) i →
          (E a).mind.reads.awarenessBar ≤ ((E a).supportHistory ω).x t i) ∧
        ‖assembledDrift (E a).mind.drift (((E a).supportHistory ω).input t)
          (((E a).supportHistory ω).pulse t) (((E a).supportHistory ω).state t)-
          learningForcing (refData a) (H a).coe_nonneg ((R a) ω).input ((R a) ω).mode ((R a) ω).path t‖ ≤
          (L a)*(D a)+(mismatch a) ω t) ∧
      (∀ t : ℝ≥0, t ≤ (H a) → ∀ c, |((E a).supportHistory ω).driver t c| < (allowance a) c) ∧
      (∀ (c : Bool) (K : ℕ) (guardMod scoreMod : Fin N → ℝ),
        (∀ j, 0 ≤ guardMod j) → (∀ j, 0 ≤ scoreMod j) →
        (∀ t ∈ Icc (0 : ℝ) (H a), ∀ x : PhysicalState N n T Λ,
          ‖x.val-(((R a) ω).realPath t).val‖ ≤ (clearance a) → ∀ j,
          |((E a).supportHistory ω).reads.guards c x j-
            ((E a).supportHistory ω).reads.guards c (((R a) ω).realPath t) j| ≤
            guardMod j*‖x.val-(((R a) ω).realPath t).val‖) →
        (∀ t ∈ Icc (0 : ℝ) (H a), ∀ x : PhysicalState N n T Λ,
          ‖x.val-(((R a) ω).realPath t).val‖ ≤ (clearance a) → ∀ j,
          |((E a).supportHistory ω).reads.scores c x j-
            ((E a).supportHistory ω).reads.scores c (((R a) ω).realPath t) j| ≤
            scoreMod j*‖x.val-(((R a) ω).realPath t).val‖) →
        ∀ (lo hi : ℕ → ℝ) (winner : ℕ → Fin N),
        (∀ k ≤ K, 0 ≤ lo k ∧ lo k ≤ hi k ∧ hi k ≤ (H a)) →
        (∀ k ≤ K, Transactions.windowRelease hi (((E a).supportHistory ω).pause c) k ≤ hi k) →
        (∀ k ≤ K, ∀ t ∈ Ico (Transactions.windowRelease lo (((E a).supportHistory ω).pause c) k) (lo k), ∀ j,
          ((E a).supportHistory ω).reads.guards c (((R a) ω).realPath t) j+guardMod j*(D a) < 0) →
        (∀ k ≤ K, guardMod (winner k)*(D a) ≤
          ((E a).supportHistory ω).reads.guards c (((R a) ω).realPath (hi k)) (winner k)) →
        (∀ k ≤ K, ∀ t ∈ Icc (lo k) (hi k), ∀ j, j ≠ winner k →
          guardMod (winner k)*(D a) ≤ ((E a).supportHistory ω).reads.guards c (((R a) ω).realPath t) (winner k) ∧
          ((E a).supportHistory ω).reads.scores c (((R a) ω).realPath t) j+scoreMod j*(D a) <
            ((E a).supportHistory ω).reads.scores c (((R a) ω).realPath t) (winner k)-scoreMod (winner k)*(D a)) →
        ∀ k ≤ K, ∃ t ∈ Icc (lo k) (hi k), (E a).supportRecord (H a) c k ω=(t,Sum.inl (winner k))) ∧
      (∀ (c : Bool) (k : ℕ) (guardMod : Fin N → ℝ),
        0 ≤ (((E a).supportHistory ω).native (H a) c).release k →
        (∀ j, 0 ≤ guardMod j) →
        (∀ t ∈ Icc (0 : ℝ) (H a), ∀ x : PhysicalState N n T Λ,
          ‖x.val-(((R a) ω).realPath t).val‖ ≤ (clearance a) → ∀ j,
          |((E a).supportHistory ω).reads.guards c x j-
            ((E a).supportHistory ω).reads.guards c (((R a) ω).realPath t) j| ≤
            guardMod j*‖x.val-(((R a) ω).realPath t).val‖) →
        (∀ t ∈ Icc ((((E a).supportHistory ω).native (H a) c).release k) (H a), ∀ j,
          ((E a).supportHistory ω).reads.guards c (((R a) ω).realPath t) j+guardMod j*(D a) < 0) →
        ((((E a).supportHistory ω).native (H a) c).search k).event=none) ∧
      (∀ (i : Fin N) (l u : ℝ), 0 ≤ l → l ≤ u → u ≤ (H a) →
        mindActivity (((R a) ω).realPath l).val i+(D a) < (E a).mind.reads.awarenessBar →
        (E a).mind.reads.awarenessBar+(D a) ≤ mindActivity (((R a) ω).realPath u).val i →
        ∃ t ∈ Icc l u, ((E a).supportHistory ω).x t i=(E a).mind.reads.awarenessBar)) ∧
        (∀ a (t : HorizonTime (H a : ℝ)) c,
          (D a < |(R a ω).path t c| →
            (0 < ((E a).supportHistory ω).state t c ↔ 0 < (R a ω).path t c) ∧
            (((E a).supportHistory ω).state t c < 0 ↔ (R a ω).path t c < 0)) ∧
          ((R a ω).path t c=0 → ((E a).supportHistory ω).state t c ∈ Icc (-(D a)) (D a))) ∧
        (∀ a (t : HorizonTime (H a : ℝ)) c d,
          2*D a < |(R a ω).path t c-(R a ω).path t d| →
          (0 < ((E a).supportHistory ω).state t c-((E a).supportHistory ω).state t d ↔
            0 < (R a ω).path t c-(R a ω).path t d) ∧
          (((E a).supportHistory ω).state t c-((E a).supportHistory ω).state t d < 0 ↔
            (R a ω).path t c-(R a ω).path t d < 0)) ∧
        (∀ a (t : HorizonTime (H a : ℝ)) (γ : CoordinateIndex (Fin N) n T Λ → ℝ),
          |(∑ c, γ c*((E a).supportHistory ω).state t c)-∑ c, γ c*(R a ω).path t c| ≤
            ∑ c, |γ c| * D a) ∧
        (∀ a b (t : HorizonTime (H a : ℝ)) (u : HorizonTime (H b : ℝ)) c d,
          |(((E a).supportHistory ω).state t c-((E b).supportHistory ω).state u d)-
            ((R a ω).path t c-(R b ω).path u d)| ≤ D a+D b) ∧
        (∀ a (t : HorizonTime (H a : ℝ)) (model : MindState (Fin N) n T Λ)
          (template tail : ℝ), ‖(R a ω).path t-model‖ ≤ template+tail →
          ‖((E a).supportHistory ω).state t-model‖ ≤ D a+template+tail) ∧
        (∀ a (t : HorizonTime (H a : ℝ)) c,
          L a*D a+mismatch a ω t <
            |learningForcing (refData a) (H a).coe_nonneg (R a ω).input (R a ω).mode (R a ω).path t c| →
          (0 < assembledDrift (E a).mind.drift (((E a).supportHistory ω).input t)
              (((E a).supportHistory ω).pulse t) (((E a).supportHistory ω).state t) c ↔
            0 < learningForcing (refData a) (H a).coe_nonneg (R a ω).input (R a ω).mode (R a ω).path t c) ∧
          (assembledDrift (E a).mind.drift (((E a).supportHistory ω).input t)
              (((E a).supportHistory ω).pulse t) (((E a).supportHistory ω).state t) c < 0 ↔
            learningForcing (refData a) (H a).coe_nonneg (R a ω).input (R a ω).mode (R a ω).path t c < 0))) ∧
      (∀ (ν : Measure Ω) (seed : Set Ω) (mass : ℝ), 0 ≤ mass →
        (∀ A, MeasurableSet A → ν.real (seed ∩ A)=mass*μ.real A) →
        mass*(1-min 1 (∑ a,bill a)) ≤ ν.real (seed ∩ good)) :=
  @MindFormal.finite_value_witness_family Ω l55_inst1 N n T Λ J l55_inst4 l55_inst5 l55_inst6 Case l55_inst8 E H hH refData R stream allowance loading mismatch d0 L delta clearance h_allowance h_stream failure h_mass h_start h_d0 h_L h_delta h_mismatch h_budget h_drift h_loading h_clearance μ l55_inst32 hlaw

end
end MindFormal

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

/-- 13.14 clause 8; L77. P: Ω and its measurable space, G with completed
independent Brownian ground hG are the permitted noise preparation. The
displayed two-content, two-element rational instance is constructed and
admitted, has k identically zero, and has a constant unit independent source
on every value row. Its output still reads the value contrast and its causal
world changes primary input after an actual action. H is any finite horizon:
the actual native value path equals its zero entering value plus the source
Brownian motion throughout that horizon. endpoint takes this native value at
its own deadline; it is not a supplied Brownian comparison. Its law is N(0,t)
and variance t. At integer deadlines the variance diverges, every fixed bounded
interval has probability tending to zero, the values are almost surely
unbounded, and there is no limit in probability or measurable almost-sure
finite limit L. i,b,R and L are universally quantified tests, with hR only the
nonnegative radius and measurable_L the meaning of a random-variable limit.
This is a particular constant-positive-loading existential witness, not an
arbitrary-loading or reference-settlement claim. Other coordinates and native
records remain those of the complete admitted run on every finite horizon. -/
@[clause "13.14" 8]
theorem result_13_14_clause_8_L77 {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω ValueWitnesses.ResponseBanks.Coord)
    (hG : CompletedEquationGround G) :
    InstanceAdmission (ValueWitnesses.ResponseBanks.mind false) ∧
    (ValueWitnesses.ResponseBanks.mind false).response = 0 ∧
    (∀ a i b j, (ValueWitnesses.ResponseBanks.mind false).amplitude a
      (.inr (.inr (.inl (i,b,())))) j =
        if j = .inr (.inr (.inl (i,b,()))) then 1 else 0) ∧
    (∀ s : NativeReadState 2 Unit, (ValueWitnesses.ResponseBanks.mind false).reads.output s =
      s.val.2 0 () - s.val.2 1 ()) ∧
    (∀ H : ℝ≥0, ∀ᵐ ω ∂G.μ, ∀ t ∈ Icc (0 : ℝ) H, ∀ i b,
      ((ValueWitnesses.ResponseBanks.experiment false G hG H).supportHistory ω).v t i b () =
        G.brownian (.inr (.inr (.inl (i,b,())))) t.toNNReal ω) ∧
    (∀ i b t, HasLaw (NativeBrownianValues.endpoint G hG i b t) (gaussianReal 0 t) G.μ ∧
      Var[NativeBrownianValues.endpoint G hG i b t; G.μ] = t) ∧
    (∀ i b, Tendsto (fun n : ℕ ↦
      Var[NativeBrownianValues.endpoint G hG i b (n + 1); G.μ]) atTop atTop) ∧
    (∀ i b (R : ℝ), 0 ≤ R → Tendsto (fun n : ℕ ↦ G.μ.real {ω |
      |NativeBrownianValues.endpoint G hG i b (n + 1) ω| ≤ R}) atTop (𝓝 0)) ∧
    (∀ i b, ∀ᵐ ω ∂G.μ, ∀ R : ℝ, ∃ n : ℕ,
      R < |NativeBrownianValues.endpoint G hG i b (n + 1) ω|) ∧
    (∀ i b (L : Ω → ℝ), ¬ TendstoInMeasure G.μ
      (fun n : ℕ ↦ NativeBrownianValues.endpoint G hG i b (n + 1)) atTop L) ∧
    (∀ i b (L : Ω → ℝ), AEMeasurable L G.μ →
      ¬ (∀ᵐ ω ∂G.μ, Tendsto
        (fun n : ℕ ↦ NativeBrownianValues.endpoint G hG i b (n + 1) ω) atTop (𝓝 (L ω)))) := by
  refine ⟨ValueWitnesses.ResponseBanks.admitted false,
    ValueWitnesses.ResponseBanks.response_zero,
    ValueWitnesses.ResponseBanks.value_loading false,
    ValueWitnesses.ResponseBanks.bank_read false,
    ValueWitnesses.ResponseBanks.zero_response_native_value G hG,
    fun i b t ↦ ⟨NativeBrownianValues.law G hG i b t,
      NativeBrownianValues.variance G hG i b t⟩,
    NativeBrownianValues.variance_unbounded G hG,
    fun i b _ hR ↦ NativeBrownianValues.concentration_vanishes G hG i b hR,
    NativeBrownianValues.unbounded_values G hG,
    NativeBrownianValues.no_probability_limit G hG,
    NativeBrownianValues.no_ae_limit G hG⟩

end
end MindFormal


namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- 13.13 clause 4; L80. P: a complete admitted constant-noise experiment,
positive element rates (from admission), positive independent value loadings,
and equal element responses. The full drift, moving gain, both relation
writers, focus and action-dependent input remain native. U: the actual weighted
contrast equals its arbitrary entering value plus an independent centered
Gaussian increment of variance t(e₊²/η₊²+e₋²/η₋²); hence no positive-time
whole-state distribution can equal its entering distribution. There is no
first/second moment premise on that entering probability. G,hG,X additionally
instantiate the constructed nonzero equal-response mind with unit independent
loading and nonconstant gain; X is any measurable physical entering law. This
is a constant-positive-loading existential corner, with no general varying-
loading or infinite-time concentration assertion and no supplied derived step. -/
@[clause "13.13" 4]
theorem result_13_13_clause_4_L80 {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (E : AdmittedExperiment Ω N 2 Unit Unit (EnteringNullContrast.CoordN N))
    (i : Fin N) (ep em : ℝ) (positive : 0 < ep ∧ 0 < em)
    (equalResponse : ∀ z,E.mind.response z 0 = E.mind.response z 1)
    (valueRows : ∀ i b j,E.constant.matrix (.inr (.inr (.inl (i,b,())))) j =
      if j = .inr (.inr (.inl (i,b,()))) then (if b = 0 then ep else em) else 0)
    (G : EquationGround Ω EnteringNullContrast.Coord) (hG : CompletedEquationGround G)
    (X : EquationStart G 2 2 Unit Unit) :
    ((∀ᵐ ω ∂E.ground.μ,∀ t : ℝ,0 ≤ t → ∀ i,
      EnteringNullContrast.projectionOf E i ((EnteringNullContrast.historyOf E ω).state t) =
        EnteringNullContrast.projectionOf E i (E.start.state ω).val+
          EnteringNullContrast.innovation E.ground i (ep/E.mind.η 0)
            (em/E.mind.η 1) t.toNNReal ω) ∧
    (∀ i t,HasLaw (EnteringNullContrast.innovation E.ground i (ep/E.mind.η 0)
        (em/E.mind.η 1) t)
      (gaussianReal 0 ((t:ℝ)*(ep^2/E.mind.η 0^2+em^2/E.mind.η 1^2)).toNNReal) E.ground.μ ∧
      Var[EnteringNullContrast.innovation E.ground i (ep/E.mind.η 0)
        (em/E.mind.η 1) t;E.ground.μ] =
        (t:ℝ)*(ep^2/E.mind.η 0^2+em^2/E.mind.η 1^2) ∧
      (0 < t → 0 < (t:ℝ)*(ep^2/E.mind.η 0^2+em^2/E.mind.η 1^2))) ∧
    (∀ i t,IndepFun (fun ω ↦ EnteringNullContrast.projectionOf E i (E.start.state ω).val)
      (EnteringNullContrast.innovation E.ground i (ep/E.mind.η 0) (em/E.mind.η 1) t)
      E.ground.μ) ∧
    (∀ t : ℝ≥0,0 < t → ¬ IdentDistrib (fun ω ↦ (E.start.state ω).val)
      (fun ω ↦ (EnteringNullContrast.historyOf E ω).state t) E.ground.μ E.ground.μ)) ∧
    InstanceAdmission (EnteringNullContrast.experiment G hG X).mind ∧
    ((∀ z,(EnteringNullContrast.experiment G hG X).mind.response z 0 =
      (EnteringNullContrast.experiment G hG X).mind.response z 1) ∧
      ∃ z,(EnteringNullContrast.experiment G hG X).mind.response z 0 ≠ 0) ∧
    (∀ i b j,(EnteringNullContrast.experiment G hG X).constant.matrix
      (.inr (.inr (.inl (i,b,())))) j =
      if j = .inr (.inr (.inl (i,b,()))) then 1 else 0) ∧
    (∀ᵐ ω ∂G.μ,∀ t : ℝ,0 ≤ t → ∀ i,
      EnteringNullContrast.projection i ((EnteringNullContrast.history G hG X ω).state t) =
        EnteringNullContrast.projection i (X.state ω).val+
          EnteringNullContrast.innovation G i 1 1 t.toNNReal ω) ∧
    (∀ t : ℝ≥0,0 < t → ¬ IdentDistrib (fun ω ↦ (X.state ω).val)
      (fun ω ↦ (EnteringNullContrast.history G hG X ω).state t) G.μ G.μ) := by
  exact ⟨EnteringNullContrast.weighted_contrast_result E i ep em positive equalResponse valueRows,
    (EnteringNullContrast.experiment G hG X).admission,
    EnteringNullContrast.concrete_response_nonzero G hG X,
    EnteringNullContrast.concrete_value_rows G hG X,
    EnteringNullContrast.native_identity G hG X,
    EnteringNullContrast.no_stationary_state G hG X⟩

/-- 13.14 clause 10 (H7), ORDER L80. Every finite calendar of held identity
writers has its affine composition and arbitrary-start power formula. Positive
phase durations give a contraction on the span of the nonzero templates, with
a constructed fixed point, retained perpendicular component and geometric
error. No common calibration is assumed. The limiting phase boundary path
is constant exactly when the phases share a fixed point; otherwise it is a
nonconstant cycle. Within each constant phase, endpoint calibration fixes all
intermediate doses as well. Zero templates act as identities and impose no
calibration, even with nonzero delivery; the all-zero span has q=0. These are
reference calendar limits, with arbitrary entering-bank transients retained.
The duration, delivery and held templates are the source's comparison data. -/
@[clause "13.14" 10]
theorem result_13_14_clause_10_L80 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}
    (F : Fin m → E) (eta tau : ℝ) (he : 0 < eta) (ht : 0 < tau)
    (duration K : Fin m → ℝ) (hd : ∀ i,0 < duration i) :
    let alpha := physicalContextDose F eta tau duration
    let order := List.finRange m
    let S := activeContextSpan F
    (∀ i x,contextPhase (F i) (alpha i) tau (K i) x = x ↔
      F i = 0 ∨ inner ℝ (F i) x = tau*K i) ∧
    (∀ i,F i = 0 → ∀ b x,contextPhase (F i) b tau (K i) x = x) ∧
    (∀ i x,contextPhase (F i) (alpha i) tau (K i) x = x →
      ∀ b : ℝ,contextPhase (F i) b tau (K i) x = x) ∧
    (∀ p x n,(∀ i,inner ℝ p (F i) = 0) →
      inner ℝ p ((affineContextCycle F alpha K tau order)^[n] x) = inner ℝ p x) ∧
    ∃ q : ℝ,0 ≤ q ∧ q < 1 ∧ ((∀ i,F i = 0) → q = 0) ∧
      ∃ s : S,∀ x : E,
        let star := x-S.starProjection x+s.val
        affineContextCycle F alpha K tau order star = star ∧
        (∀ n : ℕ,(affineContextCycle F alpha K tau order)^[n] x =
          (contextCycle F alpha order)^[n] x+
            ∑ j ∈ Finset.range n,(contextCycle F alpha order)^[j]
              (affineContextCycle F alpha K tau order 0)) ∧
        (∀ n : ℕ,‖(affineContextCycle F alpha K tau order)^[n] x-star‖ ≤
          q^n*‖x-star‖) ∧
        (∀ segment : List (Fin m),Filter.Tendsto
          (fun n : ℕ ↦ affineContextCycle F alpha K tau segment
            ((affineContextCycle F alpha K tau order)^[n] x)) Filter.atTop
              (nhds (affineContextCycle F alpha K tau segment star))) ∧
        ((∀ z ∈ contextPhasePath F alpha K tau order star,z = star) ↔
          ∃ c : E,∀ i,contextPhase (F i) (alpha i) tau (K i) c = c) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,physical_affine_context_complete F eta tau he ht duration K hd⟩
  · intro i x
    by_cases hi : F i = 0
    · simp [hi,contextPhase_zero]
    · exact contextPhase_fixed_iff _ _
        (physicalContextDose_positive F he ht duration hd i hi).1.ne' _ _
  · intro i hi b x
    rw [hi,contextPhase_zero]
  · intro i x hfix b
    by_cases hi : F i = 0
    · rw [hi,contextPhase_zero]
    · exact contextPhase_fixed_all_fractions (F i) x
        (physicalContextDose_positive F he ht duration hd i hi).1.ne' tau (K i) hfix b
  · intro p x n hp
    exact affineContextCycle_iterate_retained F _ K tau _ p x (fun i _ ↦ hp i) n

/-- 13.13 clause 10 ((17)–(18)), ORDER L80. For every complete native
history, the innovation-removed III bank is constant on an interval iff its
presence-response product is zero almost everywhere. Positive rates are the
only cancellation condition. This criterion contains no chosen-content flag.
The constructed two-content opponent example has full admission, a common
release zero, cost read -2, reward read 2 and action bar 1. The references are
extracted from their coupled native histories, with their own focus and
returned inputs. All rival actions are masked; no earlier event precedes the
release. One common positive-mass excursion event gives read error at most
1/4, cost unqualified throughout the window and reward's actual first action
at zero, with margins greater than twice that error. Cost receives baseline
input 1 and reward receives diagnostic input 2 afterwards. Cost's complete
unchosen III correction remains below -1/4 on a positive interval. This
excludes the extra action-dependent diagnostic sample, not baseline input or
all passive information. It proves a finite observation asymmetry for this
opponent read and stream, with no universal read preference or absorption. -/
@[clause "13.13" 10]
theorem result_13_13_clause_10_L80
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ : Type*}
    [Fintype T] [Fintype Λ]
    (G : EquationGround Ω ValueWitnesses.DiagnosticPair.Coord)
    (hG : CompletedEquationGround G) :
    (∀ (D : PhysicalGlobalData N n T Λ) (i : Fin N) (b : Fin n) (a : T),
      0 < D.data.η b → ∀ t0 t1 : ℝ,0 ≤ t0 → t0 ≤ t1 →
      ((∀ s ∈ Icc t0 t1,innovationRemovedValue D i b a s =
          innovationRemovedValue D i b a t0) ↔
        ∀ᵐ s,s ∈ Ioo t0 t1 → D.data.presence (mindTrace (D.state s) i)*
          D.data.response (assembledResidual D.data (D.input s) (D.state s) a) b = 0)) ∧
    (∀ (s : NativeReadState 2 Unit) (a : ℝ),
      ValueWitnesses.DiagnosticPair.mind.reads.output
        ⟨(s.val.1,fun b u ↦ s.val.2 b u+if b = 0 then a else 0),s.property⟩ =
          ValueWitnesses.DiagnosticPair.mind.reads.output s+a ∧
      ValueWitnesses.DiagnosticPair.mind.reads.output
        ⟨(s.val.1,fun b u ↦ s.val.2 b u+if b = 1 then a else 0),s.property⟩ =
          ValueWitnesses.DiagnosticPair.mind.reads.output s-a) ∧
    (∀ reward : Bool,InstanceAdmission (ValueWitnesses.DiagnosticPair.experiment reward G hG).mind) ∧
    (∀ H : ℝ≥0,
      ((((ValueWitnesses.DiagnosticPair.coupledReference false).native H false).search 0).event = none) ∧
      ((((ValueWitnesses.DiagnosticPair.coupledReference true).native H false).search 0).event =
        some (0,0))) ∧
    (∀ H : ℝ≥0,
      (∀ t ∈ Icc (0:ℝ) H,
        ValueWitnesses.DiagnosticPair.mind.reads.output (physicalReadState 0
          ((ValueWitnesses.DiagnosticPair.compatibleReference false H).realPath t)) <
            ValueWitnesses.DiagnosticPair.mind.reads.actionBar-2*(1/4)) ∧
      ValueWitnesses.DiagnosticPair.mind.reads.actionBar+2*(1/4) <
        ValueWitnesses.DiagnosticPair.mind.reads.output (physicalReadState 0
          ((ValueWitnesses.DiagnosticPair.compatibleReference true H).realPath 0))) ∧
    (∃ good : Set Ω,MeasurableSet good ∧ (3/4:ℝ) < G.μ.real good ∧
      ∀ᵐ ω ∂G.μ,ω ∈ good →
        ((((ValueWitnesses.DiagnosticPair.nativeHistory false G hG ω).native
          (1/16000) false).search 0).event = none) ∧
        ((((ValueWitnesses.DiagnosticPair.nativeHistory true G hG ω).native
          (1/16000) false).search 0).event = some (0,0)) ∧
        (∀ reward t,t ∈ Icc (0:ℝ) (1/16000) →
          |ValueWitnesses.DiagnosticPair.mind.reads.output (physicalReadState 0
              ((ValueWitnesses.DiagnosticPair.nativeHistory reward G hG ω).realPath t))-
            ValueWitnesses.DiagnosticPair.mind.reads.output (physicalReadState 0
              ((ValueWitnesses.DiagnosticPair.compatibleReference reward (1/16000)).realPath t))|
                ≤ 1/4) ∧
        (∀ t ∈ Icc (0:ℝ) (1/16000),
          (ValueWitnesses.DiagnosticPair.nativeHistory false G hG ω).input t 1 = 1) ∧
        (∀ t ∈ Ioc (0:ℝ) (1/16000),
          (ValueWitnesses.DiagnosticPair.nativeHistory true G hG ω).input t 1 = 2) ∧
        (∃ h : ℝ,0 < h ∧ h ≤ 1/16000 ∧ ∀ t ∈ Icc (0:ℝ) h,
          assembledDrift (ValueWitnesses.DiagnosticPair.nativeHistory false G hG ω).data
            ((ValueWitnesses.DiagnosticPair.nativeHistory false G hG ω).input t)
            ((ValueWitnesses.DiagnosticPair.nativeHistory false G hG ω).pulse t)
            ((ValueWitnesses.DiagnosticPair.nativeHistory false G hG ω).state t)
              (.inr (.inr (.inl (0,0,())))) < -1/4)) := by
  refine ⟨?_,ValueWitnesses.DiagnosticPair.opponent_directions,
    fun reward ↦ (ValueWitnesses.DiagnosticPair.experiment reward G hG).admission,
    ValueWitnesses.DiagnosticPair.compatible_reference_events,
    ValueWitnesses.DiagnosticPair.compatible_reference_margins,
    ValueWitnesses.DiagnosticPair.diagnostic_complete_event G hG⟩
  intro D i b a heta t0 t1 h0 h01
  exact native_noWrite_iff D i b a heta h0 h01

end
end MindFormal
