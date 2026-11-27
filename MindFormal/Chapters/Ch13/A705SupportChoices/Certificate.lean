import MindFormal.Run.A705SupportChoices.Sequence
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

/-! 16.24 (supporting): strict weighting and choice comparisons survive a priced
interval of the complete dynamics. Every statement is on a supplied admitted
complete continuation (`CompleteExperiment`): finitely many original Brownian
sources with their state-dependent loadings, activity reflected only at zero,
signed unbounded links and values, D4 traces, both II writers, every III kind
and horizon, the actual changing gain, native IV/V clocks and causal returns.
`Box`, `Supports` and `Scores` hold only the printed primitive data. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair CountableScopeRepair A617Choice
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

omit [Finite J] in
/-- 16.24.2, DW4.1; ORDER L708. On the specified box (activity in `[0,X]`, traces in
`[0,X_r]`, `|W| ≤ W`, `|v| ≤ v`), at every input of the envelope and every binary
focus mode, let `e, C, M, Ċ` bound the drive, presence, the actual changing gain
`M(|δ|)` and the D4 presence derivative, `κ_b` each primary delivery and `K_{bτ}`
III's response `k_b` on the whole surprise box. Then the presence derivative is
D4's chain expression, the complete vector surprise lies in the box with radii
`κ_b + NĊv + NCv/τ`, both II writer terms are bounded by
`F_W = M{(1-β)C(e+NWX) + βX(C+W)}` and each III kind/horizon by
`F_{v,bτ} = C η_b K_{bτ}`, with each kind's own rate. Nothing is held constant. -/
@[clause "16.24" 2]
theorem result_16_24_2_L708
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (a : A)
    {X Xr W v e C M Cdot : ℝ} (inputs : Set (Fin (N a) → ℝ))
    (κ : Fin (n a) → ℝ) (K : Fin (n a) → V a → ℝ)
    (hdrive : ∀ s : MindState (Fin (N a)) (n a) (V a) (Λ a), InCorridorBox 0 X Xr W v s →
      ∀ u q : Fin (N a) → ℝ, 0 ≤ u → u ∈ inputs → (∀ i, q i ∈ ({0, 1} : Set ℝ)) → ∀ i,
        |(E.observed.member a).drive (u i) (q i) (mindValue s i)| ≤ e)
    (hpresence : ∀ s : MindState (Fin (N a)) (n a) (V a) (Λ a), InCorridorBox 0 X Xr W v s →
      ∀ j, |(E.observed.member a).presence (mindTrace s j)| ≤ C)
    (hgain : ∀ s : MindState (Fin (N a)) (n a) (V a) (Λ a), InCorridorBox 0 X Xr W v s →
      ∀ u : Fin (N a) → ℝ, 0 ≤ u → u ∈ inputs →
        |(E.observed.member a).gain
          (fun τ b ↦ |assembledResidual (E.observed.member a).drift u s τ b|)| ≤ M)
    (hrate : ∀ s : MindState (Fin (N a)) (n a) (V a) (Λ a), InCorridorBox 0 X Xr W v s →
      ∀ j, |assembledPresenceRate (E.observed.member a).drift s j| ≤ Cdot)
    (hdelivery : ∀ u : Fin (N a) → ℝ, 0 ≤ u → u ∈ inputs → ∀ b,
      |(E.observed.member a).delivery (fun i ↦ u i.val) b| ≤ κ b)
    (hresponse : ∀ τ b (z : Fin (n a) → ℝ),
      (∀ b', |z b'| ≤ κ b' + N a * Cdot * v + N a * C * v / (E.observed.member a).τ τ) →
        |(E.observed.member a).response z b| ≤ K b τ) :
    ∀ s : MindState (Fin (N a)) (n a) (V a) (Λ a), InCorridorBox 0 X Xr W v s →
      ∀ u q : Fin (N a) → ℝ, 0 ≤ u → u ∈ inputs → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      (∀ j, assembledPresenceRate (E.observed.member a).drift s j =
        ∑ l, canonicalPresenceGradient (E.observed.member a).presence (mindTrace s j) l *
          (E.observed.member a).rate l * (mindActivity s j - mindTrace s j l)) ∧
      (∀ τ b, |assembledResidual (E.observed.member a).drift u s τ b| ≤
        κ b + N a * Cdot * v + N a * C * v / (E.observed.member a).τ τ) ∧
      (∀ i j, |assembledDrift (E.observed.member a).drift u q s (.inl (i, j))| ≤
        M * ((1 - (E.observed.member a).β) * C * (e + N a * W * X) +
          (E.observed.member a).β * X * (C + W))) ∧
      (∀ i b τ, |assembledDrift (E.observed.member a).drift u q s (.inr (.inr (.inl (i, b, τ))))| ≤
        C * (E.observed.member a).η b * K b τ) := by
  intro s hs u q hu hU hq
  have hv : ∀ j b τ, |mindValue s j b τ| ≤ v := fun j b τ ↦ by
    simpa [mindValue] using hs.2.2.2 j b τ
  have hres : ∀ τ b, |assembledResidual (E.observed.member a).drift u s τ b| ≤
      surpriseRadius (κ b) Cdot C v ((E.observed.member a).τ τ) (N a) := fun τ b ↦
    residual_box _ u s κ hv (hpresence s hs) (hrate s hs) (hdelivery u hu hU) τ
      ((E.admitted a).horizon_positive τ) b
  refine ⟨fun j ↦ rfl, hres, fun i j ↦ ?_, fun i b τ ↦ ?_⟩
  · exact relation_bound _ u q s (E.admitted a).binding_positive.le
      (E.admitted a).binding_lt_one.le hs.1 (fun i j ↦ by simpa [mindRelation] using hs.2.2.1 i j)
      (hdrive s hs u q hu hU hq) (hpresence s hs) (hgain s hs u hu hU) i j
  · exact value_bound _ u q s K (fun b ↦ ((E.admitted a).learning_positive b).le)
      (hpresence s hs) (fun τ b ↦ hresponse τ b _ (fun b' ↦ hres τ b')) i b τ

variable {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- 16.24.3, DW4.2--DW4.3; ORDER L708. `D` is the printed box data: the input
envelope event (failure `Q_u`), the entering preparation event (failure `Q_prep`,
any random preparation or calibration failure), DW4.1's primitive bounds,
excursion allowances `b_ℓ ≥ 0` and DW4.3's strict closures
`max(x_i(0),1-g)+2b_x < X`, `|W(0)|+HF_W+b_W < W`, `|v(0)|+HF_v+b_v < v`. Let
`V_ℓ(H) ≥ 0` cap each original scalar innovation's bracket stopped at the first
box exit (state-dependent loading allowed). Then one measurable event of mass at
least `1 - min(1, Q_u + Q_prep + 2Σ_ℓ exp(-b_ℓ²/(2V_ℓ(H))))`, summed over the
N + N² + N n|T| activity, relation and value innovations without independence,
carries: no exit through `H`; the whole box, including the trace cap D4
inherits; every unstopped innovation within its allowance; activity within `2b_x`
of the unforced convolution of its own actual target (reflection kept), itself at
most `max(x(0),1-g)`; and both writers integrated with DW4.1's bounds. -/
@[clause "16.24" 3]
theorem result_16_24_3_L708 (D : Box E a H)
    (cap : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ) (hcap : ∀ c, 0 ≤ cap c)
    (hbracket : ∀ ω ∈ D.received ∩ D.prepared, ∀ c,
      CompleteProjection.stoppedBracket E a (coordinateWeight c) H D.parameters.stop ω ≤
        ENNReal.ofReal (cap c)) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ D.received ∩ D.prepared ∧
      1 - min 1 (D.inputFailure + D.prepFailure + 2 * ∑ k : A595Finite.Innovation (N a) (n a) (V a),
        Real.exp (-D.allowance (A595Finite.innovationCoordinate k) ^ 2 /
          (2 * cap (A595Finite.innovationCoordinate k)))) ≤ μ.real good ∧
      ∀ ω ∈ good, (H : WithTop ℝ≥0) < D.parameters.stop ω ∧
        (∀ t ≤ H, InCorridorBox 0 D.X D.Xr D.W D.v (E.observed.path a t ω)) ∧
        (∀ c (t : ℝ≥0), t ≤ H →
          |CompleteProjection.coordinateInnovation E a c t ω| ≤ D.allowance c) ∧
        (∀ i, ∀ t ∈ Icc 0 (H : ℝ),
          |mindActivity (E.observed.path a t.toNNReal ω) i - unforced E a ω i t| ≤
            2 * D.allowance (.inr (.inl i)) ∧
          unforced E a ω i t ≤
            max (mindActivity (E.observed.path a 0 ω) i) (1 - (E.observed.member a).activity.g)) ∧
        (∀ i j (t : ℝ≥0), t ≤ H →
          |mindRelation (E.observed.path a t ω) i j - mindRelation (E.observed.path a 0 ω) i j| ≤
            t * writerBound (E.observed.member a).β D.e D.C D.M D.X D.W (N a) +
              D.allowance (.inl (i, j))) ∧
        (∀ i b τ (t : ℝ≥0), t ≤ H →
          |mindValue (E.observed.path a t ω) i b τ - mindValue (E.observed.path a 0 ω) i b τ| ≤
            t * (D.C * (E.observed.member a).η b * D.K b τ) +
              D.allowance (.inr (.inr (.inl (i, b, τ))))) := by
  obtain ⟨good, hm, hs, hp, he⟩ := D.closed_event cap hcap hbracket
  exact ⟨good, hm, hs, hp, fun ω hω ↦
    let h := he ω hω
    ⟨h.exit, h.box, h.innovation, h.activity, h.relation, h.value⟩⟩

/-- 16.24.4, DW4.4--DW4.5 with DW1.5--DW1.6; ORDER L708. `S` gives a fully
enumerated constant comparison support vector `z̄ ≥ 0` and complete support errors
`d` valid for every pool member over the closed box, envelope and focus modes.
Then `P_- = σ + Σ[z̄_j - d_j]_+ > 0` and, on the DW4.3 event: the actual target
is within `d_{Ti} = (d_i + (z̄_i/P̄)Σd_j)/P_-` of `T̄_i = [z̄_i/P̄ - g]_+` across the
cutoff; for any comparison start `x̄_i(0)`, the actual activity is within
`E_{xi}(t) = e^{-νt}|x_i(0)-x̄_i(0)| + (1-e^{-νt})d_{Ti} + 2b_x` of
`x̄_i(t) = T̄_i + (x̄_i(0)-T̄_i)e^{-νt}`; dividing by a positive likelihood unit
gives the likelihood error; D4's actual traces stay within DW1.5's retained
envelope of `T̄_i`; DW1.6 gives the presence-weight error for a Lipschitz presence
on a containing trace box; and two compared reads keep their strict order when
the reference gap exceeds the sum of their errors. All on the same event. -/
@[clause "16.24" 4]
theorem result_16_24_4_L708 (D : Box E a H) (S : Supports D)
    (cap : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ) (hcap : ∀ c, 0 ≤ cap c)
    (hbracket : ∀ ω ∈ D.received ∩ D.prepared, ∀ c,
      CompleteProjection.stoppedBracket E a (coordinateWeight c) H D.parameters.stop ω ≤
        ENNReal.ofReal (cap c)) :
    0 < S.lowerPool ∧
    (∀ i, S.targetError i = (S.d i + S.zbar i / ((E.observed.member a).activity.σ +
        ∑ j, S.zbar j) * ∑ j, S.d j) /
      ((E.observed.member a).activity.σ + ∑ j, max (S.zbar j - S.d j) 0)) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ D.received ∩ D.prepared ∧
      1 - D.bill cap ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ t ∈ Icc 0 (H : ℝ), ∀ i,
        |actualTarget E a ω i t - S.targetBar i| ≤ S.targetError i ∧
        (∀ x0 : ℝ, |mindActivity (E.observed.path a t.toNNReal ω) i - S.comparison x0 i t| ≤
          S.activityError x0 ω i t) ∧
        (∀ χ x0 : ℝ, 0 < χ →
          |mindActivity (E.observed.path a t.toNNReal ω) i / χ - S.comparison x0 i t / χ| ≤
            S.activityError x0 ω i t / χ) ∧
        (∀ l, |mindTrace (E.observed.path a t.toNNReal ω) i l - S.targetBar i| ≤
          Real.exp (-(E.observed.member a).rate l * t) *
              |mindTrace (E.observed.path a 0 ω) i l - S.targetBar i| +
            (E.observed.member a).rate l * ∫ s in 0..t,
              Real.exp (-(E.observed.member a).rate l * (t - s)) *
                S.activityError (S.targetBar i) ω i s) ∧
        (∀ (box : Set (Λ a → ℝ)) (K : ℝ≥0) (χ R : ℝ),
          LipschitzOnWith K (E.observed.member a).presence box →
          mindTrace (E.observed.path a t.toNNReal ω) i ∈ box → (fun _ ↦ S.targetBar i) ∈ box →
          0 < (E.observed.member a).presence (fun _ ↦ χ) → 0 ≤ R →
          (∀ l, Real.exp (-(E.observed.member a).rate l * t) *
              |mindTrace (E.observed.path a 0 ω) i l - S.targetBar i| +
            (E.observed.member a).rate l * ∫ s in 0..t,
              Real.exp (-(E.observed.member a).rate l * (t - s)) *
                S.activityError (S.targetBar i) ω i s ≤ R) →
          |(E.observed.member a).presence (mindTrace (E.observed.path a t.toNNReal ω) i) /
              (E.observed.member a).presence (fun _ ↦ χ) -
            (E.observed.member a).presence (fun _ ↦ S.targetBar i) /
              (E.observed.member a).presence (fun _ ↦ χ)| ≤
            (K : ℝ) / (E.observed.member a).presence (fun _ ↦ χ) * R) ∧
        (∀ j x0 y0, S.activityError x0 ω i t + S.activityError y0 ω j t <
            S.comparison x0 i t - S.comparison y0 j t →
          mindActivity (E.observed.path a t.toNNReal ω) j <
            mindActivity (E.observed.path a t.toNNReal ω) i) := by
  refine ⟨S.lowerPool_pos, S.targetError_eq, ?_⟩
  obtain ⟨good, hm, hs, hp, he⟩ := D.closed_event cap hcap hbracket
  refine ⟨good, hm, hs, hp, fun ω hω t ht i ↦ ?_⟩
  have h := he ω hω
  refine ⟨S.target_close h ht i, fun x0 ↦ S.activity_close h x0 ht i, fun χ x0 hχ ↦ ?_,
    fun l ↦ S.trace_close h ht i l, fun box K χ R hc hr hb hu hR henv ↦ ?_,
    fun j x0 y0 hgap ↦ ?_⟩
  · rw [← sub_div, abs_div, abs_of_pos hχ]
    exact div_le_div_of_nonneg_right (S.activity_close h x0 ht i) hχ.le
  · exact presence_substitution hc hr hb hu hR (fun l ↦ (S.trace_close h ht i l).trans (henv l))
  · have hi := abs_le.mp (S.activity_close h x0 ht i)
    have hj := abs_le.mp (S.activity_close h y0 ht j)
    linarith [hi.1, hj.2]

/-- The global projected forecast `Σ_k c_k ℓ(v_k)` can be unchanged while one
content's own bank read moves by any amount: a forecast residual is no bound on
a local read of that content. -/
theorem forecast_not_local {C T : Type*} [Fintype C] {m : ℕ}
    (pres : C → ℝ) (γ : Fin m → T → ℝ) (v : C → Fin m → T → ℝ) [Fintype T]
    {i j : C} (hij : i ≠ j) (hj : pres j ≠ 0) (b : Fin m) (τ : T) (hγ : γ b τ ≠ 0) (M : ℝ) :
    ∃ v' : C → Fin m → T → ℝ,
      ∑ k, pres k * (∑ b, ∑ τ, γ b τ * v' k b τ) = ∑ k, pres k * (∑ b, ∑ τ, γ b τ * v k b τ) ∧
      M ≤ |(∑ b, ∑ τ, γ b τ * v' i b τ) - (∑ b, ∑ τ, γ b τ * v i b τ)| := by
  set δ := |M| / |γ b τ| with hδ
  let e : Fin m → T → ℝ := fun b' τ' ↦ if b' = b ∧ τ' = τ then 1 else 0
  have hread (w : Fin m → T → ℝ) (c : ℝ) :
      (∑ b', ∑ τ', γ b' τ' * (w b' τ' + c * e b' τ')) =
        (∑ b', ∑ τ', γ b' τ' * w b' τ') + c * γ b τ := by
    have : (∑ b', ∑ τ', γ b' τ' * (c * e b' τ')) = c * γ b τ := by
      simp only [e, mul_ite, mul_one, mul_zero, ite_and]
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
        ring
      · intro b' _ hb'; simp [hb']
      · simp
    simp only [mul_add, Finset.sum_add_distrib, this]
  refine ⟨fun k ↦ if k = i then fun b' τ' ↦ v i b' τ' + δ * e b' τ'
    else if k = j then fun b' τ' ↦ v j b' τ' + (-(pres i * δ / pres j)) * e b' τ' else v k, ?_, ?_⟩
  · have hsum : ∀ k, pres k * (∑ b', ∑ τ', γ b' τ' *
        ((if k = i then fun b' τ' ↦ v i b' τ' + δ * e b' τ'
          else if k = j then fun b' τ' ↦ v j b' τ' + (-(pres i * δ / pres j)) * e b' τ'
          else v k) b' τ')) =
        pres k * (∑ b', ∑ τ', γ b' τ' * v k b' τ') +
          (if k = i then pres i * δ * γ b τ else 0) +
          (if k = j then -(pres i * δ * γ b τ) else 0) := by
      intro k
      by_cases hki : k = i
      · subst hki; simp only [↓reduceIte, hread, hij]; ring
      · by_cases hkj : k = j
        · subst hkj; simp only [hki, ↓reduceIte, hread]; field_simp; ring
        · simp [hki, hkj]
    rw [Finset.sum_congr rfl fun k _ ↦ hsum k]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · simp only [↓reduceIte, hread, add_sub_cancel_left]
    rw [abs_mul, hδ, abs_div, abs_abs, abs_abs, div_mul_cancel₀ _ (abs_ne_zero.mpr hγ)]
    exact le_abs_self M

/-- 16.24.5, DW4.6; ORDER L708. The local action read is the instance's own
output read of `(x_i, v_i)`, within a separately proved routing discrepancy of the
affine read `x + ℓ(v)`, `ℓ(v) = Σ γ_{bτ} v^b(τ)` (zero when exactly affine).
With fixed comparison banks `v̄_i` and zero comparison starts, on the DW4.3 event
the actual score is within
`E_i = |x_i(0)| + d_{Ti} + 2b_x + Σ|γ_{bτ}|(|v_i(0)-v̄_i| + HF_{v,bτ} + b_{v,bτ})`
plus the routing discrepancy of `T̄_i(1-e^{-νt}) + ℓ(v̄_i)`, paying activity and
every value-bank coordinate. A general coordinate-Lipschitz read uses its own
activity and bank constants instead. A forecast residual is no bound on `O`:
the global projected forecast can stay fixed while a content's own read moves
by any amount. -/
@[clause "16.24" 5]
theorem result_16_24_5_L708 (D : Box E a H) (S : Supports D) (P : Scores S)
    (cap : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ) (hcap : ∀ c, 0 ≤ cap c)
    (hbracket : ∀ ω ∈ D.received ∩ D.prepared, ∀ c,
      CompleteProjection.stoppedBracket E a (coordinateWeight c) H D.parameters.stop ω ≤
        ENNReal.ofReal (cap c)) :
    (∃ good : Set Ω, MeasurableSet good ∧ good ⊆ D.received ∩ D.prepared ∧
      1 - D.bill cap ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ t (ht : t ∈ Icc 0 (H : ℝ)) i,
        |E.observed.nativeScore H ω a false t i -
            (held (E.observed.member a).activity.ν (S.targetBar i) t + bankRead P.γ (P.vbar i))| ≤
          |mindActivity (E.observed.path a 0 ω) i| + S.targetError i +
            2 * D.allowance (.inr (.inl i)) +
            (∑ b, ∑ τ, |P.γ b τ| * (|mindValue (E.observed.path a 0 ω) i b τ - P.vbar i b τ| +
              H * (D.C * (E.observed.member a).η b * D.K b τ) +
              D.allowance (.inr (.inr (.inl (i, b, τ)))))) + P.routing ∧
        (∀ (Lx : ℝ) (Lv : Fin (n a) → V a → ℝ), 0 ≤ Lx → (∀ b τ, 0 ≤ Lv b τ) →
          (∀ z z' : NativeReadState (n a) (V a),
            |(E.observed.member a).reads.output z - (E.observed.member a).reads.output z'| ≤
              Lx * |z.val.1 - z'.val.1| + ∑ b, ∑ τ, Lv b τ * |z.val.2 b τ - z'.val.2 b τ|) →
          |E.observed.nativeScore H ω a false t i - (E.observed.member a).reads.output
              ⟨(held (E.observed.member a).activity.ν (S.targetBar i) t, P.vbar i),
                held_nonneg (E.observed.member a).activity.ν_pos.le (le_max_right _ _) ht.1⟩| ≤
            Lx * (|mindActivity (E.observed.path a 0 ω) i| + S.targetError i +
              2 * D.allowance (.inr (.inl i))) +
            ∑ b, ∑ τ, Lv b τ * (|mindValue (E.observed.path a 0 ω) i b τ - P.vbar i b τ| +
              H * (D.C * (E.observed.member a).η b * D.K b τ) +
              D.allowance (.inr (.inr (.inl (i, b, τ))))))) ∧
    (∀ (pres : Fin (N a) → ℝ) (vb : Fin (N a) → Fin (n a) → V a → ℝ) (i j : Fin (N a)),
      i ≠ j → pres j ≠ 0 → ∀ b τ, P.γ b τ ≠ 0 → ∀ M' : ℝ,
      ∃ vb' : Fin (N a) → Fin (n a) → V a → ℝ,
        ∑ k, pres k * bankRead P.γ (vb' k) = ∑ k, pres k * bankRead P.γ (vb k) ∧
        M' ≤ |bankRead P.γ (vb' i) - bankRead P.γ (vb i)|) := by
  refine ⟨?_, fun pres vb i j hij hj b τ hγ M' ↦
    forecast_not_local pres P.γ vb hij hj b τ hγ M'⟩
  obtain ⟨good, hm, hs, hp, he⟩ := D.closed_event cap hcap hbracket
  refine ⟨good, hm, hs, hp, fun ω hω t ht i ↦ ⟨P.score_close (he ω hω) ht i, ?_⟩⟩
  intro Lx Lv hLx hLv hLip
  have h := he ω hω
  have htH := Real.toNNReal_le_iff_le_coe.mpr ht.2
  have hx0 : 0 ≤ mindActivity (E.observed.path a t.toNNReal ω) i := ((h.box _ htH).1 i).1
  have hz : (⟨(max (mindActivity (E.observed.path a t.toNNReal ω) i) 0,
      mindValue (E.observed.path a t.toNNReal ω) i), le_max_right _ _⟩ :
        NativeReadState (n a) (V a)) = ⟨(mindActivity (E.observed.path a t.toNNReal ω) i,
      mindValue (E.observed.path a t.toNNReal ω) i), hx0⟩ :=
    Subtype.ext (by simp only [max_eq_left hx0])
  rw [Scores.nativeScore_eq ω ht, hz]
  refine (hLip _ _).trans (add_le_add ?_ (Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum
    fun τ _ ↦ mul_le_mul_of_nonneg_left ?_ (hLv b τ)))
  · apply mul_le_mul_of_nonneg_left _ hLx
    have hact := S.activity_close h 0 ht i
    have hcmp : S.comparison 0 i t = held (E.observed.member a).activity.ν (S.targetBar i) t := by
      unfold Supports.comparison held; ring
    rw [hcmp] at hact
    have hν := (E.observed.member a).activity.ν_pos
    have he0 : 0 ≤ Real.exp (-(E.observed.member a).activity.ν * t) := (Real.exp_pos _).le
    have he1 : Real.exp (-(E.observed.member a).activity.ν * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    have hdT := Scores.targetError_nonneg (S := S) h i
    refine hact.trans ?_
    unfold Supports.activityError
    rw [sub_zero]
    nlinarith [abs_nonneg (mindActivity (E.observed.path a 0 ω) i)]
  · have hFv := (D.stream_nonneg h.stream i).2 b τ
    have hv := h.value i b τ t.toNNReal htH
    rw [Real.coe_toNNReal _ ht.1] at hv
    have hm := mul_le_mul_of_nonneg_right ht.2 hFv
    have htri := abs_sub_le (mindValue (E.observed.path a t.toNNReal ω) i b τ)
      (mindValue (E.observed.path a 0 ω) i b τ) (P.vbar i b τ)
    change |mindValue (E.observed.path a t.toNNReal ω) i b τ - P.vbar i b τ| ≤ _
    unfold Box.Fv at hv hm
    linarith

/-- 16.24.6, DW4.7; ORDER L708. On the DW4.3 event, with a uniform score
allowance `E ≥ E_i` (DW4.6, entering discrepancies and routing included) for
every output and `E < 𝔟_j` for every output, a common eligible start at zero
(the actual carried release of the slot), the winner's raised own deadline
`𝔟_w + E < (1-e^{-νH})T̄_w`, and for every other native output either the raised-
own/lowered-rival product `(𝔟_w+E)T̄_j < (𝔟_j-E)T̄_w` (automatic for a zero
target), or a lowered requirement never reached by `H`, or a separately paid
below-threshold certificate on the actual path: V's native act in that slot is
`w`, first, by `H`, with probability at least one minus DW4.2's bill. Unequal
positive targets are allowed. Equality is no strict comparison: exact score ties
among qualifying outputs are settled only by V's actual priority order. -/
@[clause "16.24" 6]
theorem result_16_24_6_L708 (D : Box E a H) (S : Supports D) (P : Scores S)
    (cap : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ) (hcap : ∀ c, 0 ≤ cap c)
    (hbracket : ∀ ω ∈ D.received ∩ D.prepared, ∀ c,
      CompleteProjection.stoppedBracket E a (coordinateWeight c) H D.parameters.stop ω ≤
        ENNReal.ofReal (cap c))
    (Err : ℝ) (hErr : ∀ ω ∈ D.received ∩ D.prepared, ∀ i,
      (E.observed.member a).reads.outputs i = true → P.error ω i ≤ Err)
    (k : ℕ) (w : Fin (N a)) (hw : (E.observed.member a).reads.outputs w = true)
    (released : ∀ ω ∈ D.received ∩ D.prepared, E.observed.nativeRelease H ω a false k = 0)
    (need_pos : ∀ j, (E.observed.member a).reads.outputs j = true → Err < P.need j)
    (deadline : P.need w + Err <
      (1 - Real.exp (-(E.observed.member a).activity.ν * H)) * S.targetBar w)
    (rivals : ∀ j, j ≠ w → (E.observed.member a).reads.outputs j = true →
      (0 < S.targetBar j → (P.need w + Err) * S.targetBar j < (P.need j - Err) * S.targetBar w) ∨
      (1 - Real.exp (-(E.observed.member a).activity.ν * H)) * S.targetBar j < P.need j - Err ∨
      ∀ ω ∈ D.received ∩ D.prepared, ∀ t ∈ Icc 0 (H : ℝ),
        E.observed.nativeGuard H ω a false t j < 0) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ D.received ∩ D.prepared ∧
      1 - D.bill cap ≤ μ.real good ∧ ∀ ω ∈ good,
        (∃ t ∈ Icc 0 (H : ℝ), (E.observed.records H ω a false).val.val k = (t, Sum.inl w)) ∧
        (∀ t j, (E.observed.nativeSearch H ω a false k).event = some (t, j) →
          ∀ i, 0 ≤ E.observed.nativeGuard H ω a false t i →
            E.observed.nativeScore H ω a false t i = E.observed.nativeScore H ω a false t j →
            j ≤ i) := by
  obtain ⟨good, hm, hs, hp, he⟩ := D.closed_event cap hcap hbracket
  refine ⟨good, hm, hs, hp, fun ω hω ↦ ⟨?_, (P.hit_directions (he ω hω) (hErr ω (hs hω)) k).2.2⟩⟩
  have hheld : ∀ T : ℝ, held (E.observed.member a).activity.ν T H =
      (1 - Real.exp (-(E.observed.member a).activity.ν * H)) * T := fun T ↦ by
    unfold held; ring
  refine P.winner (he ω hω) (hErr ω (hs hω)) k w hw (released ω (hs hω)) need_pos
    (by rw [hheld]; exact deadline) (fun j hj ho ↦ ?_)
  rcases rivals j hj ho with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl (by rw [hheld]; exact h2))
  · exact Or.inr (Or.inr (h3 ω (hs hω)))

/-- 16.24.7, DW4.8; ORDER L708. On the DW4.3 event with uniform allowance `E`,
for every slot and with its actual carried release (the refractory clock is not
reset): every actual output hit at `t` has `t` after the release and a lowered
reference hit `𝔟_j - E ≤ x̄_j(t)`; a raised reference hit after the release forces
an actual hit by then; if the actual release lies in `[t₀⁻, t₀⁺]`, the winner's
raised envelope `max(t₀⁺, ĥ_w⁺)` is at most `H` and strictly before every other
output's lowered envelope `max(t₀⁻, ĥ_j⁻)` (hit times `ν⁻¹log(T̄/(T̄-b))`, infinite
otherwise), or that output is excluded, then V's act is `w` between the release
and the winner's envelope; and when options already qualify at release, the
current-score bar `Ō_w ≥ ω + E` and all-rival margins `Ō_w - Ō_j > 2E` through the
window make V choose `w` at the actual release. -/
@[clause "16.24" 7]
theorem result_16_24_7_L708 (D : Box E a H) (S : Supports D) (P : Scores S)
    (cap : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ) (hcap : ∀ c, 0 ≤ cap c)
    (hbracket : ∀ ω ∈ D.received ∩ D.prepared, ∀ c,
      CompleteProjection.stoppedBracket E a (coordinateWeight c) H D.parameters.stop ω ≤
        ENNReal.ofReal (cap c))
    (Err : ℝ) (hErr : ∀ ω ∈ D.received ∩ D.prepared, ∀ i,
      (E.observed.member a).reads.outputs i = true → P.error ω i ≤ Err) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ D.received ∩ D.prepared ∧
      1 - D.bill cap ≤ μ.real good ∧ ∀ ω ∈ good, ∀ k : ℕ,
        (∀ t j, (E.observed.nativeSearch H ω a false k).event = some (t, j) →
          (E.observed.member a).reads.outputs j = true ∧
          E.observed.nativeRelease H ω a false k ≤ t ∧
          P.need j - Err ≤ held (E.observed.member a).activity.ν (S.targetBar j) t) ∧
        (∀ w t, (E.observed.member a).reads.outputs w = true → t ∈ Icc 0 (H : ℝ) →
          E.observed.nativeRelease H ω a false k ≤ t →
          P.need w + Err ≤ held (E.observed.member a).activity.ν (S.targetBar w) t →
          ∃ s j, s ≤ t ∧ (E.observed.records H ω a false).val.val k = (s, Sum.inl j)) ∧
        (∀ (w : Fin (N a)) (t0m t0p : ℝ), (E.observed.member a).reads.outputs w = true →
          E.observed.nativeRelease H ω a false k ∈ Icc t0m t0p →
          (∀ j, (E.observed.member a).reads.outputs j = true → Err < P.need j) →
          max (t0p : WithTop ℝ)
            (Scores.hitTime (E.observed.member a).activity.ν (S.targetBar w) (P.need w + Err)) ≤
              (H : ℝ) →
          (∀ j, j ≠ w → (E.observed.member a).reads.outputs j = true →
            max (t0p : WithTop ℝ)
                (Scores.hitTime (E.observed.member a).activity.ν (S.targetBar w) (P.need w + Err)) <
              max (t0m : WithTop ℝ)
                (Scores.hitTime (E.observed.member a).activity.ν (S.targetBar j) (P.need j - Err)) ∨
            ∀ t ∈ Icc 0 (H : ℝ), E.observed.nativeGuard H ω a false t j < 0) →
          ∃ t : ℝ, (t : WithTop ℝ) ≤ max (t0p : WithTop ℝ)
              (Scores.hitTime (E.observed.member a).activity.ν (S.targetBar w) (P.need w + Err)) ∧
            E.observed.nativeRelease H ω a false k ≤ t ∧
            (E.observed.records H ω a false).val.val k = (t, Sum.inl w)) ∧
        (∀ (w : Fin (N a)) (t0m t0p : ℝ), (E.observed.member a).reads.outputs w = true →
          E.observed.nativeRelease H ω a false k ∈ Icc t0m t0p → t0p ≤ H →
          (∀ t ∈ Icc t0m t0p, (E.observed.member a).reads.actionBar + Err ≤ P.reference w t) →
          (∀ t ∈ Icc t0m t0p, ∀ j, j ≠ w → (E.observed.member a).reads.outputs j = true →
            2 * Err < P.reference w t - P.reference j t) →
          (E.observed.records H ω a false).val.val k =
            (E.observed.nativeRelease H ω a false k, Sum.inl w)) := by
  obtain ⟨good, hm, hs, hp, he⟩ := D.closed_event cap hcap hbracket
  refine ⟨good, hm, hs, hp, fun ω hω k ↦ ?_⟩
  have h := he ω hω
  have hd := P.hit_directions h (hErr ω (hs hω)) k
  exact ⟨hd.1, hd.2.1,
    fun w t0m t0p hw hrel hneed hdl hriv ↦
      P.window_winner h (hErr ω (hs hω)) k w hw hrel hneed hdl hriv,
    fun w t0m t0p hw hrel hH hbar hgap ↦
      P.release_winner h (hErr ω (hs hω)) k w hw hrel hH hbar hgap⟩

omit [Finite J] in
/-- 16.24.8; ORDER L708. Finitely many successive certificates on one native
record: block `j` certifies the native mark `w_j` in its slot within `[lo_j, hi_j]`
on an event `G_j` whose failure, conditional on the history certified by the
earlier blocks, is at most `Q_j` (`μ(G_0∩…∩G_{j-1}∖G_j) ≤ Q_j μ(G_0∩…∩G_{j-1})`).
Then all blocks succeed together with probability at least `1 - Σ_j Q_j`, with no
independence; every later release is the actual earlier hit plus the refractory
pause, from the actual inherited state, never a reset. -/
@[clause "16.24" 8]
theorem result_16_24_8_L708
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (H : ℝ≥0) (c : Bool) (m : ℕ) (slot : ℕ → ℕ) (w : ℕ → Fin (N a)) (lo hi : ℕ → ℝ)
    (G : ℕ → Set Ω) (hG : ∀ j, MeasurableSet (G j)) (Q : ℕ → ℝ) (hQ : ∀ j, 0 ≤ Q j)
    (certified : ∀ j < m, ∀ ω ∈ G j, ∃ t ∈ Icc (lo j) (hi j),
      (E.observed.records H ω a c).val.val (slot j) = (t, Sum.inl (w j)))
    (hcond : ∀ j < m, μ.real ((⋂ k ∈ Finset.range j, G k) ∩ (G j)ᶜ) ≤
      Q j * μ.real (⋂ k ∈ Finset.range j, G k)) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - ∑ j ∈ Finset.range m, Q j ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ j < m, ∃ t ∈ Icc (lo j) (hi j),
        (E.observed.records H ω a c).val.val (slot j) = (t, Sum.inl (w j)) ∧
        E.observed.nativeRelease H ω a c (slot j + 1) = t + (E.observed.member a).pause c :=
  successive_marks E a H c m slot w lo hi G hG Q hQ certified hcond

/-- 16.24.1; ORDER L708. Under the complete cap-closure (DW4.1--DW4.3), support
(DW4.4), trace (DW4.5 with D4), local-score (DW4.6) and native-race (DW4.7)
margins, on one event of probability at least
`1 - min(1, Q_u + Q_prep + 2Σ_ℓ exp(-b_ℓ²/(2V_ℓ(H))))`: the run never leaves its
box through `H`; every strict comparison of two description-weight reads whose
reference gap exceeds their summed errors keeps its sign at every time; and the
supported native action `w` is V's act in its slot by `H`. -/
@[clause "16.24" 1]
theorem result_16_24_1_L708 (D : Box E a H) (S : Supports D) (P : Scores S)
    (cap : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ) (hcap : ∀ c, 0 ≤ cap c)
    (hbracket : ∀ ω ∈ D.received ∩ D.prepared, ∀ c,
      CompleteProjection.stoppedBracket E a (coordinateWeight c) H D.parameters.stop ω ≤
        ENNReal.ofReal (cap c))
    (Err : ℝ) (hErr : ∀ ω ∈ D.received ∩ D.prepared, ∀ i,
      (E.observed.member a).reads.outputs i = true → P.error ω i ≤ Err)
    (k : ℕ) (w : Fin (N a)) (hw : (E.observed.member a).reads.outputs w = true)
    (released : ∀ ω ∈ D.received ∩ D.prepared, E.observed.nativeRelease H ω a false k = 0)
    (need_pos : ∀ j, (E.observed.member a).reads.outputs j = true → Err < P.need j)
    (deadline : P.need w + Err <
      (1 - Real.exp (-(E.observed.member a).activity.ν * H)) * S.targetBar w)
    (rivals : ∀ j, j ≠ w → (E.observed.member a).reads.outputs j = true →
      (0 < S.targetBar j → (P.need w + Err) * S.targetBar j < (P.need j - Err) * S.targetBar w) ∨
      (1 - Real.exp (-(E.observed.member a).activity.ν * H)) * S.targetBar j < P.need j - Err ∨
      ∀ ω ∈ D.received ∩ D.prepared, ∀ t ∈ Icc 0 (H : ℝ),
        E.observed.nativeGuard H ω a false t j < 0) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ D.received ∩ D.prepared ∧
      1 - min 1 (D.inputFailure + D.prepFailure + 2 * ∑ k : A595Finite.Innovation (N a) (n a) (V a),
        Real.exp (-D.allowance (A595Finite.innovationCoordinate k) ^ 2 /
          (2 * cap (A595Finite.innovationCoordinate k)))) ≤ μ.real good ∧
      ∀ ω ∈ good, (H : WithTop ℝ≥0) < D.parameters.stop ω ∧
        (∀ t ≤ H, InCorridorBox 0 D.X D.Xr D.W D.v (E.observed.path a t ω)) ∧
        (∀ t ∈ Icc 0 (H : ℝ), ∀ i j x0 y0, S.activityError x0 ω i t + S.activityError y0 ω j t <
            S.comparison x0 i t - S.comparison y0 j t →
          mindActivity (E.observed.path a t.toNNReal ω) j <
            mindActivity (E.observed.path a t.toNNReal ω) i) ∧
        ∃ t ∈ Icc 0 (H : ℝ), (E.observed.records H ω a false).val.val k = (t, Sum.inl w) := by
  obtain ⟨good, hm, hs, hp, he⟩ := D.closed_event cap hcap hbracket
  have hheld : ∀ T : ℝ, held (E.observed.member a).activity.ν T H =
      (1 - Real.exp (-(E.observed.member a).activity.ν * H)) * T := fun T ↦ by
    unfold held; ring
  refine ⟨good, hm, hs, hp, fun ω hω ↦ ⟨(he ω hω).exit, (he ω hω).box,
    fun t ht i j x0 y0 hgap ↦ ?_, ?_⟩⟩
  · have hi := abs_le.mp (S.activity_close (he ω hω) x0 ht i)
    have hj := abs_le.mp (S.activity_close (he ω hω) y0 ht j)
    linarith [hi.1, hj.2]
  · refine P.winner (he ω hω) (hErr ω (hs hω)) k w hw (released ω (hs hω)) need_pos
      (by rw [hheld]; exact deadline) (fun j hj ho ↦ ?_)
    rcases rivals j hj ho with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl (by rw [hheld]; exact h2))
    · exact Or.inr (Or.inr (h3 ω (hs hω)))

end
end MindFormal.A705SupportChoices
