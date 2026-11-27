import MindFormal.Run.CountableContinuationRepair.SharpEvent
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableContinuationRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration CountableScopeRepair
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- Verified RP8–9 held comparison, not a bound on the desired native error. -/
structure SharpReference {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (P : SharpPath N n T Λ) (H X Xr ρW ρv : ℝ) (U : Set (Fin N → ℝ)) where
  ub : ℝ → Fin N → ℝ
  qb : ℝ → Fin N → ℝ
  xb0 : Fin N → ℝ
  xb : ℝ → Fin N → ℝ
  Lu : ℝ
  Lq : ℝ
  Lv : ℝ
  LR : ℝ
  Lψ : ℝ
  Δu : ℝ
  Δq : ℝ
  d0 : ℝ
  Lu_nonneg : 0 ≤ Lu
  Lq_nonneg : 0 ≤ Lq
  Lv_nonneg : 0 ≤ Lv
  LR_nonneg : 0 ≤ LR
  Lψ_nonneg : 0 ≤ Lψ
  Δu_nonneg : 0 ≤ Δu
  Δq_nonneg : 0 ≤ Δq
  d0_nonneg : 0 ≤ d0
  input : ∀ w ∈ Icc 0 H, 0 ≤ ub w ∧ ub w ∈ U
  mode : ∀ w ∈ Icc 0 H, ∀ i, qb w i ∈ ({0,1} : Set ℝ)
  start : ∀ i, 0 ≤ xb0 i ∧ max (xb0 i) (1-P.data.activity.g) ≤ X
  target_integrable : ∀ i, IntervalIntegrable (P.heldTarget ub qb xb i) volume 0 H
  equation : ∀ t ∈ Icc 0 H, ∀ i, xb t i = expConv P.data.activity.ν (xb0 i)
    (P.heldTarget ub qb xb i) t
  entrance : ∀ i, |mindActivity (P.state 0) i - xb0 i| ≤ d0
  drive : ∀ w ∈ Icc 0 H, ∀ (i : Fin N) (v : Fin n → T → ℝ),
    (∀ b t, |v b t - mindValue (P.state 0) i b t| ≤ ρv) →
    |P.data.drive (P.input w i) (P.pulse w i) v -
      P.data.drive (ub w i) (qb w i) (mindValue (P.state 0) i)| ≤
      Lu * |P.input w i - ub w i| + Lq * |P.pulse w i - qb w i| +
        Lv * ‖v - mindValue (P.state 0) i‖
  residue : ∀ (i : Fin N) (r : Λ → ℝ), (∀ l, 0 ≤ r l ∧ r l ≤ Xr) →
    |P.data.residue r - P.data.residue (mindTrace (P.state 0) i)| ≤
      LR * ‖r - mindTrace (P.state 0) i‖
  transform : ∀ s s' (u u' q q' : Fin N → ℝ),
    InCorridorBox (P.state 0) X Xr ρW ρv s → InCorridorBox (P.state 0) X Xr ρW ρv s' →
    0 ≤ u → u ∈ U → 0 ≤ u' → u' ∈ U →
    (∀ i, q i ∈ ({0,1} : Set ℝ)) → (∀ i, q' i ∈ ({0,1} : Set ℝ)) → ∀ i,
    |P.data.transform.ψ (corridorRaw P.data u q s i) -
      P.data.transform.ψ (corridorRaw P.data u' q' s' i)| ≤
      Lψ * |corridorRaw P.data u q s i - corridorRaw P.data u' q' s' i|
  input_integrable : IntervalIntegrable (fun w ↦ ‖P.input w - ub w‖) volume 0 H
  mode_integrable : IntervalIntegrable (fun w ↦ ‖P.pulse w - qb w‖) volume 0 H
  input_budget : ∀ t ∈ Icc 0 H, P.data.activity.ν * ∫ w in (0:ℝ)..t,
    Real.exp (-P.data.activity.ν * (t-w)) * ‖P.input w - ub w‖ ≤ Δu
  mode_budget : ∀ t ∈ Icc 0 H, P.data.activity.ν * ∫ w in (0:ℝ)..t,
    Real.exp (-P.data.activity.ν * (t-w)) * ‖P.pulse w - qb w‖ ≤ Δq

namespace SharpReference
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
  {P : SharpPath N n T Λ} {H X Xr ρW ρv : ℝ} {U : Set (Fin N → ℝ)}
  (R : SharpReference P H X Xr ρW ρv U)

def error (KW Kv bx bW bv lam : ℝ) : ℝ :=
  let εW := KW * H + bW
  let εv := Kv * H + bv
  let εr := min Xr (lam * Xr * H)
  let LT := (N : ℝ) * R.Lψ / P.data.activity.σ
  let Lstar := R.Lψ / P.data.activity.σ * ∑ i, ∑ j, |mindRelation (P.state 0) i j|
  let εT := LT * ((R.Lv * εv + R.LR * εr + (N : ℝ) * X * εW) *
    (1 - Real.exp (-P.data.activity.ν * H)) + R.Lu * R.Δu + R.Lq * R.Δq)
  (R.d0 + 2 * bx + εT) * Real.exp (P.data.activity.ν * Lstar * H)

/-- The printed sharp activity allowance is nonnegative, also with empty
content/trace families or zero row allowances. -/
theorem error_nonneg {KW Kv bx bW bv lam : ℝ}
    (hH : 0 ≤ H) (hX : 0 ≤ X) (hXr : 0 ≤ Xr)
    (hKW : 0 ≤ KW) (hKv : 0 ≤ Kv) (hbx : 0 ≤ bx)
    (hbW : 0 ≤ bW) (hbv : 0 ≤ bv) (hlam : 0 ≤ lam) :
    0 ≤ R.error KW Kv bx bW bv lam := by
  have hν := P.data.activity.ν_pos
  have hσ := P.data.activity.σ_pos
  have he : 0 ≤ 1 - Real.exp (-P.data.activity.ν * H) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have hLu := R.Lu_nonneg
  have hLq := R.Lq_nonneg
  have hLv := R.Lv_nonneg
  have hLR := R.LR_nonneg
  have hLψ := R.Lψ_nonneg
  have hΔu := R.Δu_nonneg
  have hΔq := R.Δq_nonneg
  have hd0 := R.d0_nonneg
  unfold error
  dsimp only
  positivity

end SharpReference

/-- RP10 for either complete score. A local score Lipschitz estimate can
be substituted for `hread`; the bound reads every value element. -/
theorem sharp_score_transfer {I K T : Type*} [Fintype I] [Fintype K] [Fintype T]
    {x xb : I → ℝ} {v vb : I → K → T → ℝ} {ex ev Lx Lv : ℝ}
    (hx0 : 0 ≤ ex) (hv0 : 0 ≤ ev) (hLx : 0 ≤ Lx) (hLv : 0 ≤ Lv)
    (hx : ∀ i, |x i - xb i| ≤ ex) (hv : ∀ i b t, |v i b t - vb i b t| ≤ ev)
    (score : (I → ℝ) → (I → K → T → ℝ) → ℝ)
    (hread : |score x v - score xb vb| ≤ Lx * ‖x - xb‖ + Lv * ‖v - vb‖) :
    |score x v - score xb vb| ≤ Lx * ex + Lv * ev := by
  have hxn : ‖x - xb‖ ≤ ex := (pi_norm_le_iff_of_nonneg hx0).mpr (by simpa using hx)
  have hvn : ‖v - vb‖ ≤ ev := by
    apply (pi_norm_le_iff_of_nonneg hv0).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hv0).mpr
    intro b
    apply (pi_norm_le_iff_of_nonneg hv0).mpr
    intro t
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using hv i b t
  exact hread.trans (add_le_add (mul_le_mul_of_nonneg_left hxn hLx)
    (mul_le_mul_of_nonneg_left hvn hLv))

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- Sharp RP9 on the same good event derived from the original rows. -/
theorem native_sharp_certificate (C : SharpControl E a H) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ C.enclosure ∧
      1-C.failure ≤ μ.real good ∧ ∀ ω ∈ good, ∃ R : SharpRealization E a ω,
        (H : WithTop ℝ≥0) < exitTime C.gauge 1 ω ∧
        (∀ t ≤ H, InCorridorBox (E.observed.path a 0 ω) C.X C.Xr C.ρW C.ρv (E.observed.path a t ω)) ∧
        ∀ Q : SharpReference R.path H C.X C.Xr C.ρW C.ρv C.inputs,
          ∀ t ∈ Icc 0 (H : ℝ),
            (∀ i, |mindActivity (E.observed.path a t.toNNReal ω) i-Q.xb t i| ≤
              Q.error C.KW C.Kv C.bx C.bW C.bv C.lam) ∧
            (∀ i j, |mindRelation (E.observed.path a t.toNNReal ω) i j-
              mindRelation (E.observed.path a 0 ω) i j| ≤ C.KW * H+C.bW) ∧
            (∀ i b v, |mindValue (E.observed.path a t.toNNReal ω) i b v-
              mindValue (E.observed.path a 0 ω) i b v| ≤ C.Kv * H+C.bv) ∧
            ∀ i l, |mindTrace (E.observed.path a t.toNNReal ω) i l-
              mindTrace (E.observed.path a 0 ω) i l| ≤ min C.Xr (C.lam*C.Xr*H) := by
  obtain ⟨good, hm, he, hp, hg⟩ := C.certificate
  refine ⟨good, hm, he, hp, ?_⟩
  intro ω hω
  obtain ⟨R, hext, hbox, hn⟩ := hg ω hω
  refine ⟨R, hext, hbox, ?_⟩
  intro Q t ht
  have hstart : R.path.state 0 = E.observed.path a 0 ω := by simpa using R.state 0
  have hU : ∀ s ∈ Icc 0 (H : ℝ), R.path.input s ∈ C.inputs := by
    intro s hs
    rw [R.input]
    exact C.input ω (he hω) _ (Real.toNNReal_le_iff_le_coe.mpr hs.2)
  have hKW := C.relation_writer ω (he hω)
  have hKv := C.value_writer ω (he hω)
  have hW : ∀ s ∈ Icc 0 (H : ℝ), ∀ i j, |R.path.driver s.toNNReal (.inl (i,j))| ≤ C.bW := by
    intro s hs i j
    rw [R.innovation]
    exact (hn _ _ (Real.toNNReal_le_iff_le_coe.mpr hs.2)).trans (C.relation_allowance i j)
  have hv : ∀ s ∈ Icc 0 (H : ℝ), ∀ i b v,
      |R.path.driver s.toNNReal (.inr (.inr (.inl (i,b,v))))| ≤ C.bv := by
    intro s hs i b v
    rw [R.innovation]
    exact (hn _ _ (Real.toNNReal_le_iff_le_coe.mpr hs.2)).trans (C.value_allowance i b v)
  have hx : ∀ s ∈ Icc 0 (H : ℝ), ∀ i, |R.path.driver s.toNNReal (.inr (.inl i))| ≤ C.bx := by
    intro s hs i
    rw [R.innovation]
    exact (hn _ _ (Real.toNNReal_le_iff_le_coe.mpr hs.2)).trans (C.activity_allowance i)
  have hr0 : ∀ i l, mindTrace (R.path.state 0) i l ≤ C.Xr := by rw [hstart]; exact C.trace_start ω (he hω)
  have hrate : ∀ l, R.path.data.rate l ≤ C.lam := by rw [R.data]; exact C.rate
  have hcx : ∀ i, max (mindActivity (R.path.state 0) i) (1-R.path.data.activity.g)+2*C.bx ≤ C.X := by
    rw [R.data, hstart]
    exact fun i ↦ (C.activity_close ω (he hω) i).le
  have hKW' : ∀ s, InCorridorBox (R.path.state 0) C.X C.Xr C.ρW C.ρv s →
      ∀ u q, 0 ≤ u → u ∈ C.inputs → (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift R.path.data u q s (.inl (i,j))| ≤ C.KW := by
    simpa only [R.data, hstart] using hKW
  have hKv' : ∀ s, InCorridorBox (R.path.state 0) C.X C.Xr C.ρW C.ρv s →
      ∀ u q, 0 ≤ u → u ∈ C.inputs → (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i b v,
      |assembledDrift R.path.data u q s (.inr (.inr (.inl (i,b,v))))| ≤ C.Kv := by
    simpa only [R.data, hstart] using hKv
  have ha := R.path.sharp_corridor (H := (H : ℝ)) (t1 := (H : ℝ)) le_rfl C.trace_box hr0
    C.lam_nonneg hrate C.KW_nonneg C.Kv_nonneg C.bx_nonneg C.bW_nonneg C.bv_nonneg
    hU hKW' hKv' hx hW hv C.relation_close C.value_close hcx
    Q.ub Q.qb Q.xb0 Q.xb Q.input Q.mode Q.start Q.target_integrable Q.equation Q.entrance
    Q.drive Q.residue Q.transform Q.Lu_nonneg Q.Lq_nonneg Q.Lv_nonneg Q.LR_nonneg Q.Lψ_nonneg
    Q.input_integrable Q.mode_integrable Q.input_budget Q.mode_budget
  have hb := R.path.box_closure (H := (H : ℝ)) (t1 := (H : ℝ)) le_rfl C.trace_box hr0 hrate
    C.KW_nonneg C.Kv_nonneg hU hKW' hKv' hx hW hv C.relation_close C.value_close hcx t ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [R.state, SharpReference.error, Fintype.card_fin] using ha t ht
  · intro i j
    simpa only [R.state, Real.toNNReal_zero] using (hb.2.2.1 i j).trans
      (add_le_add (mul_le_mul_of_nonneg_left ht.2 C.KW_nonneg) (le_refl _))
  · intro i b v
    simpa only [R.state, Real.toNNReal_zero] using (hb.2.2.2.1 i b v).trans
      (add_le_add (mul_le_mul_of_nonneg_left ht.2 C.Kv_nonneg) (le_refl _))
  · intro i l
    simpa only [R.state, Real.toNNReal_zero] using (hb.2.2.2.2 i l).trans
      (min_le_min le_rfl (mul_le_mul_of_nonneg_left ht.2
        (mul_nonneg C.lam_nonneg (C.X_pos.le.trans C.trace_box))))

end
end MindFormal.CountableContinuationRepair
