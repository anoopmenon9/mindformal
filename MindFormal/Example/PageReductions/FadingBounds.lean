import MindFormal.Example.PageReductions.FadingFamily
set_option linter.style.header false

/-! A5: the original own-run relation envelope and raw-input perturbation. -/
namespace MindFormal.PageReductions.Fading
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Flat.Parameters N) (G : EquationGround Ω (Flat.Coord N))
    (hG : CompletedEquationGround G) (H : ℝ≥0)
    (W : ConstructedWorld (Flat.mind P) G) (ω : Ω)
local notation "R" => StateExperiment.supportHistory (Flat.experimentWorld P G hG H W) ω

/-- Original A5, from zero: no actual relation cap is supplied. -/
theorem relations (hsat : P.saturated = true) {U b t : ℝ}
    (hU : 0 ≤ U) (hb : 0 ≤ b) (hbg : b < P.activity.g / 4) (ht : 0 ≤ t)
    (hu : ∀ r ∈ Ioc 0 t, ∀ i, (R).input r i ≤ U)
    (hx : ∀ r ∈ Icc 0 t, ∀ i, |(R).driver r.toNNReal (.inr (.inl i))| ≤ b)
    (hw : ∀ r ∈ Icc 0 t, ∀ i j, |(R).driver r.toNNReal (.inl (i, j))| ≤ b)
    (i j : Fin N) : |mindRelation ((R).state t) i j| ≤ writerEnvelope P U b t := by
  have hstart : (R).state 0 = 0 := by rw [physicalGlobal_state_zero]; rfl
  have hcaps := Flat.activity_trace_caps P G hG H W ω hb
    (X := 1) (by linarith [P.activity.g_pos]) hx
  have hh := (R).nonfloor_linear_from (fun ij : Fin N × Fin N ↦ Sum.inl ij)
    (fun _ ↦ rfl) le_rfl ht (W := 0) (b := b) (c := writerRate P) (F := writerForce P U)
    le_rfl hb (writerForce_nonneg P hU) (writerRate_pos P)
    (by intro ij; rw [hstart]; simp)
    (fun r hr ij ↦ by simpa [(R).driver_zero] using hw r hr ij.1 ij.2) (by
      intro r hr ij
      exact writer_bound P hsat ((R).state r) ((R).input r) ((R).pulse r)
        ((R).realPath r).property (fun k ↦ (hcaps r ⟨hr.1.le, hr.2⟩ k).1.2)
        (fun k l ↦ norm_le_pi_norm (fun kl : Fin N × Fin N ↦ (R).state r (.inl kl)) (k,l))
        (fun k ↦ ⟨(R).input_nonneg r k, hu r hr k⟩) ((R).pulse_mem r) ij.1 ij.2) (i,j)
  simp only [sub_zero, zero_add] at hh
  exact hh.trans_eq (by unfold writerEnvelope; ring)

def errorZero (P : Flat.Parameters N) (U t : ℝ) : ℝ :=
  (N+1)*(2*P.focus+N*(writerForce P U/writerRate P)*
    (Real.exp (writerRate P*t)-1))/P.activity.σ
def errorSlope (P : Flat.Parameters N) (t : ℝ) : ℝ :=
  N*(N+1)*Real.exp (writerRate P*t)/P.activity.σ

theorem errorSlope_nonneg (P : Flat.Parameters N) (t : ℝ) : 0 ≤ errorSlope P t := by
  have hσ := P.activity.σ_pos
  unfold errorSlope
  positivity

/-- Original A5 d0+d1 b, before the reflected convolution's 2b cost. -/
theorem target_error (hsat : P.saturated = true) (hres : P.residue = P.focus)
    {U b t : ℝ} (hU : 0 ≤ U) (hb : 0 ≤ b) (hbg : b < P.activity.g / 4)
    (hu : ∀ r ∈ Ioc 0 t, ∀ i, (R).input r i ≤ U)
    (hx : ∀ r ∈ Icc 0 t, ∀ i, |(R).driver r.toNNReal (.inr (.inl i))| ≤ b)
    (hw : ∀ r ∈ Icc 0 t, ∀ i j, |(R).driver r.toNNReal (.inl (i, j))| ≤ b) :
    ∀ r ∈ Icc 0 t, ∀ i,
      |(R).target i r-normalizedTarget P.activity.σ P.activity.g ((R).input r) i| ≤
        errorZero P U t+errorSlope P t*b := by
  have hcaps := Flat.activity_trace_caps P G hG H W ω hb
    (X := 1) (by linarith [P.activity.g_pos]) hx
  intro r hr i
  let cap := writerEnvelope P U b t
  have hcap : ∀ k l, |mindRelation ((R).state r) k l| ≤ cap := by
    intro k l
    exact (relations P G hG H W ω hsat hU hb hbg hr.1
      (fun s hs ↦ hu s ⟨hs.1, hs.2.trans hr.2⟩)
      (fun s hs ↦ hx s ⟨hs.1, hs.2.trans hr.2⟩)
      (fun s hs ↦ hw s ⟨hs.1, hs.2.trans hr.2⟩) k l).trans
      (writerEnvelope_mono P hU hb hr.2)
  let J := assembledInputs (R).data ((R).input r) ((R).pulse r) ((R).state r)
  have hj (k : Fin N) : |J k-(R).input r k| ≤ N*cap+2*P.focus := by
    have hh := abs_max_sub_max_le_abs
      (corridorRaw (R).data ((R).input r) ((R).pulse r) ((R).state r) k)
      ((R).input r k) 0
    rw [max_eq_left (show (0:ℝ) ≤ (R).input r k from (R).input_nonneg r k)] at hh
    have hp := Flat.raw_perturbation P ((R).state r) ((R).input r) ((R).pulse r)
      ((R).realPath r).property (fun k ↦ (hcaps r hr k).1.2)
      (fun k ↦ (hcaps r hr k).2.2) hcap ((R).pulse_mem r) k
    rw [hres, abs_of_pos P.focus_pos] at hp
    exact hh.trans (hp.trans_eq (by ring))
  have hl := normalizedTarget_lipschitz (g := P.activity.g) P.activity.σ_pos J ((R).input r)
    (fun k ↦ le_max_right _ _) ((R).input_nonneg r) i
  have hsum : (∑ k, |J k-(R).input r k|) ≤ N*(N*cap+2*P.focus) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) ↦ hj k)
  have hp : 0 ≤ N*cap+2*P.focus := (abs_nonneg _).trans (hj i)
  have hσ := P.activity.σ_pos
  refine hl.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_)
  calc
    _ = (N/P.activity.σ)*(N*cap+2*P.focus) := by ring
    _ ≤ ((N+1)/P.activity.σ)*(N*cap+2*P.focus) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hσ.le) hp
    _ = errorZero P U t+errorSlope P t*b := by
      unfold errorZero errorSlope cap writerEnvelope
      ring

end
end MindFormal.PageReductions.Fading
