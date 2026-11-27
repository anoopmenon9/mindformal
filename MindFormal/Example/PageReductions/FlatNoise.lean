import MindFormal.Example.PageReductions.FlatRun
import MindFormal.Run.RestartedExcursion
set_option linter.style.header false

/-! The original TR/PAGE activity and relation tube bill. The value rows
stay live. Correlations between billed rows do not change this union bound. -/
namespace MindFormal.PageReductions.Flat
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Billed (N : ℕ) := (Fin N × Fin N) ⊕ Fin N

def billedRow {N : ℕ} : Billed N → Coord N
  | .inl ij => .inl ij
  | .inr i => .inr (.inl i)

def billedBound {N : ℕ} (bx bw : ℝ) : Billed N → ℝ
  | .inl _ => bw
  | .inr _ => bx

theorem billed_square {N : ℕ} (P : Parameters N) (d : Billed N) :
    loadNormSq (matrix P (billedRow d)) = P.noise (billedRow d)^2 := by
  have hh (c : Coord N) :
      (∑ j, (if j = P.source c then P.noise c else 0)^2) = P.noise c^2 := by
    simp only [ite_pow, zero_pow (by decide : 2 ≠ 0)]
    rw [Finset.sum_eq_single (P.source c)]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  cases d <;> exact hh _

theorem billed_ne_zero {N : ℕ} (P : Parameters N) (d : Billed N) :
    matrix P (billedRow d) ≠ 0 := by
  intro he
  have hh := congrFun he (P.source (billedRow d))
  have hp := P.noise_pos (billedRow d)
  cases d <;> simp only [billedRow, matrix, ite_true, Pi.zero_apply] at hh hp <;> linarith

def tubePrice (N : ℕ) (sx sw bx bw t : ℝ) : ℝ :=
  2*N*Real.exp (-(bx^2/(2*sx^2*t))) + 2*(N:ℝ)^2*Real.exp (-(bw^2/(2*sw^2*t)))

theorem billed_price {N : ℕ} (P : Parameters N) (sx sw bx bw : ℝ) (t : ℝ≥0)
    (hx : ∀ i, P.noise (.inr (.inl i)) = sx)
    (hw : ∀ i j, P.noise (.inl (i, j)) = sw) :
    (∑ d ∈ Finset.univ.filter (fun d : Billed N ↦ matrix P (billedRow d) ≠ 0),
      2*Real.exp (-(billedBound bx bw d^2 /
        (2*loadNormSq (matrix P (billedRow d))*t)))) = tubePrice N sx sw bx bw t := by
  have hf : Finset.univ.filter (fun d : Billed N ↦ matrix P (billedRow d) ≠ 0) =
      Finset.univ := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact billed_ne_zero P d
  rw [hf]
  simp_rw [billed_square]
  simp only [Fintype.sum_sum_type, billedBound, billedRow, hx, hw,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  unfold tubePrice
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Parameters N) (G : EquationGround Ω (Coord N)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) G)

local notation "E" => experimentWorld P G hG H W

/-- The exact two-block bill applies also after a finite stopping start.
Only the original positive scalar loadings and the original horizon are used. -/
theorem tube_probability {sx sw bx bw : ℝ} (hbx : 0 < bx) (hbw : 0 < bw)
    (hx : ∀ i, P.noise (.inr (.inl i)) = sx)
    (hw : ∀ i j, P.noise (.inl (i, j)) = sw)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime G.filtration
      (fun ω ↦ (τ ω : WithTop ℝ≥0))) (t : ℝ≥0) (ht : 0 < t)
    (hhor : ∀ᵐ ω ∂G.μ, τ ω + t ≤ H) :
    G.μ.real ((E).ownExcursion billedRow (billedBound bx bw) τ t) ≤
      min 1 (tubePrice N sx sw bx bw t) := by
  have := G.probability
  have hh := (E).ownExcursion_probability (constantNoise P) billedRow
    (billedBound bx bw) (by intro d; cases d <;> assumption) hτ t ht hhor
  change G.μ.real _ ≤ ∑ d ∈ Finset.univ.filter
    (fun d : Billed N ↦ matrix P (billedRow d) ≠ 0),
    2*Real.exp (-(billedBound bx bw d^2 /
      (2*loadNormSq (matrix P (billedRow d))*t))) at hh
  rw [billed_price P sx sw bx bw t hx hw] at hh
  exact le_min measureReal_le_one hh

/-- A measurable event with the original capped bill supplies the whole
activity/relation tube of the original experiment. No path bound is assumed. -/
theorem tube_event {sx sw bx bw : ℝ} (hbx : 0 < bx) (hbw : 0 < bw)
    (hx : ∀ i, P.noise (.inr (.inl i)) = sx)
    (hw : ∀ i j, P.noise (.inl (i, j)) = sw)
    (t : ℝ≥0) (ht : 0 < t) (htH : t ≤ H) :
    ∃ A : Set Ω, MeasurableSet A ∧
      1-min 1 (tubePrice N sx sw bx bw t) ≤ G.μ.real A ∧
      ∀ᵐ ω ∂G.μ, ω ∈ A →
        (∀ s ∈ Icc (0:ℝ) t, ∀ i,
          |((E).supportHistory ω).driver s.toNNReal (.inr (.inl i))| ≤ bx) ∧
        (∀ s ∈ Icc (0:ℝ) t, ∀ i j,
          |((E).supportHistory ω).driver s.toNNReal (.inl (i,j))| ≤ bw) := by
  have := G.probability
  let bad := (E).ownExcursion billedRow (billedBound bx bw) (fun _ ↦ 0) t
  have hτ := isStoppingTime_const G.filtration (0 : ℝ≥0)
  have hhor : ∀ᵐ ω ∂G.μ, (0 : ℝ≥0)+t ≤ (E).horizon :=
    Eventually.of_forall fun _ ↦ by change (0 : ℝ≥0)+t ≤ H; simpa using htH
  have hm : MeasurableSet bad := (E).ownExcursion_measurable (constantNoise P)
    billedRow (billedBound bx bw) hτ t hhor
  have hp := tube_probability P G hG H W hbx hbw hx hw hτ t ht hhor
  refine ⟨badᶜ, hm.compl, ?_, ?_⟩
  · have hc := probReal_add_probReal_compl (μ := G.μ) hm
    change G.μ.real bad ≤ _ at hp
    linarith
  · filter_upwards [physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData]
      with ω hω hgood
    have hb (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) (d : Billed N) :=
      (E).driver_of_no_excursion billedRow (billedBound bx bw) hω hgood
        (by simpa only [zero_add, NNReal.coe_zero] using hs) d
    have hh (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) (d : Billed N) :
        |((E).supportHistory ω).driver s.toNNReal (billedRow d)| ≤ billedBound bx bw d := by
      simpa only [((E).supportHistory ω).driver_zero, Pi.zero_apply, sub_zero] using hb s hs d
    exact ⟨fun s hs i ↦ hh s hs (.inr i), fun s hs i j ↦ hh s hs (.inl (i,j))⟩

end
end MindFormal.PageReductions.Flat
