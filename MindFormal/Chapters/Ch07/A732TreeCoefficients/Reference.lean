import MindFormal.Chapters.Ch07.A726AnalyticReference.Reference
import MindFormal.Tools.A732TreeCoefficients.Butcher
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A732TreeCoefficients
noncomputable section
open Set MeasureTheory Finset MindFormal.A726AnalyticReference
open scoped NNReal Nat
attribute [local instance] Classical.propDecidable

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 12.29.9, (RC9.9)–(RC9.10) with the tagged identity (RC9.9a), paragraph 6: the analytic
native-release corner, every mechanism retained. Everything `result_12_29_9_L726` states (RC9.9: the
mind's own noise-free coupled reference has the listed native records and is on every block the
evaluated series with s₀ the center, the printed recursion, convergence for |w| < 2R, the field's
equation, ‖s_m‖ ≤ 2RK/(2R)^m and the remainder bound; RC9.10: the awareness-threshold cohort's common
reference and records, monotone test activity, recall iff α ≤ x̄_i^end and the clipped uniform
average), and RC9.9a: the same coefficients without the recursion. A finite unordered rooted tree t
is its Matula–Göbel code (• = 1, a root with children t₁ … t_j is p_{t₁} ⋯ p_{t_j}), so that its
children, with multiplicities, are its prime factors and grafting is a one-to-one coding of
unordered trees; |t| = 1 + Σ_h |t_h|, Γ_tree(t) = |t| Π_h Γ_tree(t_h), Γ_sym(t) = Π_u n_u! Π_h Γ_sym(t_h)
with n_u the multiplicity of each distinct child. With local time adjoined, 𝔟⁺ = (𝔟, 1) at
(s⁰, 0), the evaluated elementary differentials are F_• = 𝔟⁺(s⁰, 0) and
F_[t₁,…,t_j] = D^j 𝔟⁺(s⁰, 0)[F_{t₁}, …, F_{t_j}], D^j the iterated Fréchet derivative; then for every
patch of the corner and every m ≥ 1, s_{ℓ,m} = Σ_{|t|=m} (F_t)_ℓ / (Γ_sym(t) Γ_tree(t)). Analyticity
of the field and the release firing are the corner's printed conditions; the solution, its
coefficients, both forms and the native records are proved. Steps: none. -/
@[clause "12.29" 9]
theorem result_12_29_9_L732 :
    (∀ {H : ℝ} (D : PhysicalCouplingData H N n T Λ) (C : CornerData N n T Λ),
      D.driver = 0 → AnalyticCorner D C →
      D.coupledHistory = C.clocks D.pause D.pause_pos ∧
      (∀ t ∈ Icc 0 H, (physicalPathValue D.coupledPath).IccExtend D.horizon_nonneg t = C.path t) ∧
      ∀ ℓ < C.blocks,
        (∀ t ∈ Icc (C.time ℓ) (C.time (ℓ + 1)),
          (physicalPathValue D.coupledPath).IccExtend D.horizon_nonneg t =
            seriesPath (C.coeff ℓ) (C.centre ℓ) (t - C.time ℓ)) ∧
        seriesCoeff (C.coeff ℓ) (C.centre ℓ) 0 = C.centre ℓ ∧
        (∀ m l, seriesCoeff (C.coeff ℓ) (C.centre ℓ) (m + 1) l = ((m : ℝ) + 1)⁻¹ *
          ∑ j ∈ range (m + 1), ∑ e ∈ lowIndices (m - j), C.coeff ℓ j e l *
            (∏ h, truncPoly (fun p ↦ seriesCoeff (C.coeff ℓ) (C.centre ℓ) p h) m ^ e h).coeff (m - j)) ∧
        (∀ m, 1 ≤ m → ‖seriesCoeff (C.coeff ℓ) (C.centre ℓ) m‖ ≤
          2 * C.R ℓ * C.K ℓ / (2 * C.R ℓ) ^ m) ∧
        (∀ w : ℝ, |w| < 2 * C.R ℓ → HasSum (fun m ↦ w ^ m • seriesCoeff (C.coeff ℓ) (C.centre ℓ) m)
          (seriesPath (C.coeff ℓ) (C.centre ℓ) w)) ∧
        (∀ w : ℝ, |w| < 2 * C.R ℓ →
          ‖seriesPath (C.coeff ℓ) (C.centre ℓ) w - C.centre ℓ‖ ≤ |w| * C.K ℓ) ∧
        (∀ w : ℝ, |w| < 2 * C.R ℓ → ∀ m, ‖seriesPath (C.coeff ℓ) (C.centre ℓ) w -
            ∑ k ∈ range (m + 1), w ^ k • seriesCoeff (C.coeff ℓ) (C.centre ℓ) k‖ ≤
          2 * C.R ℓ * C.K ℓ * (|w| / (2 * C.R ℓ)) ^ (m + 1) / (1 - |w| / (2 * C.R ℓ))) ∧
        (∀ w : ℝ, |w| < 2 * C.R ℓ → HasDerivAt (seriesPath (C.coeff ℓ) (C.centre ℓ))
          (realField (C.coeff ℓ) (C.centre ℓ) w (seriesPath (C.coeff ℓ) (C.centre ℓ) w)) w)) ∧
    (∀ {H : ℝ} (D : PhysicalCouplingData H N n T Λ) (Rd : PhysicalNativeReads N n T)
      (C : CornerData N n T Λ) (lo hi : ℝ) (i : Fin N) (ts Ht : ℝ),
      D.driver = 0 → lo < hi → (∀ α ∈ Icc lo hi, AnalyticCorner (cohortMember D Rd α) C) →
      0 ≤ ts → 0 ≤ Ht → ts + Ht ≤ H →
      (∀ t ∈ Icc ts (ts + Ht), mindActivity (C.path t) i ≤
        normalizedTarget D.data.activity.σ D.data.activity.g
          (assembledInputs D.data (D.world.input (C.clocks D.pause D.pause_pos false).val t)
            (historyPulse (D.pause true) (C.clocks D.pause D.pause_pos true).val t) (C.path t)) i) →
      (∀ α ∈ Icc lo hi, (cohortMember D Rd α).coupledHistory = C.clocks D.pause D.pause_pos ∧
        ∀ t ∈ Icc 0 H, (physicalPathValue (cohortMember D Rd α).coupledPath).IccExtend
          D.horizon_nonneg t = C.path t) ∧
      MonotoneOn (fun t ↦ mindActivity (C.path t) i) (Icc ts (ts + Ht)) ∧
      (∀ α ∈ Icc lo hi, (∃ t ∈ Icc ts (ts + Ht), α ≤ mindActivity
          ((physicalPathValue (cohortMember D Rd α).coupledPath).IccExtend D.horizon_nonneg t) i) ↔
        α ≤ mindActivity (C.path (ts + Ht)) i) ∧
      volume.real {α | α ∈ Icc lo hi ∧ ∃ t ∈ Icc ts (ts + Ht), α ≤ mindActivity
          ((physicalPathValue (cohortMember D Rd α).coupledPath).IccExtend D.horizon_nonneg t) i} /
          (hi - lo) =
        max 0 (min 1 ((mindActivity (C.path (ts + Ht)) i - lo) / (hi - lo)))) ∧
    (∀ t, size t = 1 + ((children t).map size).sum) ∧
    (∀ t, treeFactorial t = size t * ((children t).map treeFactorial).prod) ∧
    (∀ t, symmetryFactor t = (∏ u ∈ (children t).toFinset, ((children t).count u)!) *
      ((children t).map symmetryFactor).prod) ∧
    (∀ m t, t ∈ treesOfSize m ↔ 0 < t ∧ size t = m) ∧
    (∀ l : List ℕ, (∀ c ∈ l, 0 < c) → (children (graft l)).Perm l) ∧
    (∀ t, 0 < t → graft (children t) = t) ∧
    (∀ {H : ℝ} (D : PhysicalCouplingData H N n T Λ) (C : CornerData N n T Λ), AnalyticCorner D C →
      ∀ q < C.blocks,
        elemDiff (C.coeff q) (C.centre q) 1 = augField (C.coeff q) (C.centre q) (augStart (C.centre q)) ∧
        (∀ t, elemDiff (C.coeff q) (C.centre q) t =
          iteratedFDeriv ℝ (children t).length (augField (C.coeff q) (C.centre q))
            (augStart (C.centre q)) fun i ↦
              elemDiff (C.coeff q) (C.centre q) (tuple (children t).length (children t) i)) ∧
        ∀ m, 1 ≤ m → ∀ l, seriesCoeff (C.coeff q) (C.centre q) m l =
          ∑ t ∈ treesOfSize m, elemDiff (C.coeff q) (C.centre q) t (Sum.inl l) /
            ((symmetryFactor t : ℝ) * (treeFactorial t : ℝ))) := by
  refine ⟨result_12_29_9_L726.1, result_12_29_9_L726.2, size_eq, treeFactorial_eq, symmetryFactor_eq,
    fun m t ↦ mem_treesOfSize, fun l hl ↦ children_graft hl, fun t ht ↦ graft_children ht,
    fun D C hC q hq ↦ ⟨elemDiff_leaf _ _, elemDiff_eq _ _, fun m hm l ↦ ?_⟩⟩
  have h := congrFun (tree_coefficients (hC.certificate q hq) m hm) (Sum.inl l)
  rw [Finset.sum_apply] at h
  simp only [augCoeffs, Sum.elim_inl] at h
  rw [← h]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [treeTerm, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
  rw [div_eq_inv_mul]

end
end MindFormal.A732TreeCoefficients
