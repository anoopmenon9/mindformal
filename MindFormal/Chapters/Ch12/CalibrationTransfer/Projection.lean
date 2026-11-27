import MindFormal.Tools.CalibrationTransfer.Projection
import MindFormal.Chapters.Ch12.CalibrationScale.Comparison
set_option linter.style.header false

namespace MindFormal.CalibrationTransfer
noncomputable section
open CalibrationScale
open scoped BigOperators

/-- A labelled constant reflected activity comparison. The two nonnegative
normal rates are actual signed terms in its equilibrium equation. -/
structure SettledFaces {C : Type*} (ν : ℝ) (L U T x kL kU : C → ℝ) : Prop where
  rate : 0 < ν
  width : ∀ i, L i < U i
  lower : ∀ i, L i ≤ x i
  upper : ∀ i, x i ≤ U i
  lower_rate : ∀ i, 0 ≤ kL i
  upper_rate : ∀ i, 0 ≤ kU i
  lower_normal : ∀ i, kL i * (x i - L i) = 0
  upper_normal : ∀ i, kU i * (U i - x i) = 0
  balance : ∀ i, ν * (T i - x i) + kL i - kU i = 0

theorem SettledFaces.projected {C : Type*} {ν : ℝ} {L U T x kL kU : C → ℝ}
    (F : SettledFaces ν L U T x kL kU) (i : C) :
    x i = project (L i) (U i) (T i) :=
  normal_project F.rate (F.lower i) (F.upper i) (F.lower_rate i) (F.upper_rate i)
    (F.lower_normal i) (F.upper_normal i) (F.balance i)

/-- Both the projection branches and the unprojected zero-push sector are
part of one statement. Every unreported support remains in the full pool. -/
structure ProjectedConclusions {A B : Type*} [Fintype A] [Fintype B]
    (χ g σ : ℝ) (p : A → ℝ) (Z x L U : A ⊕ B → ℝ) : Prop where
  full_pool : pool σ Z = pool (σ + ∑ b, Z (.inr b)) (fun a ↦ Z (.inl a))
  actual_error : ∀ i (q : ℝ), x i / χ - q =
    project (L i) (U i) (normalizedTarget σ g Z i) / χ - q
  face_calibration : ∀ i (q : ℝ), x i / χ = q ↔
    (χ * q = L i ∧ normalizedTarget σ g Z i ≤ L i) ∨
    (L i < χ * q ∧ χ * q < U i ∧ normalizedTarget σ g Z i = χ * q) ∨
    (χ * q = U i ∧ U i ≤ normalizedTarget σ g Z i)
  benchmark : ∀ (_hcap : χ + (Fintype.card A : ℝ) * g < 1), ∀ a,
    x (.inl a) / χ - p a =
      project (L (.inl a)) (U (.inl a))
        (max (χ * p a + residualNumerator χ g (σ + ∑ b, Z (.inr b)) p
          (fun a ↦ Z (.inl a)) a /
          (benchmarkPool (A := A) χ g (σ + ∑ b, Z (.inr b)) +
            ∑ j, supportDelta χ g (σ + ∑ b, Z (.inr b)) p
              (fun a ↦ Z (.inl a)) j)) 0) / χ - p a
  unprojected : (∀ i, x i = normalizedTarget σ g Z i) →
    χ + (Fintype.card A : ℝ) * g < 1 → CompleteSettledConclusions χ g σ p Z x
  unavailable_benchmark : 1 ≤ χ + (Fintype.card A : ℝ) * g → ∀ i (q : ℝ),
    x i / χ - q = project (L i) (U i) (normalizedTarget σ g Z i) / χ - q
  recurrent : ∀ (D R D' R' x₀ x₁ : A ⊕ B → ℝ)
      (W W' : (A ⊕ B) → (A ⊕ B) → ℝ) i,
    rawInput D' R' W' x₁ i - rawInput D R W x₀ i = D' i - D i + (R' i - R i) +
      ∑ j, ((W' i j - W i j) * x₀ j + W i j * (x₁ j - x₀ j) +
        (W' i j - W i j) * (x₁ j - x₀ j))
  transformed_pool : ∀ (σ' : ℝ) (ψ : ℝ → ℝ)
      (D R D' R' x₀ x₁ : A ⊕ B → ℝ) (W W' : (A ⊕ B) → (A ⊕ B) → ℝ),
    pool σ' (fun i ↦ ψ (rawInput D' R' W' x₁ i)) -
      pool σ (fun i ↦ ψ (rawInput D R W x₀ i)) =
      σ' - σ + ∑ i, (ψ (rawInput D' R' W' x₁ i) - ψ (rawInput D R W x₀ i))

theorem projected_conclusions {A B : Type*} [Fintype A] [Fintype B]
    {χ g σ ν : ℝ} (hχ : 0 < χ) (hg : 0 ≤ g) (p : A → ℝ)
    (Z x L U kL kU : A ⊕ B → ℝ) (hp : ∑ a, p a = 1)
    (hpos : ∀ a, 0 < p a) (hZ : ∀ i, 0 ≤ Z i)
    (hload : 0 < σ + ∑ b, Z (.inr b))
    (F : SettledFaces ν L U (normalizedTarget σ g Z) x kL kU) :
    ProjectedConclusions χ g σ p Z x L U := by
  have hpool := complete_pool_split σ Z
  have herr (i : A ⊕ B) (q : ℝ) : x i / χ - q =
      project (L i) (U i) (normalizedTarget σ g Z i) / χ - q := by rw [F.projected i]
  refine ⟨hpool, herr, ?_, ?_, ?_, fun _ ↦ herr,
    recurrent_input_change, fun σ' ψ D R D' R' x₀ x₁ W W' ↦
      transformed_pool_change σ σ' ψ D R D' R' x₀ x₁ W W'⟩
  · intro i q
    rw [F.projected i]
    exact project_calibration (F.width i) hχ
  · intro hcap a
    have hP := pool_pos (σ + ∑ b, Z (.inr b)) (fun a ↦ Z (.inl a))
      hload (fun a ↦ hZ (.inl a))
    have ht := clipped_residual χ g (σ + ∑ b, Z (.inr b)) p
      (fun a ↦ Z (.inl a)) hp hcap hP.ne' a
    have ht' : normalizedTarget σ g Z (.inl a) =
        max (χ * p a + residualNumerator χ g (σ + ∑ b, Z (.inr b)) p
          (fun a ↦ Z (.inl a)) a /
          (benchmarkPool (A := A) χ g (σ + ∑ b, Z (.inr b)) +
            ∑ j, supportDelta χ g (σ + ∑ b, Z (.inr b)) p
              (fun a ↦ Z (.inl a)) j)) 0 := by
      have hn : normalizedTarget σ g Z (.inl a) =
          normalizedTarget (σ + ∑ b, Z (.inr b)) g (fun a ↦ Z (.inl a)) a := by
        simp only [normalizedTarget, hpool]
      rw [hn]
      exact (div_left_inj' hχ.ne').mp (by linarith only [ht])
    rw [herr, ht']
  · intro hs hc
    exact complete_settled_conclusions hχ hg p Z x hp hpos hZ hload hc hs

/-- The zero deterministic normal-push sector yields x=T as a theorem,
not an extra conclusion-shaped input to the reflected comparison. -/
theorem zero_push_target {C : Type*} {ν : ℝ} {L U T x kL kU : C → ℝ}
    (F : SettledFaces ν L U T x kL kU)
    (hL : ∀ i, kL i = 0) (hU : ∀ i, kU i = 0) : ∀ i, x i = T i := by
  intro i
  have hb := F.balance i
  rw [hL, hU] at hb
  nlinarith [F.rate]


/-- A declared half-line uses the same lower normal balance and has no
upper regulator. It is a separate compatible branch of the same source. -/
structure HalflineFaces {C : Type*} (ν : ℝ) (L T x kL : C → ℝ) : Prop where
  rate : 0 < ν
  lower : ∀ i, L i ≤ x i
  lower_rate : ∀ i, 0 ≤ kL i
  lower_normal : ∀ i, kL i * (x i - L i) = 0
  balance : ∀ i, ν * (T i - x i) + kL i = 0

theorem HalflineFaces.projected {C : Type*} {ν : ℝ} {L T x kL : C → ℝ}
    (F : HalflineFaces ν L T x kL) (i : C) : x i = max (L i) (T i) :=
  normal_project_halfline F.rate (F.lower i) (F.lower_rate i)
    (F.lower_normal i) (F.balance i)

/-- U12c's actual-target branch includes every scale, even where the
positive-atom benchmark does not exist. The full pool and every threshold
stay inside the clipped target. -/
theorem halfline_error {C : Type*} [Fintype C] {ν χ g σ : ℝ}
    (Z x L kL : C → ℝ)
    (F : HalflineFaces ν L (normalizedTarget σ g Z) x kL) (p : C → ℝ) :
    ∀ i, x i / χ - p i = max (L i) (normalizedTarget σ g Z i) / χ - p i := by
  intro i
  rw [F.projected i]

theorem halfline_calibration {L T χ p : ℝ} (hχ : 0 < χ) :
    max L T / χ = p ↔
      (χ * p = L ∧ T ≤ L) ∨ (L < χ * p ∧ T = χ * p) := by
  rw [div_eq_iff hχ.ne', mul_comm p χ]
  rcases le_total T L with hT | hT
  · rw [max_eq_left hT]
    constructor
    · intro h; exact Or.inl ⟨h.symm, hT⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith
  · rw [max_eq_right hT]
    constructor
    · intro h
      rcases hT.eq_or_lt with he | hi
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, h⟩
    · rintro (⟨h, ht⟩ | ⟨_, h⟩) <;> linarith

end
end MindFormal.CalibrationTransfer
