import MindFormal.Run.A881AcquiredRoutes.PostSeed
set_option linter.style.header false

/-! R5's scalar certificate is calibrated against the calculated seed
state. Endpoint, native cap and original-noise estimates construct the
query budget; an acquired bank or an actual successful read is not a field. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set MeasureTheory AccessibleOutcome CountableContinuationRepair
open scoped NNReal

variable {N n : ℕ} {T : Type*} [Fintype T]

structure ReadCertificate (F : FormationPlan N n T)
    (reference : MindState (Fin N) n T Unit) (ε : ℝ)
    (G : Fin N → Fin N → ℝ) (H : ℝ≥0) where
  X : ℝ
  E : ℝ
  K : ℝ
  εW : ℝ
  bx : ℝ
  bW : ℝ
  E₀ : ℝ
  activity_nonnegative : 0 ≤ X
  drive_nonnegative : 0 ≤ E
  relation_nonnegative : 0 ≤ K
  entry_nonnegative : 0 ≤ E₀
  activity_noise_positive : 0 < bx
  relation_noise_positive : 0 < bW
  entering_bank : ∀ i j, |mindRelation reference i j - G i j| + ε ≤ εW
  entering_trace : ∀ i, mindTrace reference i () + ε ≤ X
  relation_cap : ∀ i j, |G i j| + queryBankError F H X E K εW bW < K
  activity_cap : ∀ i,
    max (mindActivity reference i + ε) (1 - F.activity.g) + 4 * bx < X
  contraction : (N + 1) * rowSumNorm G / F.activity.σ < 1

namespace ReadCertificate
variable {F : FormationPlan N n T} {reference : MindState (Fin N) n T Unit}
  {ε : ℝ} {G : Fin N → Fin N → ℝ} {H : ℝ≥0}

def L (_B : ReadCertificate F reference ε G H) : ℝ :=
  (N + 1) * rowSumNorm G / F.activity.σ
def dW (B : ReadCertificate F reference ε G H) : ℝ :=
  queryBankError F H B.X B.E B.K B.εW B.bW
def dT (B : ReadCertificate F reference ε G H) : ℝ :=
  (N + 1) * N * B.X * B.dW / F.activity.σ
def allowance (B : ReadCertificate F reference ε G H) : ℝ :=
  B.E₀ + (B.dT + 4 * B.bx) / (1 - B.L)

def budget (B : ReadCertificate F reference ε G H) (P : SharpPath N n T Unit)
    (hd : P.data = F.data) (hentry : ∀ c, |P.state 0 c - reference c| ≤ ε)
    (hdrive : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, |P.input t i + F.d * P.pulse t i| ≤ B.E)
    (hx : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, |P.driver t.toNNReal (.inr (.inl i))| ≤ B.bx)
    (hW : ∀ t ∈ Icc (0 : ℝ) H, ∀ i j, |P.driver t.toNNReal (.inl (i, j))| ≤ B.bW) :
    QueryBudget F P G where
  H := H
  X := B.X
  E := B.E
  K := B.K
  εW := B.εW
  bx := B.bx
  bW := B.bW
  E₀ := B.E₀
  horizon_nonnegative := H.coe_nonneg
  activity_nonnegative := B.activity_nonnegative
  drive_nonnegative := B.drive_nonnegative
  relation_nonnegative := B.relation_nonnegative
  entry_nonnegative := B.entry_nonnegative
  activity_noise_nonnegative := B.activity_noise_positive.le
  coefficients := hd
  entering_bank := by
    intro i j
    exact (abs_sub_le (mindRelation (P.state 0) i j) (mindRelation reference i j) (G i j)).trans
      ((add_le_add (hentry (.inl (i, j))) le_rfl).trans
        (by simpa only [add_comm] using B.entering_bank i j))
  entering_trace := by
    intro i
    have he := (abs_le.mp (hentry (.inr (.inr (.inr (i, ())))))).2
    change mindTrace (P.state 0) i () - mindTrace reference i () ≤ ε at he
    linarith [B.entering_trace i]
  drive_bound := hdrive
  activity_noise := hx
  relation_noise := hW
  relation_cap := B.relation_cap
  activity_cap := by
    intro i
    have he := (abs_le.mp (hentry (.inr (.inl i)))).2
    change mindActivity (P.state 0) i - mindActivity reference i ≤ ε at he
    have hg : P.data.activity.g = F.activity.g := by rw [hd]; rfl
    rw [hg]
    exact (add_le_add (max_le_max_right _ (by linarith :
      mindActivity (P.state 0) i ≤ mindActivity reference i + ε)) le_rfl).trans_lt
        (B.activity_cap i)
  contraction := B.contraction

theorem tracking (B : ReadCertificate F reference ε G H) (P : SharpPath N n T Unit)
    (hd : P.data = F.data) (hentry : ∀ c, |P.state 0 c - reference c| ≤ ε)
    (hdrive : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, |P.input t i + F.d * P.pulse t i| ≤ B.E)
    (hx : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, |P.driver t.toNNReal (.inr (.inl i))| ≤ B.bx)
    (hW : ∀ t ∈ Icc (0 : ℝ) H, ∀ i j, |P.driver t.toNNReal (.inl (i, j))| ≤ B.bW)
    (R : FrozenQuery F.activity G H)
    (hcalendar : ∀ t ∈ Icc (0 : ℝ) H, R.e t = fun i => P.input t i + F.d * P.pulse t i)
    (hR : ∀ i, |mindActivity reference i - R.y 0 i| + ε ≤ B.E₀) :
    ∀ t ∈ Icc (0 : ℝ) H, ∀ i, |mindActivity (P.state t) i - R.y t i| ≤ B.allowance := by
  have he : ∀ i, |mindActivity (P.state 0) i - R.y 0 i| ≤ B.E₀ :=
    fun i => (abs_sub_le (mindActivity (P.state 0) i) (mindActivity reference i) (R.y 0 i)).trans
      ((add_le_add (hentry (.inr (.inl i))) le_rfl).trans
        (by simpa only [add_comm] using hR i))
  exact native_query_tracking F P G (B.budget P hd hentry hdrive hx hW) R hcalendar he

end ReadCertificate
end
end MindFormal.A881AcquiredRoutes
