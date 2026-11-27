import MindFormal.Example.PageBankBounds
import MindFormal.Equations.TargetLipschitz
set_option linter.style.header false

/-! PG1.7: coefficient bounds for every member of the existing page family.
They are evaluated at the full state, with every focus and value path retained. -/
namespace MindFormal.PageFamily
noncomputable section

/-- PG1.9's deterministic lower allowance for n coheld demonstrations. -/
def roleDemoLower {N : ℕ} (P : Parameters N) (n : ℕ) (U Te d : ℝ) : ℝ :=
  n*P.m*((1-P.β)*U+P.β*Te)*Te*(d-(1-Real.exp (-P.rate*d))/P.rate)
open Set
open scoped BigOperators

variable {N : ℕ}

/-- PG1.7's raw-input perturbation allowance, including the bounded return. -/
def roleRawError (P : Parameters N) (X K : ℝ) : ℝ := N * K * X + P.a * X + 4 * P.a

/-- PG1.7's target allowance d_x, with the entry's exact factor (N+1)/σ. -/
def roleTargetError (P : Parameters N) (X K : ℝ) : ℝ :=
  (N + 1) / P.activity.σ * roleRawError P X K

/-- PG1.7's L_W retains both full-row prediction and binding losses. -/
def roleLoss (P : Parameters N) (X : ℝ) : ℝ := (1-P.β) * N * X^2 + P.β * X

/-- PG1.7's integrated activity and trace allowance on a prefix. -/
def roleActivityError (P : Parameters N) (X K V b t : ℝ) : ℝ :=
  V / P.activity.ν + t * (roleTargetError P X K + 4*b)

/-- PG1.7's learned-link allowance, with precisely the printed constants. -/
def roleLinkError (P : Parameters N) (U X K V bx bw t : ℝ) : ℝ :=
  2*P.m * (((1-P.β)*U + 2*P.β*X) * roleActivityError P X K V bx t +
    4*(1-P.β)*X*P.a*t + roleLoss P X*K*t) + bw

/-- PG1.7's comparison-dose upper bound before the error allowance. -/
def roleDoseBound (P : Parameters N) (U X t : ℝ) : ℝ :=
  2*P.m*X*((1-P.β)*U + P.β*X)*t

/-- PG1.7: rectification and the full normalized pool give the stated target
error for every page family member, from primitive state caps and received return.
No actual activity discrepancy or relation enclosure is assumed here. -/
theorem role_target_bound (P : Parameters N) (z : MindState (Fin N) 2 Unit Unit)
    (u u₀ q : Fin N → ℝ) {W X : ℝ} (hz : PhysicalMindState z)
    (hx : ∀ i, mindActivity z i ≤ X) (hr : ∀ i, mindTrace z i () ≤ X)
    (hW : ∀ i j, |mindRelation z i j| ≤ W) (hu : 0 ≤ u) (hu₀ : 0 ≤ u₀)
    (hret : ∀ i, |u i - u₀ i| ≤ P.a) (hq : ∀ i, q i ∈ ({0,1} : Set ℝ))
    (i : Fin N) :
    |normalizedTarget P.activity.σ P.activity.g
        (assembledInputs (canonicalPresenceData (mind P).drift) u q z) i -
      normalizedTarget P.activity.σ P.activity.g u₀ i| ≤ roleTargetError P X W := by
  let d := canonicalPresenceData (mind P).drift
  let J := assembledInputs d u q z
  have hp (j : Fin N) : |J j - u₀ j| ≤ roleRawError P X W := by
    exact (input_perturbation P z u u₀ q hz hx hr hW hu hu₀ hret hq j).trans_eq
      (by dsimp [roleRawError]; ring)
  have hraw : 0 ≤ roleRawError P X W := (abs_nonneg _).trans (hp i)
  have hl := normalizedTarget_lipschitz (g := P.activity.g) P.activity.σ_pos J u₀
    (fun j ↦ le_max_right _ _) hu₀ i
  have hs : (∑ j, |J j - u₀ j|) ≤ N * roleRawError P X W := by
    simpa using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦ hp j)
  have hσ := P.activity.σ_pos
  refine hl.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_)
  dsimp [roleTargetError]
  calc
    _ = (N / P.activity.σ) * roleRawError P X W := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) hσ.le) hraw

/-- PG1.7: the writer difference is split before integration. Here e is the
actual drive, r and x the actual trace/activity, rbar and X₀ the display's
comparison values, pred the complete incoming prediction, and w the actual link.
All bounds are local coefficient bounds, later discharged on each stopped prefix. -/
theorem role_writer_error {β m U X K a r rbar x X₀ e u₀ pred w M : ℝ}
    (hb : 0 ≤ β) (hb1 : β ≤ 1) (hm : 0 ≤ m) (hX : 0 ≤ X)
    (hM : |M| ≤ 2 * m)
    (hr : |r| ≤ X) (hx : |x| ≤ X) (hX₀ : |X₀| ≤ X)
    (hu : |u₀| ≤ U) (he : |e - u₀| ≤ 4 * a)
    (hp : |pred| ≤ N * K * X) (hw : |w| ≤ K) :
    |((1-β)*r*(e-pred) + β*x*(r-w))*M - M*rbar*((1-β)*u₀+β*X₀)| ≤
      2*m * (((1-β)*U+β*X)*|r-rbar| + β*X*|x-X₀| +
        4*(1-β)*X*a + ((1-β)*N*X^2+β*X)*K) := by
  have hb0 : 0 ≤ 1-β := sub_nonneg.mpr hb1
  have h₁ : |r*(e-u₀)+(r-rbar)*u₀-r*pred| ≤
      X*(4*a)+|r-rbar| *U+X*(N*K*X) := by
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    simp only [abs_mul]
    gcongr
  have h₂ : |r*(x-X₀)+(r-rbar)*X₀-x*w| ≤
      X*|x-X₀|+|r-rbar| *X+X*K := by
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    simp only [abs_mul]
    gcongr
  have heq : ((1-β)*r*(e-pred) + β*x*(r-w))*M - M*rbar*((1-β)*u₀+β*X₀) =
      M*((1-β)*(r*(e-u₀)+(r-rbar)*u₀-r*pred) +
        β*(r*(x-X₀)+(r-rbar)*X₀-x*w)) := by ring
  rw [heq, abs_mul]
  have hsum : |(1-β)*(r*(e-u₀)+(r-rbar)*u₀-r*pred) +
        β*(r*(x-X₀)+(r-rbar)*X₀-x*w)| ≤
      (1-β)*(X*(4*a)+|r-rbar| * U+X*(N*K*X)) +
        β*(X*|x-X₀|+|r-rbar| * X+X*K) := by
    apply (abs_add_le _ _).trans
    simp only [abs_mul, abs_of_nonneg hb0, abs_of_nonneg hb]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ hb0) (mul_le_mul_of_nonneg_left h₂ hb)
  apply (mul_le_mul hM hsum (abs_nonneg _) (by positivity)).trans_eq
  ring

/-- All PG1.7 budgets are nonnegative for the entry's nonnegative data. -/
theorem role_budgets_nonneg (P : Parameters N) {U X Kw V bx bw t : ℝ}
    (hU : 0 ≤ U) (hX : 0 ≤ X) (hKw : 0 ≤ Kw) (hV : 0 ≤ V)
    (hbx : 0 ≤ bx) (hbw : 0 ≤ bw) (ht : 0 ≤ t) :
    0 ≤ roleTargetError P X Kw ∧ 0 ≤ roleActivityError P X Kw V bx t ∧
      0 ≤ roleLinkError P U X Kw V bx bw t ∧ 0 ≤ roleDoseBound P U X t := by
  have hb := P.β_pos.le
  have hb1 : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  have ha := P.a_pos.le
  have hm := P.m_pos.le
  have hν := P.activity.ν_pos
  have hσ := P.activity.σ_pos
  have hd : 0 ≤ roleTargetError P X Kw := by unfold roleTargetError roleRawError; positivity
  have hx : 0 ≤ roleActivityError P X Kw V bx t := by unfold roleActivityError; positivity
  refine ⟨hd, hx, ?_, ?_⟩
  · unfold roleLinkError roleLoss
    positivity
  · unfold roleDoseBound
    positivity

/-- Prefix budgets follow from the terminal one: only time and the finite
jump variation change. No prefix inequality is an extra certificate premise. -/
theorem role_budgets_mono (P : Parameters N) {U X Kw V V' bx bw s t : ℝ}
    (hU : 0 ≤ U) (hX : 0 ≤ X) (hKw : 0 ≤ Kw) (hbx : 0 ≤ bx)
    (hV : V ≤ V') (hst : s ≤ t) :
    roleActivityError P X Kw V bx s ≤ roleActivityError P X Kw V' bx t ∧
    roleLinkError P U X Kw V bx bw s ≤ roleLinkError P U X Kw V' bx bw t ∧
    roleDoseBound P U X s ≤ roleDoseBound P U X t := by
  have hb := P.β_pos.le
  have hb1 : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  have ha := P.a_pos.le
  have hm := P.m_pos.le
  have hν := P.activity.ν_pos
  have hσ := P.activity.σ_pos
  have hd : 0 ≤ roleTargetError P X Kw := by unfold roleTargetError roleRawError; positivity
  have hx : roleActivityError P X Kw V bx s ≤ roleActivityError P X Kw V' bx t := by
    unfold roleActivityError
    gcongr
  refine ⟨hx, ?_, ?_⟩
  · unfold roleLinkError
    have hl : 0 ≤ roleLoss P X := by unfold roleLoss; positivity
    gcongr
  · unfold roleDoseBound
    gcongr

/-- PG1.10's complete structural drift cap during an instruction or copy. -/
def roleQueryRate (P : Parameters N) (X Q : ℝ) : ℝ :=
  2*P.m*(X*((1-P.β)*(P.activity.σ+4*P.a)+P.β*X)+roleLoss P X*Q)

/-- PG1.10's J_Q, including the restarted relation innovation. -/
def roleQueryChange (P : Parameters N) (X Q h bw : ℝ) : ℝ :=
  roleQueryRate P X Q*h+bw

/-- PG1.10 retains both writers, all competitors, pulse, residue and values.
The primitive input cap includes a direct presentation and the bounded return. -/
theorem role_query_drift_bound (P : Parameters N) (hsat : P.saturated = false)
    (z : MindState (Fin N) 2 Unit Unit) (u q : Fin N → ℝ) {X Q : ℝ}
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ X)
    (hr : ∀ i, mindTrace z i () ≤ X) (hW : ∀ i j, |mindRelation z i j| ≤ Q)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ P.activity.σ + P.a)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) (i j : Fin N) :
    |assembledDrift (canonicalPresenceData (mind P).drift) u q z (.inl (i,j))| ≤
      roleQueryRate P X Q := by
  have hp (j : Fin N) : |(mind P).drift.presence (mindTrace z j)| ≤ X := by
    change |presence P.saturated (mindTrace z j)| ≤ X
    simp only [presence, hsat, Bool.false_eq_true, ↓reduceIte, abs_of_nonneg (hz.2 j ())]
    exact hr j
  have hh := relation_drift_bound P z u q hz hx hp hW hu hq i j
  exact hh.trans_eq (by unfold roleQueryRate roleLoss; ring)

theorem roleQueryRate_nonneg (P : Parameters N) {X Q : ℝ} (hX : 0 ≤ X) (hQ : 0 ≤ Q) :
    0 ≤ roleQueryRate P X Q := by
  have hm := P.m_pos.le
  have ha := P.a_pos.le
  have hσ := P.activity.σ_pos.le
  have hb := P.β_pos.le
  have hb1 : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  unfold roleQueryRate roleLoss
  positivity

end
end MindFormal.PageFamily
