import MindFormal.Example.PageReductions.QueryCoefficient
set_option linter.style.header false

/-! The original R3 scalar drift bill, from both relation writers. -/
namespace MindFormal.PageReductions.Preparation
noncomputable section
open Set
open scoped BigOperators
variable {N : ℕ}

def freshCeiling (P : Flat.Parameters N) (K X bx : ℝ) : ℝ :=
  (N+1)*N*K*X/P.activity.σ+4*bx

def driftPrice (P : Flat.Parameters N) (d K X : ℝ) : ℝ :=
  P.gain*((1-P.β)*d*N*K*X+P.β*d*(d+K))

/-- Fresh rows still predict from every old coordinate. Only their own
absent input and the quiet focus hold remove direct forcing. -/
theorem fresh_drift (P : Flat.Parameters N) (hsat : P.saturated = false)
    (z : MindState (Fin N) 1 Unit Unit) (u : Fin N → ℝ) {X K d : ℝ}
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ X)
    (hW : ∀ i j, |mindRelation z i j| ≤ K) (i j : Fin N)
    (hui : u i = 0) (hxi : mindActivity z i ≤ d) (hrj : mindTrace z j () ≤ d) :
    |assembledDrift (canonicalPresenceData (Flat.mind P).drift) u 0 z (.inl (i,j))| ≤
      driftPrice P d K X := by
  have hβ := P.β_pos.le
  have hε : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  have hd : 0 ≤ d := (hz.1 i).trans hxi
  have hK : 0 ≤ K := (abs_nonneg _).trans (hW i j)
  have hpred := Flat.prediction_bound z
    (fun k ↦ by rw [abs_of_nonneg (hz.1 k)]; exact hx k) i (hW i)
  have hp : |(1-P.β)*mindTrace z j ()*(-∑ l, mindRelation z i l*mindActivity z l)| ≤
      (1-P.β)*d*(N*K*X) := by
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hε,abs_of_nonneg (hz.2 j ())]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hrj hε) hpred (abs_nonneg _)
      (mul_nonneg hε hd)
  have hb : |P.β*mindActivity z i*(mindTrace z j ()-mindRelation z i j)| ≤
      P.β*d*(d+K) := by
    rw [abs_mul,abs_mul,abs_of_nonneg hβ,abs_of_nonneg (hz.1 i)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hxi hβ)
      ((abs_sub _ _).trans (add_le_add
        (by rw [abs_of_nonneg (hz.2 j ())]; exact hrj) (hW i j)))
      (abs_nonneg _) (mul_nonneg hβ hd)
  change |((1-P.β)*(Flat.mind P).drift.presence (mindTrace z j)*
    (u i+P.focus*0-∑ l, mindRelation z i l*mindActivity z l)+
    P.β*mindActivity z i*((Flat.mind P).drift.presence (mindTrace z j)-
      mindRelation z i j))*P.gain| ≤ _
  simp only [Flat.mind,hsat,hui,mul_zero,add_zero,zero_sub]
  rw [abs_mul,abs_of_pos P.gain_pos]
  apply (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hp hb))
    P.gain_pos.le).trans_eq
  unfold driftPrice
  ring

end
end MindFormal.PageReductions.Preparation
