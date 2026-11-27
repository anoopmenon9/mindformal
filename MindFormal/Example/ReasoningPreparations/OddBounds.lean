import MindFormal.Example.TaskPreparations.Native
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.ReasoningPreparations
noncomputable section
open Set MindFormal.TaskPreparations
open scoped BigOperators NNReal

/-! Complete coefficient estimates for the fifteen-content odd-number bank.
The older ten-content bound does not cover this bank. -/
theorem odd_prediction_bound {N : ℕ} (hN : N ≤ 15)
    (s : MindState (Fin N) 2 Unit Unit)
    (hx : ∀ i, |mindActivity s i| ≤ 2)
    (hW : ∀ i j, |mindRelation s i j| ≤ 100) (i : Fin N) :
    |∑ j, mindRelation s i j * mindActivity s j| ≤ 3000 := by
  have h := sum_bound (fun j ↦ mindRelation s i j * mindActivity s j)
    (fun j ↦ by rw [abs_mul]; exact mul_le_mul (hW i j) (hx j) (abs_nonneg _) (by norm_num))
  have hn : (N : ℝ) ≤ 15 := by exact_mod_cast hN
  nlinarith

/-- The full two-kind residual at unit presence and horizon. -/
theorem odd_residual_bound {N : ℕ} (hN : N ≤ 15)
    (d : MindDriftData (Fin N) 2 Unit Unit)
    (s : MindState (Fin N) 2 Unit Unit) (u : Fin N → ℝ)
    (hp : ∀ i, d.presence (mindTrace s i) = mindTrace s i ())
    (hdp : ∀ i, d.presenceDerivative (mindTrace s i) () = 1)
    (hrate : d.rate () = tiny) (htau : d.τ () = 1)
    (hx : ∀ i, mindActivity s i ∈ Icc (0 : ℝ) 2)
    (hr : ∀ i, mindTrace s i () ∈ Icc (0 : ℝ) 2)
    (hv : ∀ i b, |mindValue s i b ()| ≤ 2)
    (hu : ∀ b, |d.reward u b| ≤ 2) (b : Fin 2) :
    |assembledResidual d u s () b| < 65 := by
  have htiny := tiny_pos
  have hdiff (i : Fin N) : |mindActivity s i - mindTrace s i ()| ≤ 2 :=
    abs_le.mpr ⟨by linarith [(hx i).1, (hr i).2],
      by linarith [(hx i).2, (hr i).1]⟩
  have hrate (i : Fin N) : |assembledPresenceRate d s i| ≤ 2 * tiny := by
    simp only [assembledPresenceRate, Fintype.sum_unique, hdp, hrate, one_mul, abs_mul,
      abs_of_pos tiny_pos]
    nlinarith [mul_le_mul_of_nonneg_left (hdiff i) tiny_pos.le]
  have hs := sum_bound
    (fun i ↦ (assembledPresenceRate d s i - d.presence (mindTrace s i) / d.τ ()) *
      mindValue s i b ())
    (A := (2*tiny+2)*2) (fun i ↦ by
      rw [abs_mul]
      apply mul_le_mul _ (hv i b) (abs_nonneg _) (by positivity)
      calc
        _ ≤ |assembledPresenceRate d s i| + |d.presence (mindTrace s i) / d.τ ()| :=
          abs_sub _ _
        _ ≤ 2*tiny+2 := by
          rw [hp, htau, div_one, abs_of_nonneg (hr i).1]
          exact add_le_add (hrate i) (hr i).2)
  have hn : (N : ℝ) ≤ 15 := by exact_mod_cast hN
  have he : |assembledResidual d u s () b| ≤ 2 + N*((2*tiny+2)*2) :=
    (abs_add_le _ _).trans (add_le_add (hu b) hs)
  have := mul_le_mul_of_nonneg_right hn (show 0 ≤ (2*tiny+2)*2 by positivity)
  nlinarith [tiny_lt_hundredth]

/-- Both structural writers together have the printed 7000 epsilon bound. -/
theorem odd_relation_bound {N : ℕ} (hN : N ≤ 15)
    (d : MindDriftData (Fin N) 2 Unit Unit)
    (s : MindState (Fin N) 2 Unit Unit) (u q : Fin N → ℝ)
    (hbeta : d.β = 1 / 2)
    (hp : ∀ i, |d.presence (mindTrace s i)| ≤ 2)
    (hx : ∀ i, |mindActivity s i| ≤ 2)
    (hW : ∀ i j, |mindRelation s i j| ≤ 100)
    (hdrive : ∀ i, |d.drive (u i) (q i) (mindValue s i)| ≤ 101)
    (hgain : |d.gain (fun a b ↦ |assembledResidual d u s a b|)| ≤ 2 * tiny)
    (i j : Fin N) :
    |assembledDrift d u q s (.inl (i,j))| < 7000*tiny := by
  change |(_ + _) * _| < _
  rw [abs_mul]
  have hpred := odd_prediction_bound hN s hx hW i
  have h1 : |(1-d.β)*d.presence (mindTrace s j)*
      (d.drive (u i) (q i) (mindValue s i) -
        ∑ l, mindRelation s i l*mindActivity s l)| ≤ 3101 := by
    rw [abs_mul, abs_mul, hbeta]
    norm_num only [show (1-(1/2:ℝ)) = 1/2 by norm_num, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    have ha := mul_le_mul_of_nonneg_left (hp j) (by norm_num : (0:ℝ) ≤ 1/2)
    have hb := (abs_sub _ _).trans (add_le_add (hdrive i) hpred)
    nlinarith [mul_le_mul ha hb (abs_nonneg _) (by norm_num : (0:ℝ) ≤ (1/2)*2)]
  have h2 : |d.β*mindActivity s i*(d.presence (mindTrace s j)-mindRelation s i j)| ≤ 102 := by
    rw [abs_mul, abs_mul, hbeta]
    norm_num only [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    have ha := mul_le_mul_of_nonneg_left (hx i) (by norm_num : (0:ℝ) ≤ 1/2)
    have hb := (abs_sub _ _).trans (add_le_add (hp j) (hW i j))
    nlinarith [mul_le_mul ha hb (abs_nonneg _) (by norm_num : (0:ℝ) ≤ (1/2)*2)]
  have hab := (abs_add_le _ _).trans (add_le_add h1 h2)
  have hh := mul_le_mul hab hgain (abs_nonneg _)
    (by norm_num : (0:ℝ) ≤ 3101+102)
  nlinarith [tiny_pos]

/-- Ordinary rates only. The fast learner uses its separate damped estimate. -/
theorem odd_value_bound {N : ℕ} (d : MindDriftData (Fin N) 2 Unit Unit)
    (s : MindState (Fin N) 2 Unit Unit) (u q : Fin N → ℝ)
    (hp : ∀ i, |d.presence (mindTrace s i)| ≤ 2)
    (heta : ∀ b, |d.η b| ≤ 2 * tiny)
    (hresponse : ∀ z b, d.response z b = z b)
    (hdelta : ∀ b, |assembledResidual d u s () b| ≤ 65)
    (i : Fin N) (b : Fin 2) :
    |assembledDrift d u q s (.inr (.inr (.inl (i,b,()))))| ≤ 260*tiny := by
  have htiny := tiny_pos
  change |d.presence _ * d.η _ * d.response _ _| ≤ _
  rw [hresponse, abs_mul, abs_mul]
  have h := mul_le_mul (hp i) (heta b) (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
  have hh := mul_le_mul h (hdelta b) (abs_nonneg _)
    (show 0 ≤ 2*(2*tiny) by positivity)
  nlinarith

end
end MindFormal.ReasoningPreparations
