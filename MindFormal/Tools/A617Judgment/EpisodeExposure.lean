import MindFormal.Tools.A617Judgment.EpisodeBlocks
set_option linter.style.header false

/-! R3's dominant-binding, fast-activity comparison computed from N1's
resolvent and receiver occupancies. This is an averaged comparison bank,
not an assigned native relation or a conditional probability. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Finset
open scoped BigOperators
variable {E H : Type*} [Fintype E] [Fintype H] [DecidableEq E] [DecidableEq H]
namespace Table
variable (T : Table E H)

def association (A rate : ℝ) (i j : E ⊕ H) : ℝ :=
  A*T.occupancy j*T.generator.resolvent rate j i/T.occupancy i

theorem association_forward {rate : ℝ} (hrate : 0 < rate) (A : ℝ) (e : E) (h : H) :
    T.association A rate (.inr h) (.inl e) =
      A*T.b*T.π e/((rate+T.a)*(rate+T.b))*
        (rate*T.P e h/T.marginal h+T.a*T.b/(rate+T.a+T.b)) := by
  rw [association,T.resolvent_evidence_hypothesis hrate]
  simp only [occupancy,Pi.smul_apply,smul_eq_mul,weight]
  have ha := ne_of_gt T.a_pos
  have hb := ne_of_gt T.b_pos
  have ht := ne_of_gt (T.marginal_pos h)
  have hab := ne_of_gt (add_pos T.a_pos T.b_pos)
  have hz := ne_of_gt hrate
  have hza := ne_of_gt (add_pos hrate T.a_pos)
  have hzb := ne_of_gt (add_pos hrate T.b_pos)
  have hzs := ne_of_gt (add_pos (add_pos hrate T.a_pos) T.b_pos)
  field_simp

theorem association_reverse {rate : ℝ} (hrate : 0 < rate) (A : ℝ) (h : H) (e : E) :
    T.association A rate (.inl e) (.inr h) =
      A*T.a*T.marginal h/(rate+T.a+T.b) := by
  rw [association,T.resolvent_hypothesis_evidence hrate]
  simp only [occupancy,Pi.smul_apply,smul_eq_mul,weight]
  have hb := ne_of_gt T.b_pos
  have hp := ne_of_gt (T.π_pos e)
  have hab := ne_of_gt (add_pos T.a_pos T.b_pos)
  field_simp

theorem reverse_equal {rate : ℝ} (hrate : 0 < rate) (A : ℝ) (h : H) (e f : E) :
    T.association A rate (.inl e) (.inr h) =
      T.association A rate (.inl f) (.inr h) := by
  rw [T.association_reverse hrate,T.association_reverse hrate]

end Table

def forwardExposure (A a b rate π p t : ℝ) : ℝ :=
  A*b*π/((rate+a)*(rate+b))*(rate*p/t+a*b/(rate+a+b))

theorem forward_exposure_derivative (A a b rate π p : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (forwardExposure A a b rate π p)
      (-A*b*π*rate*p/((rate+a)*(rate+b)*t^2)) t := by
  have hd := (((hasDerivAt_const t (rate*p)).div (hasDerivAt_id t)
    (ne_of_gt ht)).add_const (a*b/(rate+a+b))).const_mul
      (A*b*π/((rate+a)*(rate+b)))
  convert hd using 1
  · funext y
    rfl
  · simp only [id_eq,div_eq_mul_inv,_root_.mul_inv_rev]
    ring

theorem forward_exposure_decreases {A a b rate π p t : ℝ}
    (hA : 0 < A) (ha : 0 < a) (hb : 0 < b) (hr : 0 < rate)
    (hπ : 0 < π) (hp : 0 < p) (ht : 0 < t) :
    -A*b*π*rate*p/((rate+a)*(rate+b)*t^2) < 0 := by
  have hn : 0 < A*b*π*rate*p := by positivity
  have hd : 0 < (rate+a)*(rate+b)*t^2 := by positivity
  simpa only [neg_mul,neg_div] using neg_neg_of_pos (div_pos hn hd)

end
end MindFormal.A617Judgment.Episodes
