import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Sqrt
set_option linter.style.header false

/-! Exact integration and inversion of CH1's bounded changing TD gain. -/

namespace MindFormal.CoholdingCH1
noncomputable section

/-- One-element moving gain, with the decaying delivery error kept. -/
def deliveryGain (base error rate t : ℝ) : ℝ :=
  base * (1 + error * Real.exp (-rate * t) / (1 + error * Real.exp (-rate * t)))

def deliveryDose (base error rate t : ℝ) : ℝ :=
  base * t + base / rate *
    (Real.log (1 + error) - Real.log (1 + error * Real.exp (-rate * t)))

theorem deliveryDose_zero (base error rate : ℝ) : deliveryDose base error rate 0 = 0 := by
  simp [deliveryDose]

theorem deliveryDose_deriv {base error rate : ℝ} (he : 0 ≤ error) (hr : rate ≠ 0)
    (t : ℝ) : HasDerivAt (deliveryDose base error rate)
      (deliveryGain base error rate t) t := by
  have hp : 0 < 1 + error * Real.exp (-rate * t) := by positivity
  have hq := (((hasDerivAt_id t).const_mul (-rate)).exp.const_mul error).const_add 1
  have hlog := (hq.log hp.ne').const_sub (Real.log (1 + error))
  have hh := ((hasDerivAt_id t).const_mul base).add (hlog.const_mul (base / rate))
  convert hh using 1
  · funext s
    simp only [deliveryDose, Pi.add_apply, id_eq]
  · dsimp [deliveryGain]
    field_simp [hr, hp.ne']

theorem deliveryGain_bounds {base error rate t : ℝ} (hb : 0 < base) (he : 0 ≤ error) :
    base ≤ deliveryGain base error rate t ∧ deliveryGain base error rate t < 2 * base := by
  have hz : 0 ≤ error * Real.exp (-rate * t) := mul_nonneg he (Real.exp_pos _).le
  have hp : 0 < 1 + error * Real.exp (-rate * t) := by positivity
  have hq : error * Real.exp (-rate * t) / (1 + error * Real.exp (-rate * t)) < 1 :=
    (div_lt_one hp).mpr (by linarith)
  have hq0 := div_nonneg hz hp.le
  dsimp [deliveryGain]
  constructor <;> nlinarith

theorem deliveryDose_strictMono {base error rate : ℝ}
    (hb : 0 < base) (he : 0 ≤ error) (hr : 0 < rate) :
    StrictMono (deliveryDose base error rate) := by
  intro a b hab
  have hx : Real.exp (-rate * b) ≤ Real.exp (-rate * a) :=
    (Real.exp_le_exp).mpr (by nlinarith)
  have hp : 0 < 1 + error * Real.exp (-rate * b) := by positivity
  have hlog : Real.log (1 + error * Real.exp (-rate * b)) ≤
      Real.log (1 + error * Real.exp (-rate * a)) :=
    Real.log_le_log hp (by nlinarith)
  have hdiv := div_pos hb hr
  have hstrict := mul_lt_mul_of_pos_left hab hb
  have hweak := mul_nonneg hdiv.le (sub_nonneg.mpr hlog)
  dsimp [deliveryDose]
  nlinarith

def deliveryRoot (error exponential : ℝ) : ℝ :=
  (exponential + Real.sqrt (exponential ^ 2 +
    4 * (1 + error) * exponential * error)) / (2 * (1 + error))

def movingHelpTime (base error rate required : ℝ) : ℝ :=
  Real.log (deliveryRoot error (Real.exp (rate * required / base))) / rate

theorem deliveryRoot_positive {error exponential : ℝ} (he : 0 ≤ error)
    (hE : 0 < exponential) : 0 < deliveryRoot error exponential := by
  dsimp [deliveryRoot]
  exact div_pos (by positivity) (by positivity)

theorem deliveryRoot_quadratic {error exponential : ℝ} (he : 0 ≤ error)
    (hE : 0 < exponential) :
    (1 + error) * (deliveryRoot error exponential) ^ 2 =
      exponential * (deliveryRoot error exponential + error) := by
  have hden : 1 + error ≠ 0 := ne_of_gt (by positivity)
  have hΔ : 0 ≤ exponential ^ 2 + 4 * (1 + error) * exponential * error := by positivity
  have hs := Real.sq_sqrt hΔ
  dsimp [deliveryRoot]
  generalize hrad : Real.sqrt (exponential ^ 2 +
    4 * (1 + error) * exponential * error) = rad at hs ⊢
  field_simp [hden]
  nlinarith

theorem deliveryRoot_gt_one {error exponential : ℝ} (he : 0 ≤ error)
    (hE : 1 < exponential) : 1 < deliveryRoot error exponential := by
  have hE0 : 0 < exponential := lt_trans zero_lt_one hE
  have hz := deliveryRoot_positive he hE0
  have hq := deliveryRoot_quadratic he hE0
  by_contra hn
  have hle : deliveryRoot error exponential ≤ 1 := le_of_not_gt hn
  have hsq : (deliveryRoot error exponential) ^ 2 ≤ deliveryRoot error exponential := by
    nlinarith
  have herr : error * deliveryRoot error exponential ≤ error := mul_le_of_le_one_right he hle
  have hleft : (1 + error) * (deliveryRoot error exponential) ^ 2 ≤
      deliveryRoot error exponential + error := by nlinarith
  have hright := mul_lt_mul_of_pos_right hE
    (show 0 < deliveryRoot error exponential + error by positivity)
  nlinarith

/-- The quadratic root inverts the accumulated moving gain, rather than a
gain frozen at the initial delivery error. -/
theorem movingHelpTime_dose {base error rate required : ℝ}
    (hb : 0 < base) (he : 0 ≤ error) (hr : 0 < rate) :
    deliveryDose base error rate (movingHelpTime base error rate required) = required := by
  let E := Real.exp (rate * required / base)
  let Z := deliveryRoot error E
  have hE : 0 < E := Real.exp_pos _
  have hZ : 0 < Z := deliveryRoot_positive he hE
  have hq : (1 + error) * Z ^ 2 = E * (Z + error) := deliveryRoot_quadratic he hE
  have hZδ : 0 < Z + error := by positivity
  have hδ : 0 < 1 + error := by positivity
  have hexp : Real.exp (-rate * movingHelpTime base error rate required) = 1 / Z := by
    have ha : -rate * movingHelpTime base error rate required = -Real.log Z := by
      dsimp [movingHelpTime, Z, E]
      field_simp
    rw [ha, Real.exp_neg, Real.exp_log hZ, one_div]
  have hqlog : Real.log (1 + error) + 2 * Real.log Z =
      rate * required / base + Real.log (Z + error) := by
    have hh := congrArg Real.log hq
    rw [Real.log_mul hδ.ne' (pow_ne_zero 2 hZ.ne'), Real.log_pow,
      Real.log_mul hE.ne' hZδ.ne'] at hh
    simpa only [E, Real.log_exp, Nat.cast_ofNat] using hh
  have hlog : Real.log (1 + error * (1 / Z)) = Real.log (Z + error) - Real.log Z := by
    rw [← Real.log_div hZδ.ne' hZ.ne']
    congr 1
    field_simp
  dsimp [deliveryDose]
  rw [hexp, hlog]
  change base * (Real.log Z / rate) + base / rate *
    (Real.log (1 + error) - (Real.log (Z + error) - Real.log Z)) = required
  have hsum : Real.log Z +
      (Real.log (1 + error) - (Real.log (Z + error) - Real.log Z)) =
      rate * required / base := by linarith [hqlog]
  calc
    _ = base / rate * (Real.log Z +
      (Real.log (1 + error) - (Real.log (Z + error) - Real.log Z))) := by ring
    _ = base / rate * (rate * required / base) := by rw [hsum]
    _ = required := by field_simp

theorem movingHelpTime_exact {base error rate required : ℝ}
    (hb : 0 < base) (he : 0 ≤ error) (hr : 0 < rate) (hR : 0 < required) :
    0 < movingHelpTime base error rate required ∧
    ∀ t : ℝ,
      (deliveryDose base error rate t < required ↔
        t < movingHelpTime base error rate required) ∧
      (deliveryDose base error rate t = required ↔
        t = movingHelpTime base error rate required) ∧
      (required < deliveryDose base error rate t ↔
        movingHelpTime base error rate required < t) := by
  have hm := deliveryDose_strictMono hb he hr
  have hv := movingHelpTime_dose hb he hr (required := required)
  have hpos : 0 < movingHelpTime base error rate required := by
    apply hm.lt_iff_lt.mp
    simpa only [deliveryDose_zero, hv] using hR
  refine ⟨hpos, fun t => ⟨?_, ?_, ?_⟩⟩
  · simpa only [hv] using (hm.lt_iff_lt (a := t) (b := movingHelpTime base error rate required))
  · simpa only [hv] using
      (hm.injective.eq_iff (a := t) (b := movingHelpTime base error rate required))
  · simpa only [hv] using (hm.lt_iff_lt (a := movingHelpTime base error rate required) (b := t))

end
end MindFormal.CoholdingCH1
