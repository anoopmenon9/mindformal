import MindFormal.Example.ResponsiveSearch.Mass
import MindFormal.Example.ResponsiveSearch.Gain

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! SR17's strict gain decrease is derived on the actual full-state
certificate, rather than assumed as a residual ordering at the switch. -/
namespace MindFormal.ResponsiveSearch
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- Rational enclosure with enough clearance for both switch offsets. -/
theorem exp_quarter_bounds :
    (778/1000:ℝ) < Real.exp (-(1/4:ℝ)) ∧ Real.exp (-(1/4:ℝ)) < 779/1000 := by
  have hp := Real.exp_pos (-(1/4:ℝ))
  have hid : Real.exp (-(1/4:ℝ))^4*Real.exp 1 = 1 := by
    rw [← Real.exp_nat_mul,← Real.exp_add]
    norm_num
  constructor
  · by_contra h
    have hh := pow_le_pow_left₀ hp.le (not_lt.mp h) 4
    have hm := mul_le_mul_of_nonneg_right hh (Real.exp_pos 1).le
    nlinarith [Real.exp_one_lt_d9]
  · by_contra h
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 779/1000) (not_lt.mp h) 4
    have hm := mul_le_mul_of_nonneg_right hh (Real.exp_pos 1).le
    nlinarith [Real.exp_one_gt_d9]

/-- The unequal rates in III yield their separate switch-time movement budgets. -/
theorem value_drift_bound (χ : ℝ) (a : ℚ) (s : MindState (Fin 3) 2 Unit Unit)
    (hx : ∀ i, mindActivity s i ∈ Icc (0:ℝ) 1)
    (hr : ∀ i, mindTrace s i () ∈ Icc (0:ℝ) 1)
    (hv : ∀ i b, |mindValue s i b ()| ≤ 1)
    (u q : Fin 3 → ℝ) (hu : u ∈ inputRange) (i : Fin 3) (b : Fin 2) :
    |assembledDrift (mind χ a).drift u q s (.inr (.inr (.inl (i,b,()))))| ≤
      if b = 0 then 11/1000 else 22/1000 := by
  have hres := residual_bound χ a s hx hr hv u hu b
  have hp : |(mind χ a).drift.presence (mindTrace s i)| ≤ 1 := by
    simpa [mind,EquationInstance.drift,RationalMind.toInstance,data,
      abs_of_nonneg (hr i).1] using (hr i).2
  have hid (z : Fin 2 → ℝ) : (mind χ a).drift.response z b = z b := by
    fin_cases b <;> simp [mind,EquationInstance.drift,RationalMind.toInstance,data]
  dsimp only [assembledDrift,Sum.elim]
  rw [hid,abs_mul,abs_mul]
  fin_cases b <;>
    norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data] at * <;>
    nlinarith [mul_le_mul hp hres.le (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)]

/-- Weighted value errors retain the total absolute writer weights. -/
theorem weighted_error (w v : Fin 3 → ℝ) (c d : ℝ)
    (hv : ∀ i, |v i-c| ≤ d) :
    |∑ i, w i*(v i-c)| ≤ d*∑ i, |w i| := by
  calc
    _ ≤ ∑ i, |w i*(v i-c)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |w i| * d := Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- The two residual offsets satisfy the strict order required by the source
switch algebra; all numerical bounds are consequences of the full state. -/
theorem offset_order (s : MindState (Fin 3) 2 Unit Unit)
    (hA : ∑ i, (mindActivity s i-2*mindTrace s i ()) < -(3255/10000))
    (hB : ∑ i, |mindActivity s i-2*mindTrace s i ()| < 2323/1000)
    (hv0 : ∀ i, |mindValue s i 0 ()-1/10| ≤ 375/100000)
    (hv1 : ∀ i, |mindValue s i 1 ()-1/5| ≤ 65/10000) :
    let c := fun b : Fin 2 ↦ -(1/100+∑ i,
      (mindActivity s i-2*mindTrace s i ())*mindValue s i b ())
    0 < c 0 ∧ c 0 < c 1 ∧ c 1 < 49/100 := by
  let w := fun i ↦ mindActivity s i-2*mindTrace s i ()
  have h0 := weighted_error w (fun i ↦ mindValue s i 0 ()) (1/10) (375/100000) hv0
  have h1 := weighted_error w (fun i ↦ mindValue s i 1 ()) (1/5) (65/10000) hv1
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at h0 h1
  have hb1 : ∀ i, |mindValue s i 1 ()| ≤ 2065/10000 := by
    intro i
    have hv := abs_le.mp (hv1 i)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hsize := weighted_error w (fun i ↦ mindValue s i 1 ()) 0 (2065/10000)
    (by simpa using hb1)
  simp only [sub_zero] at hsize
  have h0' := (abs_le.mp h0).2
  have h1' := (abs_le.mp h1).2
  have h0l := (abs_le.mp h0).1
  have hsz := (abs_le.mp hsize).1
  dsimp only [w] at *
  refine ⟨by linarith,by linarith,by linarith⟩

variable (R : PhysicalGlobalData 3 2 Unit Unit) (χ : ℝ) (a : ℚ)
    (hdata : R.data = (mind χ a).drift) (hs : R.state 0 = (start (4/5)).val)
    (hb : ∀ t ∈ Icc (0:ℝ) 1,
      InCorridorBox (start (4/5)).val 1 1 (9/1000) (4/5) (R.state t))
    (hn : ∀ t ∈ Icc (0:ℝ) 1, ∀ c, |R.driver t.toNNReal c| ≤ 1/1000)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, R.input t ∈ inputRange)

include hdata hs hb hn hu in
/-- The actual gain strictly decreases when the useful delivery is exchanged
for the competing delivery at one quarter, with both value rates moving. -/
theorem actual_loss_gain :
    (mind χ a).gain (fun t b ↦ |assembledResidual (mind χ a).drift
      (presentation 2) (R.state (1/4)) t b|) <
    (mind χ a).gain (fun t b ↦ |assembledResidual (mind χ a).drift
      (presentation 1) (R.state (1/4)) t b|) := by
  have ht : (1/4:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have hx := activity_mass R χ a hdata hs hn (1/4) ht
  have hr := trace_mass R χ a hdata hs hn (1/4) ht
  have hA : ∑ i, (mindActivity (R.state (1/4)) i-2*mindTrace (R.state (1/4)) i ()) <
      -(3255/10000) := by
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum]
    linarith [exp_quarter_bounds.2]
  have hB : ∑ i, |mindActivity (R.state (1/4)) i-2*mindTrace (R.state (1/4)) i ()| <
      2323/1000 := by
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
      (abs_sub (mindActivity (R.state (1/4)) i) (2*mindTrace (R.state (1/4)) i ()))
    have hp := (R.realPath (1/4)).property
    have hxa (i) : |mindActivity (R.state (1/4)) i| = mindActivity (R.state (1/4)) i :=
      abs_of_nonneg (hp.1 i)
    have hra (i) : |2*mindTrace (R.state (1/4)) i ()| = 2*mindTrace (R.state (1/4)) i () :=
      abs_of_nonneg (mul_nonneg (by norm_num) (hp.2 i ()))
    simp only [hxa,hra,Finset.sum_add_distrib,← Finset.mul_sum] at hh
    linarith [exp_quarter_bounds.1]
  have hv (i : Fin 3) (b : Fin 2) :
      |mindValue (R.state (1/4)) i b ()-(if b=0 then 1/10 else 1/5)| ≤
        if b=0 then 375/100000 else 65/10000 := by
    have hh := R.coord_bound (.inr (.inr (.inl (i,b,())))) rfl ht.1
      (K := if b=0 then 11/1000 else 22/1000) (by
        intro t ht'
        have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨ht'.1.le,ht'.2.le.trans ht.2⟩
        obtain ⟨hxt,hrt,_,hvt⟩ := box_coefficients (4/5) _ (hb t ht1)
        rw [hdata]
        exact value_drift_bound χ a _ hxt hrt hvt _ _ (hu t ht1) i b)
    rw [hs] at hh
    have hn' := hn (1/4) ht (.inr (.inr (.inl (i,b,()))))
    change |mindValue (R.state (1/4)) i b ()-mindValue (start (4/5)).val i b ()| ≤ _ at hh
    have hx0 : mindValue (start (4/5)).val i b () = (if b=0 then 1/10 else 1/5) := by
      fin_cases b <;> norm_num [start,mindValue]
    rw [hx0] at hh
    split_ifs at * <;> linarith
  obtain ⟨h0,h01,h1⟩ := offset_order (R.state (1/4)) hA hB
    (by simpa using fun i ↦ hv i 0) (by simpa using fun i ↦ hv i 1)
  let c := fun b : Fin 2 ↦ -(1/100+∑ i,
    (mindActivity (R.state (1/4)) i-2*mindTrace (R.state (1/4)) i ())*
      mindValue (R.state (1/4)) i b ())
  have hres (k : Fin 3) (b : Fin 2) :
      assembledResidual (mind χ a).drift (presentation k) (R.state (1/4)) () b =
        (if b=0 then presentation k 0 else presentation k 2)-c b := by
    rw [residual_eq χ a (R.state (1/4))
      (show PhysicalMindState (R.state (1/4)) from (R.realPath (1/4)).property)]
    have hj : presentation k 1 = 1 := (presentation_mem k).2.1
    rw [hj]
    dsimp [c]; ring
  have huse : (fun t b ↦ |assembledResidual (mind χ a).drift
      (presentation 1) (R.state (1/4)) t b|) =
      (fun (_ : Unit) b ↦ |(![4-c 0,-c 1] : Fin 2 → ℝ) b|) := by
    funext t b; cases t; rw [hres]; fin_cases b <;> simp [presentation]
  have hcomp : (fun t b ↦ |assembledResidual (mind χ a).drift
      (presentation 2) (R.state (1/4)) t b|) =
      (fun (_ : Unit) b ↦ |(![-c 0,4-c 1] : Fin 2 → ℝ) b|) := by
    funext t b; cases t; rw [hres]; fin_cases b <;> simp [presentation]
  rw [huse,hcomp,show (mind χ a).gain = gain from rfl]
  have hh := loss_gain_of_offsets h0 h01 h1
  simpa only [gain,Saturation.magnitude,abs_abs] using hh

end
end MindFormal.ResponsiveSearch
