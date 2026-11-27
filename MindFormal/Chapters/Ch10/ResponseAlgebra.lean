import MindFormal.Chapters.Ch08.MediumRace
import MindFormal.Chapters.Ch10.WriterBudget
import Mathlib.Probability.Distributions.Uniform
set_option linter.style.header false
set_option linter.style.whitespace false

/-! Explicit reporting calculations in the named held-target, held-offset corner.
The functions below are comparison clocks, not means or first-passage laws of the noisy run. -/
namespace MindFormal.Logic
noncomputable section
open Set MeasureTheory

def arrival (ν Tg x b : ℝ) : ℝ := Real.log ((Tg-x)/(Tg-b))/ν

theorem held_solution (ν Tg : ℝ) (x : ℝ → ℝ)
    (held_target : ReferenceEquation ν Tg x) (t : ℝ) :
    x t = referenceActivity ν Tg (x 0) t := by
  have hd (s : ℝ) : HasDerivAt (fun u ↦ Real.exp (ν*u)*(x u-Tg)) 0 s := by
    convert (((hasDerivAt_id s).const_mul ν).exp.mul ((held_target s).sub_const Tg)) using 1
    · rfl
    · simp only [id_eq]
      ring
  have hc := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  simp only [mul_zero,Real.exp_zero,one_mul] at hc
  have he : Real.exp (-ν*t)*Real.exp (ν*t) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hm := congrArg (fun z ↦ Real.exp (-ν*t)*z) hc
  rw [← mul_assoc, he, one_mul] at hm
  unfold referenceActivity
  linarith

theorem arrival_hits {ν Tg x b : ℝ} (hν : 0 < ν) (hx : x < b) (hb : b < Tg) :
    0 < arrival ν Tg x b ∧ referenceActivity ν Tg x (arrival ν Tg x b) = b := by
  have hden : 0 < Tg-b := by linarith
  have hnum : 0 < Tg-x := by linarith
  have hratio : 1 < (Tg-x)/(Tg-b) := (one_lt_div hden).mpr (by linarith)
  refine ⟨div_pos (Real.log_pos hratio) hν, ?_⟩
  unfold referenceActivity arrival
  rw [show -ν*(Real.log ((Tg-x)/(Tg-b))/ν) = -Real.log ((Tg-x)/(Tg-b)) by field_simp]
  rw [Real.exp_neg,Real.exp_log (by positivity)]
  field_simp
  ring

theorem arrival_before {ν Tg x b t : ℝ} (hν : 0 < ν) (hx : x < b) (hb : b < Tg)
    (ht : t < arrival ν Tg x b) : referenceActivity ν Tg x t < b := by
  have he : Real.exp (-ν*arrival ν Tg x b) < Real.exp (-ν*t) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hit := (arrival_hits hν hx hb).2
  unfold referenceActivity at *
  nlinarith

theorem no_finite_arrival {ν Tg x b t : ℝ} (hν : 0 < ν) (hx : x < b)
    (hb : Tg ≤ b) (ht : 0 ≤ t) : referenceActivity ν Tg x t < b := by
  have hp := Real.exp_pos (-ν*t)
  have he : Real.exp (-ν*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  unfold referenceActivity
  have ha : 0 < (b-x)*Real.exp (-ν*t) := mul_pos (by linarith) hp
  have hc : 0 ≤ (b-Tg)*(1-Real.exp (-ν*t)) := mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem held_score_arrival {ν Tg o ω : ℝ} (x score : ℝ → ℝ)
    (held_target : ReferenceEquation ν Tg x)
    (held_offset : ∀ t, score t = x t+o)
    (hν : 0 < ν) (hx : x 0 < ω-o) (hb : ω-o < Tg) :
    score (arrival ν Tg (x 0) (ω-o)) = ω ∧
      ∀ t, t < arrival ν Tg (x 0) (ω-o) → score t < ω := by
  constructor
  · rw [held_offset,held_solution ν Tg x held_target,
      (arrival_hits hν hx hb).2]
    ring
  · intro t ht
    rw [held_offset,held_solution ν Tg x held_target]
    have h := arrival_before hν hx hb ht
    linarith

theorem equal_start_race {ν g b P zY zN : ℝ} (hν : 0 < ν) (hb : 0 < b)
    (hP : 0 < P) (hY : b < zY/P-g) (hN : b < zN/P-g) :
    arrival ν (zY/P-g) 0 b < arrival ν (zN/P-g) 0 b ↔ zN < zY := by
  have hYN : 0 < zY/P-g-b := by linarith
  have hNN : 0 < zN/P-g-b := by linarith
  have hy : 0 < (zY/P-g)/(zY/P-g-b) := div_pos (by linarith) hYN
  have hn : 0 < (zN/P-g)/(zN/P-g-b) := div_pos (by linarith) hNN
  unfold arrival
  simp only [sub_zero]
  rw [div_lt_div_iff_of_pos_right hν, Real.log_lt_log_iff hy hn, div_lt_div_iff₀ hYN hNN]
  have hid : (zN/P-g)*(zY/P-g-b)-(zY/P-g)*(zN/P-g-b) = b*(zY-zN)/P := by
    field_simp
    ring
  constructor
  · intro h
    have hp : 0 < b*(zY-zN)/P := by linarith
    have := (div_pos_iff_of_pos_right hP).mp hp
    nlinarith
  · intro h
    have hp : 0 < b*(zY-zN)/P := div_pos (mul_pos hb (by linarith)) hP
    linarith

theorem belief_cutoff {Z N R σ χ Q θ : ℝ} (hθ1 : θ < 1)
    (hP : 0 < σ+Z+χ+N+R+Q) :
    (N < Z+χ ∧ θ < (Z+χ)/(σ+Z+χ+N+R+Q)) ↔
    max (N-χ) (θ*(σ+N+R+Q)/(1-θ)-χ) < Z := by
  rw [max_lt_iff, lt_div_iff₀ hP]
  have hh : 0 < 1-θ := by linarith
  simp only [sub_lt_iff_lt_add]
  rw [div_lt_iff₀ hh]
  constructor
  · rintro ⟨h1,h2⟩
    constructor <;> nlinarith
  · rintro ⟨h1,h2⟩
    constructor <;> nlinarith

def acceptedFraction (l u K : ℝ) : ℝ := max 0 (min 1 ((u-K)/(u-l)))

theorem uniform_acceptance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → ℝ) {l u : ℝ} (hlu : l < u)
    (uniform : MeasureTheory.pdf.IsUniform Z (Icc l u) μ) (K : ℝ) :
    μ.real {ω | K < Z ω} = acceptedFraction l u K := by
  have hd : 0 < u-l := sub_pos.mpr hlu
  have hm := uniform.measure_preimage (A := Ioi K) measurableSet_Ioi
  change μ {ω | K < Z ω} = _ at hm
  unfold Measure.real
  rw [hm,ENNReal.toReal_div,Real.volume_Icc,ENNReal.toReal_ofReal hd.le]
  by_cases hK : K < l
  · have he : Icc l u ∩ Ioi K = Icc l u := by
      ext x
      simp only [mem_inter_iff,mem_Icc,mem_Ioi]
      constructor
      · exact fun h ↦ h.1
      · exact fun h ↦ ⟨h,hK.trans_le h.1⟩
    rw [he,Real.volume_Icc,ENNReal.toReal_ofReal hd.le,div_self hd.ne']
    unfold acceptedFraction
    have hr : 1 ≤ (u-K)/(u-l) := (le_div_iff₀ hd).mpr (by linarith)
    rw [min_eq_left hr,max_eq_right zero_le_one]
  · have hKl : l ≤ K := le_of_not_gt hK
    have he : Icc l u ∩ Ioi K = Ioc K u := by
      ext x
      simp only [mem_inter_iff,mem_Icc,mem_Ioi,mem_Ioc]
      constructor
      · exact fun h ↦ ⟨h.2,h.1.2⟩
      · exact fun h ↦ ⟨⟨hKl.trans h.1.le,h.2⟩,h.1⟩
    rw [he,Real.volume_Ioc]
    unfold acceptedFraction
    have hr : (u-K)/(u-l) ≤ 1 := (div_le_one hd).mpr (by linarith)
    rw [min_eq_right hr]
    by_cases hKu : K ≤ u
    · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hKu),
        max_eq_right (div_nonneg (sub_nonneg.mpr hKu) hd.le)]
    · have huK : u-K ≤ 0 := by linarith
      rw [ENNReal.ofReal_eq_zero.mpr huK,ENNReal.toReal_zero,zero_div,
        max_eq_left (div_nonpos_of_nonpos_of_nonneg huK hd.le)]

theorem belief_numbers :
    max ((1:ℝ)/2) (((1:ℝ)/10)*(1+1/2+7/10)/(1-1/10)) = 1/2 ∧
    max ((1:ℝ)/2-2/5) (((1:ℝ)/10)*(1+1/2+7/10+1/10)/(1-1/10)-2/5) = 1/10 ∧
    acceptedFraction (1/5) (3/5) (1/2) = 1/4 ∧
    acceptedFraction (1/5) (3/5) (1/10) = 1 ∧
    acceptedFraction (7/20) (3/4) (1/2) = 5/8 ∧
    acceptedFraction (7/20) (3/4) (1/10) = 1 := by
  norm_num [acceptedFraction]

def poolArrival (ν θ z x b P : ℝ) : ℝ :=
  Real.log (1+(b-x)/(z/P-θ))/ν

theorem pool_arrival_eq_arrival (ν θ z x b P : ℝ) (hT : z/P-θ ≠ 0) :
    poolArrival ν θ z x b P = arrival ν (z/P-θ+b) x b := by
  have he : 1+(b-x)/(z/P-θ) = ((z/P-θ+b)-x)/((z/P-θ+b)-b) := by
    rw [show z/P-θ+b-b = z/P-θ by ring]
    field_simp
    ring
  unfold poolArrival arrival
  rw [he]

theorem load_target_mono {z P Q g : ℝ} (hz : 0 ≤ z) (hP : 0 < P) (hQ : 0 ≤ Q) :
    max (z/(P+Q)-g) 0 ≤ max (z/P-g) 0 := by
  apply max_le_max _ le_rfl
  exact sub_le_sub_right (div_le_div_of_nonneg_left hz hP (by linarith)) g

theorem load_target_partial (z P g Q : ℝ) (hP : P+Q ≠ 0) :
    HasDerivAt (fun q ↦ z/(P+q)-g) (-z/(P+Q)^2) Q := by
  have h := ((hasDerivAt_const Q z).div ((hasDerivAt_id Q).const_add P) hP).sub_const g
  convert h using 1 <;> simp only [Pi.div_apply,id_eq,zero_mul,mul_one,zero_sub]

theorem pool_crossover {ν θ zE zS xE xS b P : ℝ} (hν : 0 < ν)
    (hθ : 0 < θ) (hx : xS < xE) (hb : xE < b) (hP : 0 < P)
    (hE : θ*P < zE) (hS : θ*P < zS) :
    poolArrival ν θ zE xE b P < poolArrival ν θ zS xS b P ↔
      P < ((b-xS)*zE-(b-xE)*zS)/(θ*(xE-xS)) := by
  have he : 0 < zE/P-θ := by rw [sub_pos,lt_div_iff₀ hP]; exact hE
  have hs : 0 < zS/P-θ := by rw [sub_pos,lt_div_iff₀ hP]; exact hS
  have hd : 0 < θ*(xE-xS) := mul_pos hθ (by linarith)
  have hlogE : 0 < 1+(b-xE)/(zE/P-θ) := by positivity
  have hlogS : 0 < 1+(b-xS)/(zS/P-θ) := by
    have : 0 < b-xS := by linarith
    positivity
  unfold poolArrival
  rw [div_lt_div_iff_of_pos_right hν, Real.log_lt_log_iff hlogE hlogS,
    add_lt_add_iff_left, div_lt_div_iff₀ he hs, lt_div_iff₀ hd]
  have hid : ((b-xS)*(zE/P-θ)-(b-xE)*(zS/P-θ))*P =
      ((b-xS)*zE-(b-xE)*zS)-P*(θ*(xE-xS)) := by field_simp; ring
  constructor <;> intro h <;> nlinarith

theorem pool_arrival_derivative {ν θ z x b P : ℝ} (hν : 0 < ν) (hz : 0 < z)
    (hx : x < b) (hP : 0 < P) (hT : θ*P < z) :
    HasDerivAt (poolArrival ν θ z x b)
      (z*(b-x)/(ν*P^2*(z/P-θ)*(z/P-θ+b-x))) P ∧
      0 < z*(b-x)/(ν*P^2*(z/P-θ)*(z/P-θ+b-x)) := by
  have he : 0 < z/P-θ := by rw [sub_pos,lt_div_iff₀ hP]; exact hT
  have hf : 0 < z/P-θ+b-x := by linarith
  have hlog : 0 < 1+(b-x)/(z/P-θ) := by positivity
  have hd := (((hasDerivAt_const P z).div (hasDerivAt_id P) hP.ne').sub_const θ)
  have hd2 := ((hasDerivAt_const P (b-x)).div hd he.ne').const_add 1
  have hd3 := (hd2.log hlog.ne').div_const ν
  refine ⟨?_, by positivity⟩
  convert hd3 using 1
  · rfl
  · simp only [Pi.div_apply, id_eq]
    set a := z/P-θ with ha
    change z*(b-x)/(ν*P^2*a*(a+b-x)) =
      ((0*a-(b-x)*((0*P-z*1)/P^2))/a^2)/(1+(b-x)/a)/ν
    have ha0 : a ≠ 0 := he.ne'
    have hab : a+b-x ≠ 0 := hf.ne'
    rw [show 1+(b-x)/a = (a+b-x)/a by field_simp; ring]
    field_simp
    ring

theorem pool_crossover_after {ν θ zE zS xE xS b P : ℝ} (hν : 0 < ν)
    (hθ : 0 < θ) (hx : xS < xE) (hb : xE < b) (hP : 0 < P)
    (hE : θ*P < zE) (hS : θ*P < zS) :
    poolArrival ν θ zS xS b P < poolArrival ν θ zE xE b P ↔
      ((b-xS)*zE-(b-xE)*zS)/(θ*(xE-xS)) < P := by
  have he : 0 < zE/P-θ := by rw [sub_pos,lt_div_iff₀ hP]; exact hE
  have hs : 0 < zS/P-θ := by rw [sub_pos,lt_div_iff₀ hP]; exact hS
  have hd : 0 < θ*(xE-xS) := mul_pos hθ (by linarith)
  have hlogE : 0 < 1+(b-xE)/(zE/P-θ) := by positivity
  have hlogS : 0 < 1+(b-xS)/(zS/P-θ) := by
    have : 0 < b-xS := by linarith
    positivity
  unfold poolArrival
  rw [div_lt_div_iff_of_pos_right hν, Real.log_lt_log_iff hlogS hlogE,
    add_lt_add_iff_left, div_lt_div_iff₀ hs he, div_lt_iff₀ hd]
  have hid : ((b-xS)*(zE/P-θ)-(b-xE)*(zS/P-θ))*P =
      ((b-xS)*zE-(b-xE)*zS)-P*(θ*(xE-xS)) := by field_simp; ring
  constructor <;> intro h <;> nlinarith

theorem load_numbers :
    ((2/25-0)*(2/5)-(2/25-3/50)*(3/5))/((1/10:ℝ)*(3/50-0)) = 10/3 ∧
    (10/3:ℝ)-5/2 = 5/6 ∧
    poolArrival 1 (1/10) (2/5) (3/50) (2/25) (5/2) = Real.log (4/3) ∧
    poolArrival 1 (1/10) (3/5) 0 (2/25) (5/2) = Real.log (11/7) ∧
    poolArrival 1 (1/10) (2/5) (3/50) (2/25) (15/4) = Real.log 4 ∧
    poolArrival 1 (1/10) (3/5) 0 (2/25) (15/4) = Real.log (7/3) := by
  norm_num [poolArrival]

theorem load_number_order :
    Real.log ((4:ℝ)/3) < Real.log (11/7) ∧
    Real.log ((7:ℝ)/3) < Real.log 4 ∧
    Real.log ((4:ℝ)/3) < Real.log 4 ∧
    Real.log ((11:ℝ)/7) < Real.log (7/3) := by
  exact ⟨Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num),
    Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num),
    Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num),
    Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num)⟩

theorem suppression_numbers :
    (2/5:ℝ)-(1/10)*(5/2) = 3/20 ∧
    (1/10:ℝ)*(3/5+37/20)-(9/10)*(1/20) = 1/5 ∧
    (2/5+1/20:ℝ)-(1/10)*5 = -1/20 ∧
    arrival 1 (7/50) 0 (2/25) = Real.log (7/3) ∧
    arrival 1 (3/25) 0 (2/25) = Real.log 3 ∧
    (7/100:ℝ) < 2/25 := by
  norm_num [arrival]

theorem repetition_difference (G d σ r : ℝ) (hσ : σ ≠ 0)
    (h0 : 1+d*r ≠ 0) (h1 : 1+d*(r+1) ≠ 0) :
    G*d*(r+1)/(σ*(1+d*(r+1))^2)-G*d*r/(σ*(1+d*r)^2) =
      G*d*(1-d^2*r*(r+1))/(σ*(1+d*r)^2*(1+d*(r+1))^2) := by
  field_simp
  ring

theorem no_loss_budget {z P d g α : ℝ} (hP : 0 < P+d) (hα : 0 < α)
    (hθ : 0 < g+α) :
    α ≤ max (z/(P+d)-g) 0 ↔ d ≤ z/(g+α)-P := by
  have hm : α ≤ max (z/(P+d)-g) 0 ↔ α ≤ z/(P+d)-g := by
    constructor
    · intro h
      rcases le_max_iff.mp h with h | h
      · exact h
      · linarith
    · exact fun h ↦ le_max_of_le_left h
  rw [hm,le_sub_iff_add_le,le_div_iff₀ hP,le_sub_iff_add_le,le_div_iff₀ hθ]
  constructor <;> intro h <;> nlinarith

theorem no_loss_count {z P g α q : ℝ} (k : ℕ) (hP : 0 < P+k*q)
    (hα : 0 < α) (hθ : 0 < g+α) (hq : 0 < q) (slack : 0 ≤ z/(g+α)-P) :
    α ≤ max (z/(P+k*q)-g) 0 ↔ k ≤ Nat.floor ((z/(g+α)-P)/q) := by
  rw [no_loss_budget hP hα hθ, Nat.le_floor_iff (div_nonneg slack hq.le),
    le_div_iff₀ hq]

theorem four_inference_numbers :
    (1850:ℝ)/5929 > 3/10 ∧ (3:ℝ)/10 > 17/70 ∧
    (17:ℝ)/70 > 5/21 ∧ (5:ℝ)/21 > 7/30 ∧
    (7:ℝ)/30 > 9/40 ∧ (9:ℝ)/40 > 9320/43197 := by norm_num

theorem recovery_clock {D slack χ t : ℝ} (hD : 0 < D) (hs : 0 < slack) (hχ : 0 < χ) :
    D*Real.exp (-χ*t) ≤ slack ↔ Real.log (D/slack)/χ ≤ t := by
  have hp : 0 < slack/D := div_pos hs hD
  have hl : Real.log (D/slack) = -Real.log (slack/D) := by
    rw [Real.log_div hD.ne' hs.ne',Real.log_div hs.ne' hD.ne']
    ring
  rw [← le_div_iff₀' hD,← Real.exp_log hp,Real.exp_le_exp,hl,div_le_iff₀ hχ]
  constructor <;> intro h <;> nlinarith

theorem no_positive_slack {D slack χ t : ℝ} (hD : 0 < D) (hs : slack ≤ 0) :
    ¬ D*Real.exp (-χ*t) ≤ slack := by
  have h := mul_pos hD (Real.exp_pos (-χ*t))
  linarith

end
end MindFormal.Logic
