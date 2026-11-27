import MindFormal.Example.Coholding.SourceBudget
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! 05.10 §§6.1--6.3: the printed noncircular finite constants. None of
these definitions takes a learned bank, a run, or a holding probability. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set Filter
open scoped Topology

def n : ℝ := 18
def K : ℝ := 4
def gate : ℝ := 3/100
def p : ℝ := 97/100
def H : ℝ := 202
def Ftest : ℝ := 42
def epsX : ℝ := 1/5000
def zeta : ℝ := 1/64
def C : ℝ := 2*(1+n^2*K)
def C0 : ℝ := 4+2*H*n*(n+3)
def gamma : ℝ := min (gate/(128*n*K)) (min (1/10000) (epsX/(8*C0*Real.exp (C*H))))
def a : ℝ := gamma/4
def d0 : ℝ := p*gamma/(64*96)
def h0 : ℝ := d0
def bN : ℝ := d0/128

theorem gamma_pos : 0 < gamma := by
  dsimp [gamma,gate,n,K,epsX,C0,H]
  positivity

theorem gamma_bounds : gamma ≤ gate/(128*n*K) ∧ gamma ≤ 1/10000 ∧
    gamma ≤ epsX/(8*C0*Real.exp (C*H)) := by
  exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

theorem d0_pos : 0 < d0 := by have := gamma_pos; dsimp [d0,p]; positivity
theorem h0_pos : 0 < h0 := d0_pos
theorem bN_pos : 0 < bN := by have := d0_pos; dsimp [bN]; positivity
theorem a_pos : 0 < a := by have := gamma_pos; dsimp [a]; positivity

theorem prime_duration_exists : ∃ k : ℕ, 0 < k ∧
    (1+(k : ℝ))*Real.exp (-(k : ℝ)) ≤ d0/4 := by
  have ht : Tendsto (fun x : ℝ ↦ (1+x)*Real.exp (-x)) atTop (𝓝 0) := by
    convert Real.tendsto_exp_neg_atTop_nhds_zero.add
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1) using 1 <;> simp [add_mul]
  have hn := ht.comp tendsto_natCast_atTop_atTop
  have he := hn.eventually (gt_mem_nhds (show (0 : ℝ) < d0/4 by have := d0_pos; positivity))
  obtain ⟨k,hk,hb⟩ := ((eventually_gt_atTop (0 : ℕ)).and he).exists
  exact ⟨k,hk,hb.le⟩

/-- Exactly the least positive integer specified by (20)--(21). -/
def primeLength : ℕ := Nat.find prime_duration_exists
def L : ℝ := primeLength

theorem prime_length_spec : 0 < primeLength ∧ (1+L)*Real.exp (-L) ≤ d0/4 :=
  Nat.find_spec prime_duration_exists

theorem prime_length_minimal (k : ℕ) (hk : 0 < k)
    (hb : (1+(k : ℝ))*Real.exp (-(k : ℝ)) ≤ d0/4) : primeLength ≤ k :=
  Nat.find_min' prime_duration_exists ⟨hk,hb⟩

theorem L_pos : 0 < L := by unfold L; exact_mod_cast prime_length_spec.1

def R0 : ℝ := 3+n*K
def remainder : ℝ := 79/2
def U0 : ℝ := n*K+4*(1+n*R0)/(gate*d0)
def Htr : ℝ := 48*(L+h0)+2*L
def Q : ℝ := (1/2)*U0+remainder
def m : ℝ := min (gamma/(16*Q*Htr)) (gamma/(16*Ftest*H))
def Htot : ℝ := Htr+H
def noise : ℝ := bN/Real.sqrt (2*Htot*Real.log (1440/zeta))
def trainingError : ℝ := 96*(d0+h0)/p+m*Q*Htr+bN
def testWriterError : ℝ := gamma/4+m*Ftest*H+2*bN
def activityError : ℝ := (2*gamma+4*bN+2*H*n*(3*a+n*gamma))*Real.exp (C*H)

theorem U0_pos : 0 < U0 := by have := d0_pos; dsimp [U0,n,K,R0,gate]; positivity
theorem Htr_pos : 0 < Htr := by have := L_pos; have := h0_pos; dsimp [Htr]; positivity
theorem Q_pos : 0 < Q := by have := U0_pos; dsimp [Q,remainder]; positivity
theorem m_pos : 0 < m := by
  have := gamma_pos; have := Q_pos; have := Htr_pos
  dsimp [m,Ftest,H]; positivity
theorem Htot_pos : 0 < Htot := by have := Htr_pos; dsimp [Htot,H]; positivity
theorem noise_pos : 0 < noise := by
  unfold noise
  have hl : 0 < Real.log (1440/zeta) := Real.log_pos (by norm_num [zeta])
  have := Htot_pos
  exact div_pos bN_pos (Real.sqrt_pos.mpr (by positivity))

theorem small_constants : a < 1 ∧ d0 < gamma ∧ bN < gamma/100 ∧
    p+4*bN < 1 := by
  have hg := gamma_bounds.2.1
  have hp := gamma_pos
  dsimp [a,d0,bN,p] at *
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem training_gain_budget : m*Q*Htr ≤ gamma/16 := by
  have hb := min_le_left (gamma/(16*Q*Htr)) (gamma/(16*Ftest*H))
  change m ≤ gamma/(16*Q*Htr) at hb
  have hd : 0 < 16*Q*Htr := by have := Q_pos; have := Htr_pos; positivity
  have hc := (le_div_iff₀ hd).mp hb
  nlinarith

theorem test_gain_budget : m*Ftest*H ≤ gamma/16 := by
  have hb := min_le_right (gamma/(16*Q*Htr)) (gamma/(16*Ftest*H))
  change m ≤ gamma/(16*Ftest*H) at hb
  have hd : 0 < 16*Ftest*H := by norm_num [Ftest,H]
  have hc := (le_div_iff₀ hd).mp hb
  nlinarith

theorem training_error_small : trainingError < gamma/4 := by
  have hm := training_gain_budget
  have hp := gamma_pos
  dsimp [trainingError,d0,h0,bN,p] at *
  linarith

theorem test_writer_error_small : testWriterError < gamma := by
  have hm := test_gain_budget
  have hp := gamma_pos
  dsimp [testWriterError,bN,d0,p] at *
  linarith

theorem cooldown_bounds : Real.exp (-L) ≤ d0/4 ∧
    (1+L)*Real.exp (-L)+16*bN ≤ 3*d0/8 ∧ 3*d0/8 < gamma ∧
    2*a+gamma/4+n*K*(Real.exp (-L)+16*bN) < gate := by
  have he := prime_length_spec.2
  have hl := L_pos
  have hx := Real.exp_pos (-L)
  have he' : Real.exp (-L) ≤ d0/4 := by nlinarith
  have hg := gamma_bounds.1
  have hp := gamma_pos
  refine ⟨he',?_,?_,?_⟩
  · dsimp [bN]; linarith
  · dsimp [d0,p]; linarith
  · norm_num [a,bN,d0,p,n,K,gate] at *
    linarith

theorem activity_error_small : activityError ≤ C0*gamma*Real.exp (C*H) ∧
    activityError < epsX := by
  have hg := gamma_bounds.2.2
  have hp := gamma_pos
  have he := Real.exp_pos (C*H)
  have hc : 0 < 8*C0*Real.exp (C*H) := by dsimp [C0,H,n]; positivity
  have hgb := (le_div_iff₀ hc).mp hg
  have hb : 2*gamma+4*bN+2*H*n*(3*a+n*gamma) ≤ C0*gamma := by
    norm_num [bN,d0,p,H,n,a,C0] at *
    linarith
  have hh : activityError ≤ C0*gamma*Real.exp (C*H) :=
    mul_le_mul_of_nonneg_right hb he.le
  refine ⟨hh,hh.trans_lt ?_⟩
  have hx : 0 < epsX := by norm_num [epsX]
  nlinarith

/-- The conservative printed 4*360 bill is preserved, even though the
single-pair union bound has a smaller factor. No source is silently removed. -/
theorem printed_noise_bill : 4*360*Real.exp (-bN^2/(2*noise^2*Htot)) = zeta := by
  have hh := Htot_pos
  have hb := bN_pos
  have hz : 0 < zeta := by norm_num [zeta]
  have hl : 0 < Real.log (1440/zeta) := Real.log_pos (by norm_num [zeta])
  have hs : 0 < 2*Htot*Real.log (1440/zeta) := by positivity
  have hr := Real.sq_sqrt hs.le
  have hn : noise^2 = bN^2/(2*Htot*Real.log (1440/zeta)) := by
    dsimp [noise]
    rw [div_pow,hr]
  have ht : -bN^2/(2*noise^2*Htot) = -Real.log (1440/zeta) := by
    rw [hn]
    field_simp
  rw [ht,Real.exp_neg,Real.exp_log (div_pos (by norm_num) hz)]
  field_simp
  norm_num

end
end MindFormal.OverlapSource
