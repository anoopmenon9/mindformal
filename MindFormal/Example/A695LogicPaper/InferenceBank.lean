import MindFormal.Example.A695LogicPaper.QueryChoice
import MindFormal.Example.A695LogicPaper.GroupParameters
import MindFormal.Tools.A695LogicPaper.InferenceDeadlines

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Inferences
noncomputable section
open A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped BigOperators NNReal

structure Bank (allow : ℝ) where
  v : ℝ
  v_pos : 0 < v
  v_small : v < 1
  deadlines : ∀ j : Fin 3,v/Real.sqrt (cut j) < 1 ∧
    ShortQuery.remainder (v/Real.sqrt (cut j)) < v^2/100000000
  C : TrainingRead generator occupancy
  sigma : C.P.activity.σ=100
  cutoff : C.P.activity.g=v^2/10000000000
  rate : C.P.rate=1
  input_rate : C.D.U=C.P.activity.ν
  fast_activity : C.P.activity.ν⁻¹ < 1/(1024*(5:ℝ)^3)
  amplitude_low : (1-C.P.activity.g)/2 < amplitude C.P C.D.U
  ceiling : learnedCeiling C.P generator occupancy C.D.U < 2
  positive : ∀ i j,0 < C.G i j
  gap : ∀ i j,|C.G i j-bindingRow generator occupancy
    (amplitude C.P C.D.U) C.P.rate i j| < 1/1000000
  read_error : continuationActivityError (N := 4) C.P C.J.M C.delta (C.J.Lq+C.J.H)
    C.J.Lq C.J.X C.J.K1 C.J.bq C.J.bw < v^2/10000000000
  raw_error : C.D.bx+C.J.bq < 1/(1024*(5:ℝ))
  price : C.price 10 < allow
  query_M : C.J.M=2
  query_K : C.J.K1=4
  query_X : C.J.X=3/2
  blank : C.J.Lq=1
  query_H : C.J.H=1
  activity_noise : C.D.bx=C.P.activity.ν⁻¹
  training_time : 1 < (C.T:ℝ)
  training_K : C.D.Kw=3
  training_X : C.D.X=3/2

theorem bank_exists {allow : ℝ} (ha : 0 < allow) : Nonempty (Bank allow) := by
  obtain ⟨v,hv,hv1,hdeadline⟩ := ShortQuery.finite_deadlines
    (by norm_num : (0:ℝ) < 1/100000000)
  let g := v^2/10000000000
  have hg : 0 < g := by dsimp [g]; positivity
  have hv2 : v^2 < 1 := by nlinarith
  have hg4 : g < 1/4 := by dsimp [g]; linarith
  let P := Grouped.baseParameters 100 g (by norm_num) hg (by linarith)
  obtain ⟨C,hs,hgC,hr,hU,hν,hA,hceil,hpos,hgap,herror,hraw,hprice,
      hM,hK,hX,hL,hH,hbx,hT,hKw,hDX⟩ := NativeRead.finite_query_choice P
    generator irreducible occupancy stationary occupancy_sum occupancy_pos
    hg4 (by norm_num [P,Grouped.baseParameters]) 10 (by norm_num) rate_cap
    (by norm_num : (0:ℝ) < 1/1000000)
    (show 0 < v^2/10000000000 by positivity)
    (by norm_num : (0:ℝ) < 1/(1024*(5:ℝ)^3))
    (by norm_num : (0:ℝ) < 1/(1024*(5:ℝ))) ha
  refine ⟨{
    v := v
    v_pos := hv
    v_small := hv1
    deadlines := ?_
    C := C
    sigma := hs
    cutoff := hgC
    rate := hr
    input_rate := hU
    fast_activity := hν
    amplitude_low := ?_
    ceiling := hceil
    positive := hpos
    gap := hgap
    read_error := herror
    raw_error := hraw
    price := hprice
    query_M := hM
    query_K := hK
    query_X := hX
    blank := hL
    query_H := hH
    activity_noise := hbx
    training_time := hT
    training_K := hKw
    training_X := hDX}⟩
  · intro j
    simpa only [div_eq_mul_inv,mul_comm,one_mul] using hdeadline j
  · simpa only [hgC] using hA

namespace Bank
variable {allow : ℝ} (A : Bank allow)

def alpha : ℝ := amplitude A.C.P A.C.D.U*A.v^2/800

theorem amplitude_bounds : 3/8 ≤ amplitude A.C.P A.C.D.U ∧
    amplitude A.C.P A.C.D.U ≤ 1 := by
  have hg : A.C.P.activity.g < 1/4 := by
    rw [A.cutoff]
    have h := A.v_small
    nlinarith [A.v_pos,sq_nonneg (A.v-1)]
  refine ⟨by linarith [A.amplitude_low],?_⟩
  have hu := A.C.D.U_pos.le
  unfold amplitude
  have hr := div_le_one_of_le₀
    (le_add_of_nonneg_left A.C.P.activity.σ_pos.le)
    (add_nonneg A.C.P.activity.σ_pos.le hu)
  linarith [A.C.P.activity.g_pos]

theorem alpha_pos : 0 < A.alpha := by
  unfold alpha
  exact div_pos (mul_pos (by linarith [(amplitude_bounds A).1])
    (sq_pos_of_pos A.v_pos)) (by norm_num)

theorem alpha_small : A.alpha ≤ 1/80 := by
  have hv2 : A.v^2 ≤ 1 := by nlinarith [A.v_pos,A.v_small]
  have hh := mul_le_mul (amplitude_bounds A).2 hv2 (sq_nonneg A.v) (by norm_num : (0:ℝ) ≤ 1)
  unfold alpha
  linarith

def duration (j : Fin 3) : ℝ := A.v/(A.C.P.activity.ν*Real.sqrt (cut j))

theorem duration_pos (j : Fin 3) : 0 < A.duration j := by
  unfold duration
  exact div_pos A.v_pos (mul_pos A.C.P.activity.ν_pos (Real.sqrt_pos.mpr (cut_pos j)))

theorem duration_scale (j : Fin 3) :
    A.C.P.activity.ν*A.duration j=A.v/Real.sqrt (cut j) := by
  unfold duration
  field_simp [A.C.P.activity.ν_pos.ne',
    (Real.sqrt_pos.mpr (cut_pos j)).ne']

theorem duration_le_one (j : Fin 3) : A.duration j ≤ 1 := by
  have hν : 1 ≤ A.C.P.activity.ν := by
    have hh := (inv_lt_inv₀ A.C.P.activity.ν_pos (by norm_num : (0:ℝ) < 1)).mp
      (A.fast_activity.trans_le (by norm_num))
    exact hh.le
  have hh := (A.deadlines j).1
  rw [← duration_scale A j] at hh
  nlinarith [duration_pos A j]

end Bank
end
end MindFormal.A695LogicPaper.Inferences
