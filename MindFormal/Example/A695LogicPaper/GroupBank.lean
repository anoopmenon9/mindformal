import MindFormal.Example.A695LogicPaper.GroupEvent
import MindFormal.Tools.A695LogicPaper.GroupBattery

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.Grouped
noncomputable section
open A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped NNReal BigOperators

/-- Parameters chosen before any presentation. The finite acquired bank
and its read error are outputs of the episode construction. -/
structure Bank (G J m : ℕ) [NeZero G] [NeZero J] (allow : ℝ) where
  fast : ℝ
  slow : ℝ
  fast_pos : 0 < fast
  slow_pos : 0 < slow
  C : TrainingRead (generator (G := G) (J := J) fast_pos slow_pos)
    (occupancy (G := G) (J := J))
  gamma : ℝ
  gamma_pos : 0 < gamma
  budgets : PrimitiveBudget (G := G) (J := J) m C.P.activity.σ C.P.activity.g gamma
  amplitude_low : (3/8:ℝ) ≤ amplitude C.P C.D.U
  amplitude_high : amplitude C.P C.D.U ≤ 1
  positive : ∀ i j,0 < C.G i j
  gap : ∀ i j,|C.G i j-amplitude C.P C.D.U*within (G := G) (J := J) i j| < gamma
  read_error : NativeRead.error C < bar (J := J) (amplitude C.P C.D.U) C.P.activity.σ m/16
  fast_activity : C.P.activity.ν⁻¹ < 1/(1024*((G*J:ℕ)+1:ℝ)^3)
  raw_error : C.D.bx+C.J.bq < 1/(1024*((G*J:ℕ)+1:ℝ))
  price : C.price ⟨fast+slow,by positivity⟩ < allow
  input_rate : C.D.U=C.P.activity.ν
  training_time : 1 < (C.T:ℝ)
  query_M : C.J.M=2
  query_K : C.J.K1=4
  query_X : C.J.X=3/2
  training_K : C.D.Kw=3

variable {G J : ℕ} [NeZero G] [NeZero J]

/-- All primitive choices are finite and positive, for an arbitrary
finite partition, word bound, and positive per-word failure allowance. -/
theorem bank_exists (m : ℕ) {allow : ℝ} (hallow : 0 < allow) :
    Nonempty (Bank G J m allow) := by
  obtain ⟨σ,g,γ,hσ,hg,hγ,B⟩ := finite_primitive_budget (G := G) (J := J) m
  obtain ⟨fast,slow,hf,hs,C,hCs,hCg,_,hU,hν,hA,hA1,hpositive,hgap,hread,hraw,
    hprice,hM,hK,hX,_,_,_,hT,hKw,_⟩ := finite_read_choice (G := G) (J := J) m hσ hg hγ B
      (by positivity : 0 < 1/(1024*((G*J:ℕ)+1:ℝ)^3))
      (by positivity : 0 < 1/(1024*((G*J:ℕ)+1:ℝ))) hallow
  refine ⟨⟨fast,slow,hf,hs,C,γ,hγ,?_,hA,hA1,hpositive,hgap,?_,hν,hraw,hprice,
    hU,hT,hM,hK,hX,hKw⟩⟩
  · rw [hCs,hCg]
    exact B
  · simpa only [hCs] using hread

namespace Bank
variable {m : ℕ} {allow : ℝ} (A : Bank G J m allow)

def alpha : ℝ := bar (J := J) (amplitude A.C.P A.C.D.U) A.C.P.activity.σ m

theorem alpha_pos : 0 < A.alpha := by
  have hA : 0 < amplitude A.C.P A.C.D.U := by linarith [A.amplitude_low]
  have hJ : 0 < (J:ℝ) := Nat.cast_pos.mpr (NeZero.pos J)
  have hσ := A.C.P.activity.σ_pos
  dsimp [alpha,bar]
  positivity

theorem alpha_small : A.alpha ≤ 1/(16*((G*J:ℕ)+1:ℝ)) := by
  have hJ : (1:ℝ) ≤ J := by exact_mod_cast NeZero.pos J
  have hs : (1:ℝ) ≤ (1+m:ℝ)^2 := by
    have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hσ := A.C.P.activity.σ_pos
  have hd : 0 < 2*(J:ℝ)*A.C.P.activity.σ*(1+m:ℝ)^2 := by positivity
  have htwo : 2*A.C.P.activity.σ ≤ 2*(J:ℝ)*A.C.P.activity.σ*(1+m:ℝ)^2 := by
    calc
      _ ≤ 2*(J:ℝ)*A.C.P.activity.σ := by nlinarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hs
  have hnum : amplitude A.C.P A.C.D.U*(16*((G*J:ℕ)+1:ℝ)) ≤
      16*((G*J:ℕ)+1:ℝ) :=
    mul_le_of_le_one_left (by positivity) A.amplitude_high
  dsimp [alpha,bar]
  apply (div_le_div_iff₀ hd (by positivity)).mpr
  nlinarith [A.budgets.sigma]

end Bank
end
end MindFormal.A695LogicPaper.Grouped
