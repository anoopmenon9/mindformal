import MindFormal.Equations.CompanionNoisePilot.Completion
set_option linter.style.header false

/-! 04.30's responsive witness family: two contents (receiver 0, cue 1),
scalar value at one horizon, one trace each, ν=λ=τ=σ=1, g=1/5, β=1/2,
c(r)=r, k(δ)=δ, ψ(z)=[z]₊, zero residue, D(u,q,v)=u+q/100 and the
responsive gain M(z)=1+z/(1+z). The complete drift is written out at
zero input: II's full two-term writer times the shared gain of III's
complete surprise, III's identity response, D4, and I's bounded target. -/

namespace MindFormal.A908NativePairs
noncomputable section
open MindFormal.CompanionNoisePilot

abbrev RespState := MindState (Fin 2) 1 Unit Unit
abbrev RespIndex := CoordinateIndex (Fin 2) 1 Unit Unit

/-- M(z)=1+z/(1+z): positive, bounded, non-decreasing on z ≥ 0. -/
def respGain (z : Unit → Fin 1 → ℝ) : ℝ := 1 + z () 0 / (1 + z () 0)

/-- The responsive witness family's complete coefficient data. -/
def respData : MindDriftData (Fin 2) 1 Unit Unit where
  activity := pilotActivity (1 / 5) (by norm_num) (by norm_num)
  transform := pilotTransform
  β := 1 / 2
  η _ := 1
  τ _ := 1
  rate _ := 1
  drive u q _ := u + 1 / 100 * q
  residue _ := 0
  presence r := r ()
  presenceDerivative _ _ := 1
  reward u _ := u 0
  response δ := δ
  gain := respGain

/-- III's complete surprise at zero input: Σ_j (dC_j/dt - C_j/τ) v_j. -/
def respDelta (s : RespState) : ℝ :=
  (mindActivity s 0 - 2 * mindTrace s 0 ()) * mindValue s 0 0 () +
    (mindActivity s 1 - 2 * mindTrace s 1 ()) * mindValue s 1 0 ()

theorem resp_residual (s : RespState) (a : Unit) (b : Fin 1) :
    assembledResidual respData 0 s a b = respDelta s := by
  have hb : b = 0 := Subsingleton.elim _ _
  subst hb
  simp [assembledResidual, respData, assembledPresenceRate, respDelta, Fin.sum_univ_two]
  ring

theorem resp_gain_eq (s : RespState) :
    respData.gain (fun a b ↦ |assembledResidual respData 0 s a b|) =
      1 + |respDelta s| / (1 + |respDelta s|) := by
  simp only [resp_residual]; rfl

/-- II's complete writer per unit gain, receiver a, sender b. -/
def respG (s : RespState) (q : Fin 2 → ℝ) (a b : Fin 2) : ℝ :=
  1 / 2 * mindTrace s b () * (1 / 100 * q a -
      (mindRelation s a 0 * mindActivity s 0 + mindRelation s a 1 * mindActivity s 1)) +
    1 / 2 * mindActivity s a * (mindTrace s b () - mindRelation s a b)

theorem resp_writer (s : RespState) (q : Fin 2 → ℝ) (a b : Fin 2) :
    assembledDrift respData 0 q s (.inl (a, b)) =
      respG s q a b * (1 + |respDelta s| / (1 + |respDelta s|)) := by
  rw [← resp_gain_eq]
  simp only [assembledDrift, Sum.elim_inl, respG, Fin.sum_univ_two, Pi.zero_apply]
  simp only [respData]
  ring

theorem resp_value (s : RespState) (q : Fin 2 → ℝ) (a : Fin 2) :
    assembledDrift respData 0 q s (.inr (.inr (.inl (a, 0, ())))) =
      mindTrace s a () * respDelta s := by
  simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl]
  change respData.presence (mindTrace s a) * respData.η 0 * (assembledResidual respData 0 s () 0)
      = _
  rw [resp_residual]
  simp [respData]

theorem resp_trace (s : RespState) (q : Fin 2 → ℝ) (a : Fin 2) :
    assembledDrift respData 0 q s (.inr (.inr (.inr (a, ())))) =
      mindActivity s a - mindTrace s a () := by
  simp [assembledDrift, respData]

theorem resp_activity_bound (s : RespState) (q : Fin 2 → ℝ) (a : Fin 2)
    (hx : 0 ≤ mindActivity s a) (hx1 : mindActivity s a ≤ 1) :
    |assembledDrift respData 0 q s (.inr (.inl a))| ≤ 1 := by
  have hT := assembledTarget_bounds respData 0 q s a
  have hg : respData.activity.g = 1 / 5 := rfl
  have hν : respData.activity.ν = 1 := rfl
  simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, hν, one_mul, hg]
  rw [hg] at hT
  rw [abs_le]; constructor <;> linarith [hT.1, hT.2]

/-- The coarse box: every link at most 1+1/1000 in size, activities and
traces in [0,51/100], values at most 201/100 in size. -/
structure RespCoarse (s : RespState) : Prop where
  W : ∀ a b, |mindRelation s a b| ≤ 1 + 1 / 1000
  x : ∀ a, 0 ≤ mindActivity s a ∧ mindActivity s a ≤ 51 / 100
  r : ∀ a, 0 ≤ mindTrace s a () ∧ mindTrace s a () ≤ 51 / 100
  v : ∀ a, |mindValue s a 0 ()| ≤ 201 / 100

theorem resp_cases (P : RespIndex → Prop) (hW : ∀ a b, P (.inl (a, b))) (hx : ∀ a, P (.inr (.inl
    a)))
    (hv : ∀ a, P (.inr (.inr (.inl (a, 0, ()))))) (hr : ∀ a, P (.inr (.inr (.inr (a, ())))))
    (c : RespIndex) : P c := by
  rcases c with ⟨a, b⟩ | a | ⟨a, k, u⟩ | ⟨a, l⟩
  · exact hW a b
  · exact hx a
  · have hk : k = 0 := Subsingleton.elim _ _
    subst hk; cases u; exact hv a
  · cases l; exact hr a

theorem resp_delta_coarse {s : RespState} (B : RespCoarse s) : |respDelta s| ≤ 5 := by
  unfold respDelta
  obtain ⟨h0, h0'⟩ := B.x 0; obtain ⟨h1, h1'⟩ := B.x 1
  obtain ⟨r0, r0'⟩ := B.r 0; obtain ⟨r1, r1'⟩ := B.r 1
  have v0 := B.v 0; have v1 := B.v 1
  have e0 : |mindActivity s 0 - 2 * mindTrace s 0 ()| ≤ 51 / 50 := by
    rw [abs_le]; constructor <;> linarith
  have e1 : |mindActivity s 1 - 2 * mindTrace s 1 ()| ≤ 51 / 50 := by
    rw [abs_le]; constructor <;> linarith
  calc _ ≤ |(mindActivity s 0 - 2 * mindTrace s 0 ()) * mindValue s 0 0 ()| +
        |(mindActivity s 1 - 2 * mindTrace s 1 ()) * mindValue s 1 0 ()| := abs_add_le _ _
    _ ≤ 51 / 50 * (201 / 100) + 51 / 50 * (201 / 100) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul e0 v0 (abs_nonneg _) (by norm_num))
          (mul_le_mul e1 v1 (abs_nonneg _) (by norm_num))
    _ ≤ 5 := by norm_num

/-- On the coarse box every complete drift coordinate is at most 3 in size,
for either value of each native pulse. -/
theorem resp_drift_coarse {s : RespState} (B : RespCoarse s) {q : Fin 2 → ℝ}
    (hq : ∀ a, q a ∈ ({0, 1} : Set ℝ)) (c : RespIndex) :
    |assembledDrift respData 0 q s c| ≤ 3 := by
  revert c
  apply resp_cases
  · intro a b
    rw [resp_writer]
    have hq0 : 0 ≤ q a ∧ q a ≤ 1 := by rcases hq a with h | h <;> simp_all
    have hG : |respG s q a b| ≤ 1 := by
      unfold respG
      have hxa := B.x a; have hrb := B.r b
      have hW0 := abs_le.mp (B.W a 0); have hW1 := abs_le.mp (B.W a 1)
      have hWab := abs_le.mp (B.W a b)
      have hx0 := B.x 0; have hx1 := B.x 1
      have hp0 : |mindRelation s a 0 * mindActivity s 0| ≤ 52 / 100 := by
        rw [abs_mul, abs_of_nonneg hx0.1]
        have := mul_le_mul (B.W a 0) hx0.2 hx0.1 (by norm_num)
        linarith
      have hp1 : |mindRelation s a 1 * mindActivity s 1| ≤ 52 / 100 := by
        rw [abs_mul, abs_of_nonneg hx1.1]
        have := mul_le_mul (B.W a 1) hx1.2 hx1.1 (by norm_num)
        linarith
      have hin : |1 / 100 * q a - (mindRelation s a 0 * mindActivity s 0 +
          mindRelation s a 1 * mindActivity s 1)| ≤ 21 / 20 := by
        have := abs_add_le (mindRelation s a 0 * mindActivity s 0)
          (mindRelation s a 1 * mindActivity s 1)
        have := abs_sub (1 / 100 * q a) (mindRelation s a 0 * mindActivity s 0 +
          mindRelation s a 1 * mindActivity s 1)
        have : |1 / 100 * q a| ≤ 1 / 100 := by
          rw [abs_of_nonneg (by linarith)]; linarith
        linarith
      have hin2 : |mindTrace s b () - mindRelation s a b| ≤ 152 / 100 := by
        rw [abs_le]; constructor <;> linarith
      have t1 : |1 / 2 * mindTrace s b () * (1 / 100 * q a -
          (mindRelation s a 0 * mindActivity s 0 + mindRelation s a 1 * mindActivity s 1))| ≤
          27 / 100 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          abs_of_nonneg hrb.1]
        nlinarith [abs_nonneg (1 / 100 * q a -
          (mindRelation s a 0 * mindActivity s 0 + mindRelation s a 1 * mindActivity s 1))]
      have t2 : |1 / 2 * mindActivity s a * (mindTrace s b () - mindRelation s a b)| ≤
          39 / 100 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          abs_of_nonneg hxa.1]
        nlinarith [abs_nonneg (mindTrace s b () - mindRelation s a b)]
      have := abs_add_le (1 / 2 * mindTrace s b () * (1 / 100 * q a -
          (mindRelation s a 0 * mindActivity s 0 + mindRelation s a 1 * mindActivity s 1)))
        (1 / 2 * mindActivity s a * (mindTrace s b () - mindRelation s a b))
      linarith
    have hM : |1 + |respDelta s| / (1 + |respDelta s|)| ≤ 2 := by
      have hd := abs_nonneg (respDelta s)
      have hf : |respDelta s| / (1 + |respDelta s|) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      rw [abs_of_nonneg (by positivity)]; linarith
    rw [abs_mul]
    nlinarith [abs_nonneg (respG s q a b), abs_nonneg (1 + |respDelta s| / (1 + |respDelta s|))]
  · intro a
    have := resp_activity_bound s q a (B.x a).1 ((B.x a).2.trans (by norm_num))
    linarith
  · intro a
    rw [resp_value, abs_mul, abs_of_nonneg (B.r a).1]
    have := resp_delta_coarse B
    nlinarith [(B.r a).2, abs_nonneg (respDelta s)]
  · intro a
    rw [resp_trace, abs_le]
    have := B.x a; have := B.r a
    constructor <;> linarith

end
end MindFormal.A908NativePairs
