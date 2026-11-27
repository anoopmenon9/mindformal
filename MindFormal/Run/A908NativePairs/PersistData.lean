import MindFormal.Run.A908NativePairs.ResponsiveData
set_option linter.style.header false

/-! 05.20's shared finite native witness family: two contents, scalar
value at one horizon, one trace each, ν=λ=τ=σ=1, g=1/10, β=1/2, c(r)=r,
k(δ)=δ, ψ(z)=[z]₊, zero residue, η=1/100000, constant gain 1/10000, and
a value-sensitive drive D(u,q,v)=u+q(1/2+v²/(1+v²)): non-decreasing in u,
greater when attended, non-decreasing and bounded in |v|, D(0,0,v)=0.
Its complete drift at zero input, the coarse box drift bounds, and the
attended/unattended target bounds on the box. -/

namespace MindFormal.A908NativePairs
noncomputable section
open MindFormal.CompanionNoisePilot

/-- The bounded, magnitude-increasing value term v²/(1+v²). -/
def persSal (v : ℝ) : ℝ := v ^ 2 / (1 + v ^ 2)

/-- The shared value-sensitive family's complete coefficient data. -/
def persData : MindDriftData (Fin 2) 1 Unit Unit where
  activity := pilotActivity (1 / 10) (by norm_num) (by norm_num)
  transform := pilotTransform
  β := 1 / 2
  η _ := 1 / 100000
  τ _ := 1
  rate _ := 1
  drive u q v := u + q * (1 / 2 + persSal (v 0 ()))
  residue _ := 0
  presence r := r ()
  presenceDerivative _ _ := 1
  reward u _ := u 0
  response δ := δ
  gain _ := 1 / 10000

theorem persSal_nonneg (v : ℝ) : 0 ≤ persSal v := by unfold persSal; positivity

theorem persSal_le_one (v : ℝ) : persSal v ≤ 1 := by
  unfold persSal; rw [div_le_one (by positivity)]; linarith

theorem persSal_near {v v₀ : ℝ} (hv₀ : |v₀| ≤ 3) (h : |v - v₀| ≤ 1 / 1000) :
    |persSal v - persSal v₀| ≤ 7 / 1000 := by
  unfold persSal
  have e : v ^ 2 / (1 + v ^ 2) - v₀ ^ 2 / (1 + v₀ ^ 2) =
      (v - v₀) * (v + v₀) / ((1 + v ^ 2) * (1 + v₀ ^ 2)) := by
    field_simp; ring
  have hDpos : 0 < (1 + v ^ 2) * (1 + v₀ ^ 2) := by positivity
  rw [e, abs_div, abs_of_pos hDpos, abs_mul]
  have hs : |v + v₀| ≤ 7 := by
    have := abs_le.mp h; have := abs_le.mp hv₀; rw [abs_le]; constructor <;> linarith
  have hd : 1 ≤ (1 + v ^ 2) * (1 + v₀ ^ 2) := by nlinarith [sq_nonneg v, sq_nonneg v₀]
  rw [div_le_iff₀ (by linarith)]
  have := mul_le_mul h hs (abs_nonneg _) (by norm_num)
  nlinarith [abs_nonneg (v - v₀), abs_nonneg (v + v₀)]

theorem pers_residual (s : RespState) (a : Unit) (b : Fin 1) :
    assembledResidual persData 0 s a b = respDelta s := by
  have hb : b = 0 := Subsingleton.elim _ _
  subst hb
  simp [assembledResidual, persData, assembledPresenceRate, respDelta, Fin.sum_univ_two]
  ring

/-- The attended drive of content a. -/
def persDrive (s : RespState) (q : Fin 2 → ℝ) (a : Fin 2) : ℝ :=
  q a * (1 / 2 + persSal (mindValue s a 0 ()))

/-- II's complete writer per unit gain, receiver a, sender b. -/
def persG (s : RespState) (q : Fin 2 → ℝ) (a b : Fin 2) : ℝ :=
  1 / 2 * mindTrace s b () * (persDrive s q a -
      (mindRelation s a 0 * mindActivity s 0 + mindRelation s a 1 * mindActivity s 1)) +
    1 / 2 * mindActivity s a * (mindTrace s b () - mindRelation s a b)

theorem pers_writer (s : RespState) (q : Fin 2 → ℝ) (a b : Fin 2) :
    assembledDrift persData 0 q s (.inl (a, b)) = persG s q a b * (1 / 10000) := by
  simp only [assembledDrift, Sum.elim_inl, persG, persDrive, Fin.sum_univ_two, Pi.zero_apply]
  simp only [persData]
  ring

theorem pers_value (s : RespState) (q : Fin 2 → ℝ) (a : Fin 2) :
    assembledDrift persData 0 q s (.inr (.inr (.inl (a, 0, ())))) =
      mindTrace s a () * (1 / 100000) * respDelta s := by
  simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl]
  change persData.presence (mindTrace s a) * persData.η 0 * (assembledResidual persData 0 s () 0)
      = _
  rw [pers_residual]
  simp [persData]

theorem pers_trace (s : RespState) (q : Fin 2 → ℝ) (a : Fin 2) :
    assembledDrift persData 0 q s (.inr (.inr (.inr (a, ())))) =
      mindActivity s a - mindTrace s a () := by
  simp [assembledDrift, persData]

/-- I's raw input of content a at zero input. -/
theorem pers_inputs (s : RespState) (q : Fin 2 → ℝ) (a : Fin 2) :
    assembledInputs persData 0 q s a = max (persDrive s q a +
      (mindRelation s a 0 * mindActivity s 0 + mindRelation s a 1 * mindActivity s 1)) 0 := by
  simp [assembledInputs, rawInput, persData, pilotTransform, persDrive, Fin.sum_univ_two]

/-- The box around a start: small links, values near their start,
activities and traces in [0,13/10], start values at most 3 in size. -/
structure PersBox (s s₀ : RespState) : Prop where
  W : ∀ a b, |mindRelation s a b| ≤ 1 / 1000
  v : ∀ a, |mindValue s a 0 () - mindValue s₀ a 0 ()| ≤ 1 / 1000
  x : ∀ a, 0 ≤ mindActivity s a ∧ mindActivity s a ≤ 13 / 10
  r : ∀ a, 0 ≤ mindTrace s a () ∧ mindTrace s a () ≤ 13 / 10
  v₀ : ∀ a, |mindValue s₀ a 0 ()| ≤ 3

theorem PersBox.prediction {s s₀ : RespState} (B : PersBox s s₀) (a : Fin 2) :
    |mindRelation s a 0 * mindActivity s 0 + mindRelation s a 1 * mindActivity s 1| ≤ 3 / 1000 := by
  have h0 : |mindRelation s a 0 * mindActivity s 0| ≤ 13 / 10000 := by
    rw [abs_mul, abs_of_nonneg (B.x 0).1]
    have := mul_le_mul (B.W a 0) (B.x 0).2 (B.x 0).1 (by norm_num); linarith
  have h1 : |mindRelation s a 1 * mindActivity s 1| ≤ 13 / 10000 := by
    rw [abs_mul, abs_of_nonneg (B.x 1).1]
    have := mul_le_mul (B.W a 1) (B.x 1).2 (B.x 1).1 (by norm_num); linarith
  have := abs_add_le (mindRelation s a 0 * mindActivity s 0) (mindRelation s a 1 * mindActivity s 1)
  linarith

theorem PersBox.value_bound {s s₀ : RespState} (B : PersBox s s₀) (a : Fin 2) :
    |mindValue s a 0 ()| ≤ 3001 / 1000 := by
  have := abs_sub_abs_le_abs_sub (mindValue s a 0 ()) (mindValue s₀ a 0 ())
  linarith [B.v a, B.v₀ a]

/-- On the box every link drift is at most 1/5000 and every value drift
at most 1/3000, for either value of each native pulse. -/
theorem pers_box_drift {s s₀ : RespState} (B : PersBox s s₀) {q : Fin 2 → ℝ}
    (hq : ∀ a, q a ∈ ({0, 1} : Set ℝ)) :
    (∀ a b, |assembledDrift persData 0 q s (.inl (a, b))| ≤ 1 / 5000) ∧
    (∀ a, |assembledDrift persData 0 q s (.inr (.inr (.inl (a, 0, ()))))| ≤ 1 / 3000) := by
  constructor
  · intro a b
    rw [pers_writer]
    have hq0 : 0 ≤ q a ∧ q a ≤ 1 := by rcases hq a with h | h <;> simp_all
    have hD : 0 ≤ persDrive s q a ∧ persDrive s q a ≤ 3 / 2 := by
      unfold persDrive
      have := persSal_nonneg (mindValue s a 0 ()); have := persSal_le_one (mindValue s a 0 ())
      constructor <;> nlinarith
    have hp := B.prediction a
    have hin : |persDrive s q a - (mindRelation s a 0 * mindActivity s 0 +
        mindRelation s a 1 * mindActivity s 1)| ≤ 151 / 100 := by
      have := abs_sub (persDrive s q a) (mindRelation s a 0 * mindActivity s 0 +
        mindRelation s a 1 * mindActivity s 1)
      rw [abs_of_nonneg hD.1] at this; linarith
    have hin2 : |mindTrace s b () - mindRelation s a b| ≤ 131 / 100 := by
      have := abs_le.mp (B.W a b); have := B.r b
      rw [abs_le]; constructor <;> linarith
    have t1 : |1 / 2 * mindTrace s b () * (persDrive s q a - (mindRelation s a 0 *
        mindActivity s 0 + mindRelation s a 1 * mindActivity s 1))| ≤ 99 / 100 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (B.r b).1]
      have := mul_le_mul (B.r b).2 hin (abs_nonneg _) (by norm_num); nlinarith
    have t2 : |1 / 2 * mindActivity s a * (mindTrace s b () - mindRelation s a b)| ≤ 86 / 100 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (B.x a).1]
      have := mul_le_mul (B.x a).2 hin2 (abs_nonneg _) (by norm_num); nlinarith
    have hG : |persG s q a b| ≤ 2 := by
      unfold persG
      have := abs_add_le (1 / 2 * mindTrace s b () * (persDrive s q a - (mindRelation s a 0 *
        mindActivity s 0 + mindRelation s a 1 * mindActivity s 1)))
        (1 / 2 * mindActivity s a * (mindTrace s b () - mindRelation s a b))
      linarith
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10000)]
    linarith
  · intro a
    rw [pers_value]
    have hδ : |respDelta s| ≤ 25 := by
      unfold respDelta
      have e0 : |mindActivity s 0 - 2 * mindTrace s 0 ()| ≤ 4 := by
        have := B.x 0; have := B.r 0; rw [abs_le]; constructor <;> linarith
      have e1 : |mindActivity s 1 - 2 * mindTrace s 1 ()| ≤ 4 := by
        have := B.x 1; have := B.r 1; rw [abs_le]; constructor <;> linarith
      have := abs_add_le ((mindActivity s 0 - 2 * mindTrace s 0 ()) * mindValue s 0 0 ())
        ((mindActivity s 1 - 2 * mindTrace s 1 ()) * mindValue s 1 0 ())
      rw [abs_mul, abs_mul] at this
      have m0 := mul_le_mul e0 (B.value_bound 0) (abs_nonneg _) (by norm_num)
      have m1 := mul_le_mul e1 (B.value_bound 1) (abs_nonneg _) (by norm_num)
      linarith
    rw [abs_mul, abs_mul, abs_of_nonneg (B.r a).1, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100000)]
    have := mul_le_mul (B.r a).2 hδ (abs_nonneg _) (by norm_num)
    nlinarith [abs_nonneg (respDelta s)]

/-- An unattended content's complete target is zero on the box. -/
theorem pers_target_off {s s₀ : RespState} (B : PersBox s s₀) {q : Fin 2 → ℝ}
    {j : Fin 2} (hj : q j = 0) :
    normalizedTarget persData.activity.σ persData.activity.g (assembledInputs persData 0 q s) j
        = 0 := by
  have hJ : ∀ a, 0 ≤ assembledInputs persData 0 q s a := fun a ↦ persData.transform.nonneg _
  have hjv : assembledInputs persData 0 q s j ≤ 3 / 1000 := by
    rw [pers_inputs]
    have := abs_le.mp (B.prediction j)
    apply max_le _ (by norm_num)
    simp only [persDrive, hj, zero_mul, zero_add]; linarith
  have hP : 1 ≤ pool persData.activity.σ (assembledInputs persData 0 q s) := by
    simp only [pool, Fin.sum_univ_two]
    have := hJ 0; have := hJ 1
    change 1 ≤ 1 + _
    linarith
  simp only [normalizedTarget]
  apply max_eq_right
  have hσ : persData.activity.g = 1 / 10 := rfl
  rw [hσ, sub_nonpos, div_le_iff₀ (by linarith)]
  nlinarith [hJ j]

/-- An attended content's complete target, its rival unattended: between
J₋/(1+J₋+3/1000)-g and J₊/(1+J₊)-g, J± = 1/2+S(v)±1/100. -/
theorem pers_target_on {s s₀ : RespState} (B : PersBox s s₀) {q : Fin 2 → ℝ}
    {i j : Fin 2} (hij : i ≠ j) (hi : q i = 1) (hj : q j = 0) :
    (1 / 2 + persSal (mindValue s₀ i 0 ()) - 1 / 100) /
        (1 + (1 / 2 + persSal (mindValue s₀ i 0 ()) - 1 / 100) + 3 / 1000) - 1 / 10 ≤
      normalizedTarget persData.activity.σ persData.activity.g (assembledInputs persData 0 q s) i ∧
    normalizedTarget persData.activity.σ persData.activity.g (assembledInputs persData 0 q s) i ≤
      (1 / 2 + persSal (mindValue s₀ i 0 ()) + 1 / 100) /
        (1 + (1 / 2 + persSal (mindValue s₀ i 0 ()) + 1 / 100)) - 1 / 10 := by
  have hS := persSal_near (B.v₀ i) (B.v i)
  have hS0 := persSal_nonneg (mindValue s₀ i 0 ())
  have hSa := abs_le.mp hS
  have hpi := abs_le.mp (B.prediction i)
  have hpj := abs_le.mp (B.prediction j)
  set Ji := assembledInputs persData 0 q s i with hJi
  set Jj := assembledInputs persData 0 q s j with hJj
  have hJi' : Ji = persDrive s q i + (mindRelation s i 0 * mindActivity s 0 +
      mindRelation s i 1 * mindActivity s 1) := by
    rw [hJi, pers_inputs, max_eq_left]
    simp only [persDrive, hi, one_mul]
    have := persSal_nonneg (mindValue s i 0 ()); linarith
  have hDi : persDrive s q i = 1 / 2 + persSal (mindValue s i 0 ()) := by
    simp [persDrive, hi]
  have hJj0 : 0 ≤ Jj := persData.transform.nonneg _
  have hJj1 : Jj ≤ 3 / 1000 := by
    rw [hJj, pers_inputs]
    apply max_le _ (by norm_num)
    simp only [persDrive, hj, zero_mul, zero_add]; linarith
  set S := persSal (mindValue s₀ i 0 ()) with hSdef
  have hlo : 1 / 2 + S - 1 / 100 ≤ Ji := by rw [hJi', hDi]; linarith
  have hhi : Ji ≤ 1 / 2 + S + 1 / 100 := by rw [hJi', hDi]; linarith
  have hpool : pool persData.activity.σ (assembledInputs persData 0 q s) = 1 + Ji + Jj := by
    simp only [pool, Fin.sum_univ_two]
    change 1 + _ = _
    fin_cases i <;> fin_cases j <;> simp_all <;> ring
  have hg : persData.activity.g = 1 / 10 := rfl
  have hJpos : 0 < 1 / 2 + S - 1 / 100 := by linarith
  have hfrac_lo : (1 / 2 + S - 1 / 100) / (1 + (1 / 2 + S - 1 / 100) + 3 / 1000) ≤
      Ji / (1 + Ji + Jj) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hfrac_hi : Ji / (1 + Ji + Jj) ≤ (1 / 2 + S + 1 / 100) / (1 + (1 / 2 + S + 1 / 100)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hpos : 0 ≤ Ji / (1 + Ji + Jj) - 1 / 10 := by
    have : (1 / 2 + S - 1 / 100) / (1 + (1 / 2 + S - 1 / 100) + 3 / 1000) ≥ 1 / 10 := by
      rw [ge_iff_le, le_div_iff₀ (by linarith)]; linarith
    linarith
  simp only [normalizedTarget, hpool, hg]
  rw [max_eq_left hpos]
  exact ⟨by linarith, by linarith⟩

end
end MindFormal.A908NativePairs
