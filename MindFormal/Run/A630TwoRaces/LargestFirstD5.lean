import MindFormal.Run.A630TwoRaces.Quiet
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {P : Prefix.Parameters E a H}

namespace FiniteData
variable (C : FiniteData P)

/-- E4's deterministic write, trace and received-stream allowance. For
the printed fixed input its first, Du*du, term is zero. -/
def d5A0 : ℝ := C.LT * (C.Du * C.du + (H : ℝ) *
  (C.Dv * C.Kv + C.LR * C.lam * P.Xr + (N a : ℝ) * C.KW))
def d5A1 : ℝ := 2 + C.LT * (C.Dv + (N a : ℝ))

omit [Finite J] in
theorem d5_error {m : ℝ}
    (hA : C.d5A0 < m * Real.exp (-(E.observed.member a).activity.ν * C.LW * H))
    (hb : (C.b : ℝ) ≤
      (m * Real.exp (-(E.observed.member a).activity.ν * C.LW * H) - C.d5A0) /
        (2 * C.d5A1)) : C.Ex 0 < m := by
  have hLT : 0 ≤ C.LT := by
    have := (E.observed.member a).activity.σ_pos
    unfold LT
    positivity
  have hA1 : 0 < C.d5A1 := by unfold d5A1; positivity
  have hbudget := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hA1)).mp hb
  have he : C.d5A0 + C.d5A1 * C.b <
      m * Real.exp (-(E.observed.member a).activity.ν * C.LW * H) := by nlinarith
  have hh := mul_lt_mul_of_pos_right he
    (Real.exp_pos ((E.observed.member a).activity.ν * C.LW * H))
  have hp : Real.exp (-(E.observed.member a).activity.ν * C.LW * H) *
      Real.exp ((E.observed.member a).activity.ν * C.LW * H) = 1 := by
    rw [← Real.exp_add]
    rw [show -(E.observed.member a).activity.ν * C.LW * H +
      (E.observed.member a).activity.ν * C.LW * H = 0 by ring,Real.exp_zero]
  have hm : m * Real.exp (-(E.observed.member a).activity.ν * C.LW * H) *
      Real.exp ((E.observed.member a).activity.ν * C.LW * H) = m := by
    calc
      _ = m * (Real.exp (-(E.observed.member a).activity.ν * C.LW * H) *
          Real.exp ((E.observed.member a).activity.ν * C.LW * H)) := by ring
      _ = m := by rw [hp,mul_one]
  rw [hm] at hh
  convert hh using 1
  dsimp [Ex,Q,Ev,EW,Er,d5A0,d5A1]
  ring

/-- D3 and D4 imply the native first label on the original F1 event.
The common strictly increasing activity read is retained, and absence of
native focus is derived from its deterministic finite-run margins. -/
theorem d5_probability (Q : Prefix.Noise P) {Yx Yv : ℝ}
    (hYx : 0 ≤ Yx) (hYv : 0 ≤ Yv) (hY : AttentionControl P Yx Yv)
    (hq : C.QuietMargins Yx Yv) (o : ℝ≥0 → ℝ) (ho : StrictMono o)
    (hread : ∀ (v : Fin (n a) → V a → ℝ) (x : ℝ≥0),
      readAtValue (E.observed.member a).reads.output v x = o x)
    {h m : ℝ} (hm : 0 < m) (hmh : m < h)
    (hbar : (E.observed.member a).reads.actionBar = o h.toNNReal)
    (hA : C.d5A0 < m * Real.exp (-(E.observed.member a).activity.ν * C.LW * H))
    (hb : (C.b : ℝ) ≤
      (m * Real.exp (-(E.observed.member a).activity.ν * C.LW * H) - C.d5A0) /
        (2 * C.d5A1)) (w : Fin (N a))
    (hout : (E.observed.member a).reads.outputs w = true)
    (hdeadline : h + m ≤ C.reference H w)
    (hrivals : ∀ t ∈ Icc 0 (H : ℝ), ∀ j, j ≠ w →
      (E.observed.member a).reads.outputs j = true → C.reference t j ≤ h - m) :
    1 - Q.failure ≤ μ.real (C.winner w) := by
  have he := C.d5_error hA hb
  have hO : OutputValueControl P 0 := by
    intro i x _ v _
    rw [hread,hread,sub_self,abs_zero,zero_mul]
  apply C.winner_probability (C.quietControl hYx hYv hY hq) (by norm_num) hO w hout
    (Q := Q)
  · change (E.observed.member a).reads.actionBar < C.lowerScore 0 0 0 H w
    rw [hbar,lowerScore,hread,zero_mul,sub_zero]
    apply ho
    apply (Real.toNNReal_lt_toNNReal_iff_of_nonneg (hm.trans hmh).le).mpr
    dsimp [lowerActivity]
    have hh : h < C.reference H w + 0 - C.Ex 0 := by linarith
    exact hh.trans_le (le_max_right _ _)
  · intro t ht j hj houtj
    change C.upperScore 0 0 0 t j < (E.observed.member a).reads.actionBar
    rw [hbar,upperScore,hread,zero_mul,add_zero]
    apply ho
    apply (Real.toNNReal_lt_toNNReal_iff (hm.trans hmh)).mpr
    dsimp [upperActivity]
    apply max_lt (hm.trans hmh)
    have hh := hrivals t ht j hj houtj
    linarith

end FiniteData
end
end MindFormal.A630TwoRaces
