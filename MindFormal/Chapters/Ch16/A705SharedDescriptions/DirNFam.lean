import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirGFam
import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirGN
import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirGauss

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 19.29.38: the noise variant. Both minds read their action as activity plus their value of kind
1, act at `91/2000`, learn values at rates `(1,2)/100` and `(2,1)/100`, and load each value
coordinate `10⁶` times as heavily as the others. A value changes by at most `D` through `25/4`
while its innovation stays small, so at small noise no mind acts by `25/4`; at noise `10⁻⁹` a mind
with its bit acts on its own content by `25/4` whenever its value source has risen enough. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A630TwoRaces CountableContinuationRepair
  CountableScopeRepair PairChain
open scoped NNReal ENNReal

/-- The noise variant's parameters. -/
def nParams : DirParams := ⟨1 / 100, 1, 1, 1 / 1000, 1, 1, 1 / 100000, 91 / 2000, 10 ^ 6⟩

theorem nData_admissible (a : Bool) : (dirData nParams a).Admissible := by
  cases a <;> decide +kernel

/-- The noise variant's pair. -/
def nFam : PairFamily := ⟨fun a ↦ dirData nParams a, nData_admissible, fun _ ↦ rfl, false⟩

theorem nMatch : GMatch nParams GN.C.K := ⟨rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩

/-- The noise variant's extra margins, decided by the kernel. -/
def NMargins : Prop :=
  (∀ st ∈ GN.C.train, ∀ i, st.P.Xh i ≤ 3 / 125) ∧ (∀ i, GN.C.PB1.Xh i ≤ 3 / 125 ∧ GN.C.PB2.Xh i ≤ 3 / 125) ∧
  (∀ i, GN.C.Pon.Xh i ≤ 1 / 20 ∧ GN.C.Poff.Xh i ≤ 1 / 20) ∧
  3 / 125 + 1 / 70 < (91 / 2000 : ℚ) ∧ GN.C.Pon.Xh 1 + 1 / 70 < 91 / 2000 ∧ GN.C.Pon.Xh 2 + 1 / 70 < 91 / 2000 ∧
  (∀ i, GN.C.Poff.Xh i + 1 / 70 < 91 / 2000) ∧
  PairPhase.Th GN.C.Pon 0 - (PairPhase.Th GN.C.Pon 0 - GN.C.Sq.mh 0) * (497870 / 10 ^ 7) + 2 * PairPhase.pw +
    4 / 10 ^ 5 + 1 / 10 ^ 6 < 91 / 2000 ∧
  GN.C.Sq.mh 0 ≤ PairPhase.Th GN.C.Pon 0 ∧ GN.C.Sq.ml 0 ≤ PairPhase.Tl GN.C.Pon 0 ∧
  (91 / 2000 : ℚ) - (PairPhase.Tl GN.C.Pon 0 - (497871 / 10 ^ 7) * (PairPhase.Tl GN.C.Pon 0 - GN.C.Sq.ml 0) -
    2 * PairPhase.pw) + 16 / 10 ^ 5 ≤ 6 / 10000 ∧
  1 / 100000 ≤ GN.C.S3b.ml 2 - 2 * PairPhase.pw ∧ GN.C.S3o.mh 2 + 2 * PairPhase.pw < 1 / 100000 ∧
  GN.C.S3f.mh 2 + 2 * PairPhase.pw < 1 / 100000 ∧ (∀ i, S0.mh i ≤ 3 / 125)

instance : Decidable NMargins := by unfold NMargins; infer_instance

theorem nMargins : NMargins := by decide +kernel

theorem exp_e3 : ((497870 / 10 ^ 7 : ℚ) : ℝ) ≤ Real.exp (-3) ∧ Real.exp (-3) ≤ ((497871 / 10 ^ 7 : ℚ) : ℝ) := by
  have h := exp_neg_nat_bounds 3
  norm_num at h ⊢; constructor <;> linarith [h.1, h.2]

/-- A crude bound on every value less its innovation through `T`, from bounded activities and
inputs, zero starting traces and small value innovations. -/
theorem value_crude {Pm : DirParams} {k : Bool} {hk : (dirData Pm k).Admissible}
    (G : SharpPath 3 2 Unit Unit) (hG : G.data = (dirData Pm k).drift hk)
    {T X U pv V D eb : ℝ} (hX0 : 0 ≤ X) (htau : 0 < (Pm.tau : ℝ))
    (hx : ∀ s ∈ Icc (0 : ℝ) T, ∀ j, mindActivity (G.state s) j ≤ X)
    (hr0 : ∀ j, mindTrace (G.state 0) j () ≤ X)
    (hu : ∀ s ∈ Icc (0 : ℝ) T, ∀ i, G.input s i ≤ U)
    (hξ : ∀ s ∈ Icc (0 : ℝ) T, ∀ j b, |G.driver s.toNNReal (.inr (.inr (.inl (j, b, ()))))| ≤ pv)
    (hv0 : ∀ j b, vdet G b j 0 = 0) (hη : ∀ b, |((dirData Pm k).drift hk).η b| ≤ eb) (heb : 0 ≤ eb)
    (hD0 : 0 ≤ D) (hV : D + pv < V) (hD : T * (X * eb * (U / 10 + 3 * ((8 * X + X / Pm.tau) * V))) ≤ D) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ j b, |vdet G b j t| ≤ D := by
  have hr : ∀ s ∈ Icc (0 : ℝ) T, ∀ j, mindTrace (G.state s) j () ≤ X := fun s hs j ↦
    trace_upper_of G le_rfl hs.1 j () (hr0 j) (fun s' hs' ↦ hx s' ⟨hs'.1, hs'.2.trans hs.2⟩ j)
  have hres (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (hbox : ∀ j b, |mindValue (G.state s) j b ()| ≤ V) (b : Fin 2) :
      |assembledResidual G.data (G.input s) (G.state s) () b| ≤ U / 10 + 3 * ((8 * X + X / Pm.tau) * V) := by
    rw [hG, dir_residual _ _ _ _ _ (fun i l ↦ (G.physical s).2 i l)]
    have hA (j : Fin 3) : |8 * (mindActivity (G.state s) j - mindTrace (G.state s) j ()) -
        mindTrace (G.state s) j () / Pm.tau| ≤ 8 * X + X / Pm.tau := by
      have hx0 := (G.physical s).1 j
      have hr0' := (G.physical s).2 j ()
      have h1 := hx s hs j
      have h2 := hr s hs j
      have hd : mindTrace (G.state s) j () / Pm.tau ≤ X / Pm.tau := div_le_div_of_nonneg_right h2 htau.le
      have hd0 : 0 ≤ mindTrace (G.state s) j () / Pm.tau := div_nonneg hr0' htau.le
      rw [abs_le]; constructor <;> nlinarith
    have hterm (j : Fin 3) : |(8 * (mindActivity (G.state s) j - mindTrace (G.state s) j ()) -
        mindTrace (G.state s) j () / Pm.tau) * mindValue (G.state s) j b ()| ≤ (8 * X + X / Pm.tau) * V := by
      rw [abs_mul]; exact mul_le_mul (hA j) (hbox j b) (abs_nonneg _) (by positivity)
    have hub : |G.input s ⟨b.val, by omega⟩ / 10| ≤ U / 10 := by
      rw [abs_div, abs_of_nonneg (G.input_nonneg s _)]
      have := hu s hs ⟨b.val, by omega⟩
      norm_num; linarith
    have hsum := Finset.abs_sum_le_sum_abs (fun j : Fin 3 ↦ (8 * (mindActivity (G.state s) j - mindTrace (G.state s) j ()) -
      mindTrace (G.state s) j () / Pm.tau) * mindValue (G.state s) j b ()) Finset.univ
    simp only [Fin.sum_univ_three] at hsum ⊢
    have := abs_add_le (G.input s ⟨b.val, by omega⟩ / 10) ((8 * (mindActivity (G.state s) 0 - mindTrace (G.state s) 0 ()) -
      mindTrace (G.state s) 0 () / Pm.tau) * mindValue (G.state s) 0 b () + (8 * (mindActivity (G.state s) 1 - mindTrace (G.state s) 1 ()) -
      mindTrace (G.state s) 1 () / Pm.tau) * mindValue (G.state s) 1 b () + (8 * (mindActivity (G.state s) 2 - mindTrace (G.state s) 2 ()) -
      mindTrace (G.state s) 2 () / Pm.tau) * mindValue (G.state s) 2 b ())
    linarith [hterm 0, hterm 1, hterm 2]
  have hdrift (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (hbox : ∀ j b, |mindValue (G.state s) j b ()| ≤ V) (j : Fin 3) (b : Fin 2) :
      |assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inr (.inr (.inl (j, b, ()))))| ≤
        X * eb * (U / 10 + 3 * ((8 * X + X / Pm.tau) * V)) := by
    have h := hres s hs hbox b
    rw [hG] at h ⊢
    rw [dir_value_drift, abs_mul, abs_mul, abs_of_nonneg ((G.physical s).2 j ())]
    exact mul_le_mul (mul_le_mul (hr s hs j) (hη b) (abs_nonneg _) hX0) h (abs_nonneg _) (mul_nonneg hX0 heb)
  let Q : ℝ → Prop := fun s ↦ ∀ j b, |mindValue (G.state s) j b ()| < V
  have hQc : IsClosed {s | ¬ Q s} := by
    have hQo : IsOpen {s | Q s} := by
      have : {s | Q s} = ⋂ j : Fin 3, ⋂ b : Fin 2, {s | |mindValue (G.state s) j b ()| < V} := by
        ext s; simp [Q]
      rw [this]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun b ↦
        isOpen_lt (continuous_abs.comp ((continuous_apply _).comp G.state.continuous)) continuous_const
    have := hQo.isClosed_compl
    rwa [Set.compl_ofPred] at this
  have hkey : ∀ σ ∈ Icc (0 : ℝ) T, (∀ s ∈ Ico (0 : ℝ) σ, Q s) → ∀ j b, |vdet G b j σ| ≤ D := by
    intro σ hσ hQ j b
    have hinc := G.increment (.inr (.inr (.inl (j, b, ())))) rfl le_rfl hσ.1
    have hint := G.drift_integrable (.inr (.inr (.inl (j, b, ())))) le_rfl hσ.1
    have hvi : vdet G b j σ - vdet G b j 0 = ∫ s in (0 : ℝ)..σ,
        assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inr (.inr (.inl (j, b, ())))) := by
      simp only [vdet, mindValue]; linarith
    have hb : ∀ s ∈ Ioo (0 : ℝ) σ, |assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
        (.inr (.inr (.inl (j, b, ()))))| ≤ X * eb * (U / 10 + 3 * ((8 * X + X / Pm.tau) * V)) := fun s hs ↦
      hdrift s ⟨hs.1.le, hs.2.le.trans hσ.2⟩ (fun j b ↦ (hQ s ⟨hs.1.le, hs.2⟩ j b).le) j b
    have hlo := intervalIntegral.integral_mono_on_of_le_Ioo hσ.1 intervalIntegrable_const hint
      (fun s hs ↦ (abs_le.mp (hb s hs)).1)
    have hhi := intervalIntegral.integral_mono_on_of_le_Ioo hσ.1 hint intervalIntegrable_const
      (fun s hs ↦ (abs_le.mp (hb s hs)).2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
    rw [hv0 j b, sub_zero] at hvi
    rcases eq_or_lt_of_le hσ.1 with h0 | hpos
    · rw [hvi, ← h0, intervalIntegral.integral_same, abs_zero]; exact hD0
    · have hC : 0 ≤ X * eb * (U / 10 + 3 * ((8 * X + X / Pm.tau) * V)) :=
        (abs_nonneg _).trans (hb (σ / 2) ⟨by linarith, by linarith⟩)
      have hσT : (σ - 0) * (X * eb * (U / 10 + 3 * ((8 * X + X / Pm.tau) * V))) ≤ D := by
        have := mul_le_mul_of_nonneg_right hσ.2 hC
        linarith
      rw [abs_le, hvi]
      constructor <;> nlinarith
  have hQall : ∀ s ∈ Icc (0 : ℝ) T, Q s := by
    apply bootstrap_Icc Q hQc
    intro σ hσ hbefore j b
    have hv := hkey σ hσ hbefore j b
    have hd := hξ σ hσ j b
    have : mindValue (G.state σ) j b () = vdet G b j σ + G.driver σ.toNNReal (.inr (.inr (.inl (j, b, ())))) := by
      simp only [vdet, mindValue]; ring
    rw [this]
    calc _ ≤ |vdet G b j σ| + |G.driver σ.toNNReal (.inr (.inr (.inl (j, b, ()))))| := abs_add_le _ _
      _ < V := by linarith
  intro t ht j b
  exact hkey t ht (fun s hs ↦ hQall s ⟨hs.1, hs.2.le.trans ht.2⟩) j b

end
end MindFormal.A705SharedDescriptions
