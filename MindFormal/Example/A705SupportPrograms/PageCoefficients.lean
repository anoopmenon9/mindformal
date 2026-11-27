import MindFormal.Example.PageBankArithmetic
import MindFormal.Run.ScoreCorridor

set_option linter.style.header false
set_option linter.style.longLine false

/-! Instantaneous coefficient bounds for the PG3.1 controller (the bank's mind) at any state,
input and focus: the raw input, the normalized target, and II's relation drift, entry by entry,
with the full nonconstant gain, both writers and the whole prediction retained. -/
namespace MindFormal.A705SupportPrograms.Page
noncomputable section
open Set
open scoped BigOperators

variable {ς : ℝ} (hς : 0 < ς)

/-- The controller's coefficient data. -/
abbrev bankData (ς : ℝ) (hς : 0 < ς) : MindDriftData (Fin 3) 2 Unit Unit :=
  canonicalPresenceData (PageFamily.mind (PageBank.parameters ς hς)).drift

/-- Raw input lies between the received input plus the full prediction and that plus `.004`
(focus, both value elements and the residue). -/
theorem raw_bounds (z : MindState (Fin 3) 2 Unit Unit) (hz : PhysicalMindState z)
    (hr : ∀ i, mindTrace z i () ≤ 1) (u q : Fin 3 → ℝ) (hu : 0 ≤ u)
    (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (i : Fin 3) :
    u i + ∑ j, mindRelation z i j * mindActivity z j ≤ corridorRaw (bankData ς hς) u q z i ∧
      corridorRaw (bankData ς hς) u q z i ≤ u i + ∑ j, mindRelation z i j * mindActivity z j + 1 / 250 := by
  have hd := PageFamily.drive_bounds (show (0 : ℝ) ≤ 1 / 1000 by norm_num) (hu i) (hq i)
    (mindValue z i)
  have hr0 := hz.2 i ()
  change u i + _ ≤ PageFamily.drive (1 / 1000) (u i) (q i) (mindValue z i) +
      1 / 1000 * mindTrace z i () + ∑ j, mindRelation z i j * mindActivity z j ∧
    PageFamily.drive (1 / 1000) (u i) (q i) (mindValue z i) +
      1 / 1000 * mindTrace z i () + ∑ j, mindRelation z i j * mindActivity z j ≤ _
  constructor <;> nlinarith [hr i]

theorem inputs_eq (u q : Fin 3 → ℝ) (z : MindState (Fin 3) 2 Unit Unit) (i : Fin 3) :
    assembledInputs (bankData ς hς) u q z i = max (corridorRaw (bankData ς hς) u q z i) 0 := rfl

/-- A content whose transformed input is at most a tenth of the pool has zero target. -/
theorem target_zero_of (J : Fin 3 → ℝ) (hJ : 0 ≤ J) (i : Fin 3)
    (h : 10 * J i ≤ 1 + ∑ j, J j) : normalizedTarget 1 (1 / 10) J i = 0 := by
  have hp : 0 < pool 1 J := pool_pos 1 J one_pos hJ
  apply max_eq_right
  rw [sub_nonpos, div_le_iff₀ hp]
  change J i ≤ 1 / 10 * (1 + ∑ j, J j)
  linarith

/-- A content's target is at least its least share against the largest competing inputs. -/
theorem target_ge_of (J : Fin 3 → ℝ) (hJ : 0 ≤ J) (i : Fin 3) {lo R : ℝ} (hlo0 : 0 ≤ lo)
    (hlo : lo ≤ J i) (hR : ∑ j, J j - J i ≤ R) :
    lo / (1 + lo + R) - 1 / 10 ≤ normalizedTarget 1 (1 / 10) J i := by
  have hrest : 0 ≤ ∑ j, J j - J i := by
    have := Finset.single_le_sum (fun j _ ↦ hJ j) (Finset.mem_univ i); linarith
  have hR0 : 0 ≤ R := hrest.trans hR
  have hp : 0 < pool 1 J := pool_pos 1 J one_pos hJ
  refine le_trans ?_ (le_max_left _ _)
  have : lo / (1 + lo + R) ≤ J i / pool 1 J := by
    change lo / (1 + lo + R) ≤ J i / (1 + ∑ j, J j)
    rw [div_le_div_iff₀ (by linarith) (show (0 : ℝ) < 1 + ∑ j, J j from hp)]
    nlinarith
  linarith

/-- A content's target is at most its largest share against the least competing inputs. -/
theorem target_le_of (J : Fin 3 → ℝ) (hJ : 0 ≤ J) (i : Fin 3) {hi R : ℝ} (hhi0 : 0 ≤ hi)
    (hhi : J i ≤ hi) (hR : R ≤ ∑ j, J j - J i) (hR0 : 0 ≤ R) :
    normalizedTarget 1 (1 / 10) J i ≤ max (hi / (1 + hi + R) - 1 / 10) 0 := by
  have hp : 0 < pool 1 J := pool_pos 1 J one_pos hJ
  apply max_le_max _ le_rfl
  have : J i / pool 1 J ≤ hi / (1 + hi + R) := by
    change J i / (1 + ∑ j, J j) ≤ hi / (1 + hi + R)
    rw [div_le_div_iff₀ (show (0 : ℝ) < 1 + ∑ j, J j from hp) (by linarith)]
    nlinarith [hJ i]
  linarith

theorem presence_eq (r : Unit → ℝ) :
    (PageFamily.mind (PageBank.parameters ς hς)).drift.presence r = Saturation.ratio (r ()) := rfl

/-- II's relation drift, entry `(i,j)`, at the bank's coefficients: the absolute bound from the
sender's presence, the receiver's own row, its activity and the entry itself. -/
theorem drift_abs_le (z : MindState (Fin 3) 2 Unit Unit) (hz : PhysicalMindState z)
    (u q : Fin 3 → ℝ) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (i j : Fin 3)
    {Ui X Xi Cj Wrow Wij : ℝ} (hu : 0 ≤ u i ∧ u i ≤ Ui) (hx : ∀ l, mindActivity z l ≤ X)
    (hxi : mindActivity z i ≤ Xi) (hC : Saturation.ratio (mindTrace z j ()) ≤ Cj)
    (hrow : ∀ l, |mindRelation z i l| ≤ Wrow) (hWij : |mindRelation z i j| ≤ Wij) :
    |assembledDrift (bankData ς hς) u q z (.inl (i, j))| ≤
      (1 / 100) * ((1 / 100) * Cj * (Ui + 3 / 1000 + 3 * Wrow * X) + (99 / 100) * Xi * (Cj + Wij)) := by
  have hC0 := (Saturation.ratio_bounds (hz.2 j ())).1
  have hCj : 0 ≤ Cj := hC0.trans hC
  have hX : 0 ≤ X := (hz.1 i).trans (hx i)
  have hXi : 0 ≤ Xi := (hz.1 i).trans hxi
  have hW : 0 ≤ Wrow := (abs_nonneg _).trans (hrow i)
  have hpred : |∑ l, mindRelation z i l * mindActivity z l| ≤ 3 * Wrow * X := by
    calc _ ≤ ∑ l, |mindRelation z i l * mindActivity z l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin 3, Wrow * X := Finset.sum_le_sum fun l _ ↦ by
          rw [abs_mul, abs_of_nonneg (hz.1 l)]
          exact mul_le_mul (hrow l) (hx l) (hz.1 l) hW
      _ = _ := by simp; ring
  have hd := PageFamily.drive_bounds (show (0 : ℝ) ≤ 1 / 1000 by norm_num) hu.1 (hq i)
    (mindValue z i)
  have hg := PageFamily.gain_bounds (show (0 : ℝ) < 1 / 200 by norm_num)
    (fun a b ↦ |assembledResidual (bankData ς hς) u z a b|) (fun _ _ ↦ abs_nonneg _)
  change |((1 - 99 / 100) * Saturation.ratio (mindTrace z j ()) *
      (PageFamily.drive (1 / 1000) (u i) (q i) (mindValue z i) -
        ∑ l, mindRelation z i l * mindActivity z l) +
      99 / 100 * mindActivity z i * (Saturation.ratio (mindTrace z j ()) - mindRelation z i j)) *
    PageFamily.gain (1 / 200) (fun a b ↦ |assembledResidual (bankData ς hς) u z a b|)| ≤ _
  set M := PageFamily.gain (1 / 200) (fun a b ↦ |assembledResidual (bankData ς hς) u z a b|)
  set C := Saturation.ratio (mindTrace z j ())
  set e := PageFamily.drive (1 / 1000) (u i) (q i) (mindValue z i)
  set S := ∑ l, mindRelation z i l * mindActivity z l
  have hM : 0 < M := by linarith [hg.1]
  have h1 : |(1 - 99 / 100) * C * (e - S)| ≤ (1 / 100) * Cj * (Ui + 3 / 1000 + 3 * Wrow * X) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 99 / 100), abs_of_nonneg hC0]
    have : |e - S| ≤ Ui + 3 / 1000 + 3 * Wrow * X := by
      rw [abs_le] at hpred ⊢; constructor <;> linarith [hd.1, hd.2, hu.1, hu.2]
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hC (by norm_num : (0 : ℝ) ≤ 1 - 99 / 100))
      this (abs_nonneg _) (by positivity)
    linarith
  have h2 : |99 / 100 * mindActivity z i * (C - mindRelation z i j)| ≤ (99 / 100) * Xi * (Cj + Wij) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 99 / 100), abs_of_nonneg (hz.1 i)]
    have : |C - mindRelation z i j| ≤ Cj + Wij := (abs_sub _ _).trans (by
      rw [abs_of_nonneg hC0]; exact add_le_add hC hWij)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hxi (by norm_num)) this (abs_nonneg _) (by positivity)
  rw [abs_mul, abs_of_pos hM]
  have hsum := (abs_add_le _ _).trans (add_le_add h1 h2)
  have hb : 0 ≤ (1 / 100) * Cj * (Ui + 3 / 1000 + 3 * Wrow * X) + (99 / 100) * Xi * (Cj + Wij) :=
    (abs_nonneg _).trans hsum
  calc _ ≤ ((1 / 100) * Cj * (Ui + 3 / 1000 + 3 * Wrow * X) + (99 / 100) * Xi * (Cj + Wij)) * M :=
        mul_le_mul_of_nonneg_right hsum hM.le
    _ ≤ ((1 / 100) * Cj * (Ui + 3 / 1000 + 3 * Wrow * X) + (99 / 100) * Xi * (Cj + Wij)) * (1 / 100) :=
        mul_le_mul_of_nonneg_left (by linarith [hg.2]) hb
    _ = _ := by ring

/-- II's relation drift, entry `(i,j)`, from below, when the received input exceeds the whole
prediction: the gain is at least `.005` and the binding term is charged at its largest. -/
theorem drift_ge (z : MindState (Fin 3) 2 Unit Unit) (hz : PhysicalMindState z)
    (u q : Fin 3 → ℝ) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (i j : Fin 3)
    {Xi Clo Cup Wij : ℝ} (hu : 0 ≤ u i) (hxi : mindActivity z i ≤ Xi)
    (hClo : Clo ≤ Saturation.ratio (mindTrace z j ())) (hCup : Saturation.ratio (mindTrace z j ()) ≤ Cup)
    (hWij : |mindRelation z i j| ≤ Wij) (hClo0 : 0 ≤ Clo)
    (hS : ∑ l, mindRelation z i l * mindActivity z l ≤ u i) :
    (1 / 200) * (1 / 100) * Clo * (u i - ∑ l, mindRelation z i l * mindActivity z l) -
        (1 / 100) * (99 / 100) * Xi * (Cup + Wij) ≤ assembledDrift (bankData ς hς) u q z (.inl (i, j)) := by
  have hC0 := (Saturation.ratio_bounds (hz.2 j ())).1
  have hXi : 0 ≤ Xi := (hz.1 i).trans hxi
  have hd := PageFamily.drive_bounds (show (0 : ℝ) ≤ 1 / 1000 by norm_num) hu (hq i)
    (mindValue z i)
  have hg := PageFamily.gain_bounds (show (0 : ℝ) < 1 / 200 by norm_num)
    (fun a b ↦ |assembledResidual (bankData ς hς) u z a b|) (fun _ _ ↦ abs_nonneg _)
  change _ ≤ ((1 - 99 / 100) * Saturation.ratio (mindTrace z j ()) *
      (PageFamily.drive (1 / 1000) (u i) (q i) (mindValue z i) -
        ∑ l, mindRelation z i l * mindActivity z l) +
      99 / 100 * mindActivity z i * (Saturation.ratio (mindTrace z j ()) - mindRelation z i j)) *
    PageFamily.gain (1 / 200) (fun a b ↦ |assembledResidual (bankData ς hς) u z a b|)
  set M := PageFamily.gain (1 / 200) (fun a b ↦ |assembledResidual (bankData ς hς) u z a b|)
  set C := Saturation.ratio (mindTrace z j ())
  set e := PageFamily.drive (1 / 1000) (u i) (q i) (mindValue z i)
  set S := ∑ l, mindRelation z i l * mindActivity z l
  have hfirst : (1 / 100) * Clo * (u i - S) ≤ (1 - 99 / 100) * C * (e - S) := by
    have h1 : 0 ≤ u i - S := by linarith
    have h2 : u i - S ≤ e - S := by linarith [hd.1]
    have := mul_le_mul hClo h2 h1 hC0
    nlinarith
  have hsec : |99 / 100 * mindActivity z i * (C - mindRelation z i j)| ≤ (99 / 100) * Xi * (Cup + Wij) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 99 / 100), abs_of_nonneg (hz.1 i)]
    have : |C - mindRelation z i j| ≤ Cup + Wij := (abs_sub _ _).trans (by
      rw [abs_of_nonneg hC0]; exact add_le_add hCup hWij)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hxi (by norm_num)) this (abs_nonneg _) (by positivity)
  have hfirst0 : 0 ≤ (1 / 100) * Clo * (u i - S) := by
    have : 0 ≤ u i - S := by linarith
    positivity
  have hM1 : 1 / 200 ≤ M := hg.1
  have hM2 : M < 1 / 100 := by linarith [hg.2]
  have hlow := (abs_le.mp hsec).1
  have hK : 0 ≤ (99 / 100) * Xi * (Cup + Wij) := (abs_nonneg _).trans hsec
  have hF0 : 0 ≤ (1 - 99 / 100) * C * (e - S) := hfirst0.trans hfirst
  have h1 : (1 - 99 / 100) * C * (e - S) * (1 / 200) ≤ (1 - 99 / 100) * C * (e - S) * M :=
    mul_le_mul_of_nonneg_left hM1 hF0
  have h2 : -((99 / 100) * Xi * (Cup + Wij)) * M ≤
      99 / 100 * mindActivity z i * (C - mindRelation z i j) * M :=
    mul_le_mul_of_nonneg_right hlow (by linarith)
  have h3 : -((99 / 100) * Xi * (Cup + Wij)) * (1 / 100) ≤ -((99 / 100) * Xi * (Cup + Wij)) * M := by
    nlinarith
  nlinarith

theorem ratio_le_self {r : ℝ} (hr : 0 ≤ r) : Saturation.ratio r ≤ r := by
  have h := Saturation.ratio_bounds hr
  unfold Saturation.ratio
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- The Gronwall envelope over a duration at most `D` with `cD < 1`, in closed numbers. -/
theorem gronwall_num {W0 F c s D : ℝ} (hW : 0 ≤ W0) (hF : 0 ≤ F) (hc : 0 < c) (hs : 0 ≤ s)
    (hsD : s ≤ D) (hcD : c * D < 1) :
    W0 * Real.exp (c * s) + F * (Real.exp (c * s) - 1) / c ≤ (W0 + F * D) / (1 - c * D) := by
  have hx0 : 0 ≤ c * s := mul_nonneg hc.le hs
  have hxD : c * s ≤ c * D := mul_le_mul_of_nonneg_left hsD hc.le
  have he := Real.exp_bound_div_one_sub_of_interval hx0 (hxD.trans_lt hcD)
  have h1 : 0 < 1 - c * D := by linarith
  have h2 : 0 < 1 - c * s := by linarith
  have he' : Real.exp (c * s) ≤ 1 / (1 - c * D) := he.trans (by
    rw [div_le_div_iff₀ h2 h1]; linarith)
  have hm : (Real.exp (c * s) - 1) / c ≤ D / (1 - c * D) := by
    rw [div_le_iff₀ hc]
    have : 1 / (1 - c * D) - 1 = c * D / (1 - c * D) := by field_simp; ring
    calc Real.exp (c * s) - 1 ≤ 1 / (1 - c * D) - 1 := by linarith
      _ = D / (1 - c * D) * c := by rw [this]; ring
  calc W0 * Real.exp (c * s) + F * (Real.exp (c * s) - 1) / c
      ≤ W0 * (1 / (1 - c * D)) + F * (D / (1 - c * D)) := by
        rw [mul_div_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left he' hW) (mul_le_mul_of_nonneg_left hm hF)
    _ = _ := by field_simp

end
end MindFormal.A705SupportPrograms.Page
