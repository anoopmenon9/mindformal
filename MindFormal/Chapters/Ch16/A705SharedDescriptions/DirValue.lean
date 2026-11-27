import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirPhase
import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirApproach

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.29.38: the value sum of one kind through one phase. On a phase whose activity and trace boxes
make every surprise coefficient `8(x_j − r_j) − r_j/τ` lie within `w` of one negative slope `Ā`,
III's surprise of the kind is `κ + Ā·Y` up to an explicit error, where `Y` sums the kind's values
less their innovations; so `Y` is lifted toward and held under its two equilibria along
exponentials, which bounds the surprise, hence the write gain, through the phase. All bounds are
rational and kernel-decided; the soundness is proved on the actual sharp path. -/

namespace MindFormal.A705SharedDescriptions
open Set MeasureTheory CountableContinuationRepair
open scoped NNReal

/-- One phase's data for a kind's value sum: the slope, its tolerance, the value box. -/
structure YPhase where
  Abar : ℚ
  w : ℚ
  Vl : Fin 3 → ℚ
  Vh : Fin 3 → ℚ

/-- Bands on a kind's value sum and on each value less its innovation. -/
structure YBand where
  ylo : ℚ
  yhi : ℚ
  vl : Fin 3 → ℚ
  vh : Fin 3 → ℚ

namespace YPhase
variable (S : PairBands) (P : PairPhase) (τ η κ pv : ℚ) (D : YPhase) (E E' : YBand) (dlo dhi : ℚ)

def Al (j : Fin 3) : ℚ := 8 * PairPhase.X0 P j - (8 + 1 / τ) * PairPhase.Rh S P j
def Ah (j : Fin 3) : ℚ := 8 * P.Xh j - (8 + 1 / τ) * PairPhase.Rl S P j
def err : ℚ := D.w * (max |D.Vl 0| |D.Vh 0| + max |D.Vl 1| |D.Vh 1| + max |D.Vl 2| |D.Vh 2|) +
  3 * (-D.Abar) * pv
def Rlo : ℚ := PairPhase.Rl S P 0 + PairPhase.Rl S P 1 + PairPhase.Rl S P 2
def Rhi : ℚ := PairPhase.Rh S P 0 + PairPhase.Rh S P 1 + PairPhase.Rh S P 2
def Ysl : ℚ := (κ - err pv D) / (-D.Abar)
def Ysh : ℚ := (κ + err pv D) / (-D.Abar)
def zlo : ℚ := η * Rlo S P * (-D.Abar) * (P.b - P.a)
def zhi : ℚ := η * Rhi S P * (-D.Abar) * (P.b - P.a)
def Yexl : ℚ := if E.ylo ≤ Ysl κ pv D then Ysl κ pv D - (Ysl κ pv D - E.ylo) * expHi (zlo S P η D) else Ysl κ pv D
def Yexh : ℚ := if E.yhi ≤ Ysh κ pv D then Ysh κ pv D - (Ysh κ pv D - E.yhi) * expLo (zhi S P η D) else E.yhi
def Ymin : ℚ := if E.ylo ≤ Ysl κ pv D then E.ylo else Ysl κ pv D
def Gl (j : Fin 3) : ℚ := min (min (PairPhase.Rl S P j * η * dlo) (PairPhase.Rl S P j * η * dhi))
  (min (PairPhase.Rh S P j * η * dlo) (PairPhase.Rh S P j * η * dhi))
def Gh (j : Fin 3) : ℚ := max (max (PairPhase.Rl S P j * η * dlo) (PairPhase.Rl S P j * η * dhi))
  (max (PairPhase.Rh S P j * η * dlo) (PairPhase.Rh S P j * η * dhi))

/-- The kernel-decided closure of a value-sum phase. -/
def Check : Prop :=
  0 < τ ∧ 0 < η ∧ 0 < pv ∧ D.Abar < 0 ∧ 0 ≤ D.w ∧ P.a ≤ P.b ∧
  (∀ j, D.Abar - D.w ≤ Al S P τ j ∧ Ah S P τ j ≤ D.Abar + D.w ∧ 0 ≤ PairPhase.Rl S P j) ∧
  0 ≤ zlo S P η D ∧ zlo S P η D ≤ 1 ∧ 0 ≤ zhi S P η D ∧ zhi S P η D ≤ 1 ∧
  E'.ylo ≤ Yexl S P η κ pv D E ∧ Yexh S P η κ pv D E ≤ E'.yhi ∧
  dlo ≤ κ + D.Abar * Yexh S P η κ pv D E - err pv D ∧ κ + D.Abar * Ymin κ pv D E + err pv D ≤ dhi ∧
  (∀ j, D.Vl j < E.vl j + min 0 (Gl S P η dlo dhi j * (P.b - P.a)) - pv ∧
    E.vh j + max 0 (Gh S P η dlo dhi j * (P.b - P.a)) + pv < D.Vh j) ∧
  (∀ j, E'.vl j ≤ E.vl j + Gl S P η dlo dhi j * (P.b - P.a) ∧
    E.vh j + Gh S P η dlo dhi j * (P.b - P.a) ≤ E'.vh j)

instance : Decidable (Check S P τ η κ pv D E E' dlo dhi) := by unfold Check; infer_instance

end YPhase

noncomputable section

/-- A kind's value less its innovation. -/
def vdet (G : SharpPath 3 2 Unit Unit) (b : Fin 2) (j : Fin 3) (t : ℝ) : ℝ :=
  mindValue (G.state t) j b () - G.driver t.toNNReal (.inr (.inr (.inl (j, b, ()))))

/-- A kind's value sum, less innovations. -/
def vsum (G : SharpPath 3 2 Unit Unit) (b : Fin 2) (t : ℝ) : ℝ :=
  vdet G b 0 t + vdet G b 1 t + vdet G b 2 t

/-- A path's values of one kind lie in a band at time `t`. -/
def YBandAt (G : SharpPath 3 2 Unit Unit) (b : Fin 2) (E : YBand) (t : ℝ) : Prop :=
  (E.ylo : ℝ) ≤ vsum G b t ∧ vsum G b t ≤ E.yhi ∧ ∀ j, (E.vl j : ℝ) ≤ vdet G b j t ∧ vdet G b j t ≤ E.vh j

set_option maxHeartbeats 2000000 in
-- the soundness assembles the surprise bound, two exponential approaches and a bootstrap
/-- A checked value-sum phase is sound on the sharp path of a pair mind of the family. -/
theorem ystep_sound {Pm : DirParams} {k : Bool} {hk : (dirData Pm k).Admissible}
    (G : SharpPath 3 2 Unit Unit) (hG : G.data = (dirData Pm k).drift hk)
    (S : PairBands) (P : PairPhase) (b : Fin 2) (τ η κ pv : ℚ) (D : YPhase) (E E' : YBand) (dlo dhi : ℚ)
    (hc : YPhase.Check S P τ η κ pv D E E' dlo dhi)
    (hτ : (Pm.tau : ℝ) = τ) (hη : ((dirData Pm k).drift hk).η b = η)
    (ha0 : (0 : ℝ) ≤ P.a)
    (hx : ∀ s ∈ Icc (P.a : ℝ) P.b, ∀ j, ((PairPhase.X0 P j : ℚ) : ℝ) ≤ mindActivity (G.state s) j ∧
      mindActivity (G.state s) j ≤ (P.Xh j : ℝ))
    (hr : ∀ s ∈ Icc (P.a : ℝ) P.b, ∀ j, ((PairPhase.Rl S P j : ℚ) : ℝ) ≤ mindTrace (G.state s) j () ∧
      mindTrace (G.state s) j () ≤ (PairPhase.Rh S P j : ℝ))
    (hu : ∀ s ∈ Ico (P.a : ℝ) P.b, G.input s ⟨b.val, by omega⟩ / 10 = κ)
    (hξ : ∀ s ∈ Icc (0 : ℝ) P.b, ∀ j, |G.driver s.toNNReal (.inr (.inr (.inl (j, b, ()))))| ≤ pv)
    (hE : YBandAt G b E P.a) :
    YBandAt G b E' P.b ∧
    (∀ s ∈ Ico (P.a : ℝ) P.b, (dlo : ℝ) ≤ assembledResidual G.data (G.input s) (G.state s) () b ∧
      assembledResidual G.data (G.input s) (G.state s) () b ≤ dhi) := by
  obtain ⟨hτ0, hη0, hpv0, hA0, hw0, hab, hAj, hzl0, hzl1, hzh0, hzh1, hYl, hYh, hdl, hdh, hVbox, hVout⟩ := hc
  set ta : ℝ := (P.a : ℝ)
  set tb : ℝ := (P.b : ℝ)
  have hab' : ta ≤ tb := (Rat.cast_le (K := ℝ)).mpr hab
  -- real shorthands
  set A : ℝ := -(D.Abar : ℝ) with hAdef
  have hApos : 0 < A := by rw [hAdef]; exact neg_pos.mpr (by exact_mod_cast hA0)
  set er : ℝ := ((YPhase.err pv D : ℚ) : ℝ)
  set ysl : ℝ := ((YPhase.Ysl κ pv D : ℚ) : ℝ)
  set ysh : ℝ := ((YPhase.Ysh κ pv D : ℚ) : ℝ)
  have hysl : ysl = ((κ : ℝ) - er) / A := by
    simp only [ysl, er, A, YPhase.Ysl]; push_cast; ring
  have hysh : ysh = ((κ : ℝ) + er) / A := by
    simp only [ysh, er, A, YPhase.Ysh]; push_cast; ring
  -- the value drift and the surprise on the path
  have hdrift (s : ℝ) (j : Fin 3) : assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
      (.inr (.inr (.inl (j, b, ())))) = mindTrace (G.state s) j () * η *
        assembledResidual G.data (G.input s) (G.state s) () b := by
    rw [hG, dir_value_drift, hη]
  have hres (s : ℝ) : assembledResidual G.data (G.input s) (G.state s) () b =
      G.input s ⟨b.val, by omega⟩ / 10 + ∑ j, (8 * (mindActivity (G.state s) j - mindTrace (G.state s) j ()) -
        mindTrace (G.state s) j () / τ) * mindValue (G.state s) j b () := by
    rw [hG, dir_residual _ _ _ _ _ (fun i l ↦ (G.physical s).2 i l), hτ]
  -- the increments of each value less innovation
  have hvinc (j : Fin 3) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      vdet G b j t - vdet G b j s = ∫ u in s..t, assembledDrift G.data (G.input u) (G.pulse u) (G.state u)
        (.inr (.inr (.inl (j, b, ())))) := by
    have := G.increment (.inr (.inr (.inl (j, b, ())))) rfl hs hst
    simp only [vdet, mindValue]
    linarith
  set f : ℝ → ℝ := fun u ↦ ∑ j, assembledDrift G.data (G.input u) (G.pulse u) (G.state u)
    (.inr (.inr (.inl (j, b, ())))) with hfdef
  have hfint {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : IntervalIntegrable f volume s t := by
    have h := fun j ↦ G.drift_integrable (.inr (.inr (.inl (j, b, ())))) hs hst
    simp only [hfdef, Fin.sum_univ_three]
    exact ((h 0).add (h 1)).add (h 2)
  have hYinc {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : vsum G b t - vsum G b s = ∫ u in s..t, f u := by
    have h := fun j ↦ G.drift_integrable (.inr (.inr (.inl (j, b, ())))) hs hst
    simp only [vsum, hfdef, Fin.sum_univ_three]
    rw [intervalIntegral.integral_add ((h 0).add (h 1)) (h 2), intervalIntegral.integral_add (h 0) (h 1)]
    linarith [hvinc 0 hs hst, hvinc 1 hs hst, hvinc 2 hs hst]
  have hfeq (u : ℝ) : f u = η * (mindTrace (G.state u) 0 () + mindTrace (G.state u) 1 () +
      mindTrace (G.state u) 2 ()) * assembledResidual G.data (G.input u) (G.state u) () b := by
    simp only [hfdef, Fin.sum_univ_three, hdrift]; ring
  -- the surprise is κ + Ā·Y up to er, at a time whose values lie in the box
  have hsur : ∀ s ∈ Ico ta tb, (∀ j, (D.Vl j : ℝ) < mindValue (G.state s) j b () ∧
      mindValue (G.state s) j b () < D.Vh j) →
      |assembledResidual G.data (G.input s) (G.state s) () b - ((κ : ℝ) - A * vsum G b s)| ≤ er := by
    intro s hs hV
    have hs' : s ∈ Icc ta tb := ⟨hs.1, hs.2.le⟩
    rw [hres s, hu s hs]
    have hξs (j : Fin 3) := hξ s ⟨ha0.trans hs.1, hs.2.le⟩ j
    have hAj' (j : Fin 3) : |(8 * (mindActivity (G.state s) j - mindTrace (G.state s) j ()) -
        mindTrace (G.state s) j () / τ) - (D.Abar : ℝ)| ≤ D.w := by
      obtain ⟨h1, h2, -⟩ := hAj j
      have hx' := hx s hs' j
      have hr' := hr s hs' j
      have hτpos : (0 : ℝ) < τ := by exact_mod_cast hτ0
      have h1' : (D.Abar : ℝ) - D.w ≤ 8 * (PairPhase.X0 P j : ℝ) - (8 + 1 / τ) * PairPhase.Rh S P j := by
        have := (Rat.cast_le (K := ℝ)).mpr h1
        simp only [YPhase.Al] at this; push_cast at this; exact this
      have h2' : 8 * (P.Xh j : ℝ) - (8 + 1 / τ) * PairPhase.Rl S P j ≤ (D.Abar : ℝ) + D.w := by
        have := (Rat.cast_le (K := ℝ)).mpr h2
        simp only [YPhase.Ah] at this; push_cast at this; exact this
      have hinv : 0 < 1 / (τ : ℝ) := by positivity
      rw [abs_le]
      have e1 : 8 * (mindActivity (G.state s) j - mindTrace (G.state s) j ()) - mindTrace (G.state s) j () / τ =
          8 * mindActivity (G.state s) j - (8 + 1 / τ) * mindTrace (G.state s) j () := by ring
      rw [e1]
      constructor <;> nlinarith [hx'.1, hx'.2, hr'.1, hr'.2]
    -- expand the sum
    set c : Fin 3 → ℝ := fun j ↦ 8 * (mindActivity (G.state s) j - mindTrace (G.state s) j ()) -
      mindTrace (G.state s) j () / τ with hcdef
    have hvd (j : Fin 3) : mindValue (G.state s) j b () = vdet G b j s +
        G.driver s.toNNReal (.inr (.inr (.inl (j, b, ())))) := by simp only [vdet]; ring
    have hbnd (j : Fin 3) : |(c j - D.Abar) * mindValue (G.state s) j b ()| ≤
        D.w * max |(D.Vl j : ℝ)| |(D.Vh j : ℝ)| := by
      rw [abs_mul]
      apply mul_le_mul (hAj' j) _ (abs_nonneg _) (by exact_mod_cast hw0)
      rw [abs_le]
      constructor
      · have := (hV j).1
        have h1 : -max |(D.Vl j : ℝ)| |(D.Vh j : ℝ)| ≤ D.Vl j := by
          have := neg_abs_le (D.Vl j : ℝ); linarith [le_max_left |(D.Vl j : ℝ)| |(D.Vh j : ℝ)|]
        linarith
      · have := (hV j).2
        have h2 : (D.Vh j : ℝ) ≤ max |(D.Vl j : ℝ)| |(D.Vh j : ℝ)| :=
          (le_abs_self _).trans (le_max_right _ _)
        linarith
    have hξb (j : Fin 3) : |(D.Abar : ℝ) * G.driver s.toNNReal (.inr (.inr (.inl (j, b, ()))))| ≤
        A * pv := by
      rw [abs_mul, show |(D.Abar : ℝ)| = A by rw [hAdef, abs_of_neg (by exact_mod_cast hA0)]]
      exact mul_le_mul_of_nonneg_left (hξs j) hApos.le
    have hsplit : ∑ j, c j * mindValue (G.state s) j b () =
        (D.Abar : ℝ) * vsum G b s + ∑ j, (c j - D.Abar) * mindValue (G.state s) j b () +
          ∑ j, (D.Abar : ℝ) * G.driver s.toNNReal (.inr (.inr (.inl (j, b, ())))) := by
      simp only [Fin.sum_univ_three, vsum, hvd]; ring
    have her : er = D.w * (max |(D.Vl 0 : ℝ)| |(D.Vh 0 : ℝ)| + max |(D.Vl 1 : ℝ)| |(D.Vh 1 : ℝ)| +
        max |(D.Vl 2 : ℝ)| |(D.Vh 2 : ℝ)|) + 3 * A * pv := by
      simp only [er, A, YPhase.err]; push_cast; ring
    change |(κ : ℝ) + ∑ j, c j * mindValue (G.state s) j b () - (κ - A * vsum G b s)| ≤ er
    rw [hsplit, her]
    have e : (κ : ℝ) + ((D.Abar : ℝ) * vsum G b s + ∑ j, (c j - D.Abar) * mindValue (G.state s) j b () +
        ∑ j, (D.Abar : ℝ) * G.driver s.toNNReal (.inr (.inr (.inl (j, b, ()))))) - (κ - A * vsum G b s) =
        ∑ j, (c j - D.Abar) * mindValue (G.state s) j b () +
          ∑ j, (D.Abar : ℝ) * G.driver s.toNNReal (.inr (.inr (.inl (j, b, ())))) := by
      rw [hAdef]; ring
    rw [e]
    simp only [Fin.sum_univ_three]
    have := hbnd 0; have := hbnd 1; have := hbnd 2
    have := hξb 0; have := hξb 1; have := hξb 2
    calc _ ≤ |(c 0 - D.Abar) * mindValue (G.state s) 0 b () + (c 1 - D.Abar) * mindValue (G.state s) 1 b () +
            (c 2 - D.Abar) * mindValue (G.state s) 2 b ()| +
          |(D.Abar : ℝ) * G.driver s.toNNReal (.inr (.inr (.inl (0, b, ())))) +
            (D.Abar : ℝ) * G.driver s.toNNReal (.inr (.inr (.inl (1, b, ())))) +
            (D.Abar : ℝ) * G.driver s.toNNReal (.inr (.inr (.inl (2, b, ()))))| := abs_add_le _ _
      _ ≤ _ := by
        have t1 := abs_add_three ((c 0 - D.Abar) * mindValue (G.state s) 0 b ())
          ((c 1 - D.Abar) * mindValue (G.state s) 1 b ()) ((c 2 - D.Abar) * mindValue (G.state s) 2 b ())
        have t2 := abs_add_three ((D.Abar : ℝ) * G.driver s.toNNReal (.inr (.inr (.inl (0, b, ())))))
          ((D.Abar : ℝ) * G.driver s.toNNReal (.inr (.inr (.inl (1, b, ())))))
          ((D.Abar : ℝ) * G.driver s.toNNReal (.inr (.inr (.inl (2, b, ())))))
        nlinarith
  -- the trace sum bounds
  set rlo : ℝ := ((YPhase.Rlo S P : ℚ) : ℝ)
  set rhi : ℝ := ((YPhase.Rhi S P : ℚ) : ℝ)
  have hR (s : ℝ) (hs : s ∈ Icc ta tb) : rlo ≤ mindTrace (G.state s) 0 () + mindTrace (G.state s) 1 () +
      mindTrace (G.state s) 2 () ∧ mindTrace (G.state s) 0 () + mindTrace (G.state s) 1 () +
      mindTrace (G.state s) 2 () ≤ rhi := by
    simp only [rlo, rhi, YPhase.Rlo, YPhase.Rhi]; push_cast
    constructor <;> linarith [(hr s hs 0).1, (hr s hs 1).1, (hr s hs 2).1, (hr s hs 0).2, (hr s hs 1).2,
      (hr s hs 2).2]
  have hrlo0 : 0 ≤ rlo := by
    simp only [rlo, YPhase.Rlo]; push_cast
    have h0 := (hAj 0).2.2; have h1 := (hAj 1).2.2; have h2 := (hAj 2).2.2
    have : (0 : ℝ) ≤ PairPhase.Rl S P 0 := by exact_mod_cast h0
    have : (0 : ℝ) ≤ PairPhase.Rl S P 1 := by exact_mod_cast h1
    have : (0 : ℝ) ≤ PairPhase.Rl S P 2 := by exact_mod_cast h2
    linarith
  have hηr : (0 : ℝ) < η := by exact_mod_cast hη0
  set clo : ℝ := η * rlo * A with hclo
  set chi : ℝ := η * rhi * A with hchi
  have hclo0 : 0 ≤ clo := by positivity
  have hrhi0 : 0 ≤ rhi := hrlo0.trans (hR ta ⟨le_rfl, hab'⟩).1 |>.trans (hR ta ⟨le_rfl, hab'⟩).2
  have hchi0 : 0 ≤ chi := by positivity
  have hzl : ((YPhase.zlo S P η D : ℚ) : ℝ) = clo * (tb - ta) := by
    simp only [YPhase.zlo, clo, rlo, A, tb, ta]; push_cast; ring
  have hzh : ((YPhase.zhi S P η D : ℚ) : ℝ) = chi * (tb - ta) := by
    simp only [YPhase.zhi, chi, rhi, A, tb, ta]; push_cast; ring
  -- the drift inequalities at a time whose values lie in the box
  have hflo : ∀ s ∈ Ico ta tb, (∀ j, (D.Vl j : ℝ) < mindValue (G.state s) j b () ∧
      mindValue (G.state s) j b () < D.Vh j) → vsum G b s < ysl → clo * (ysl - vsum G b s) ≤ f s := by
    intro s hs hV hlt
    have h := abs_le.mp (hsur s hs hV)
    have hδ : A * (ysl - vsum G b s) ≤ assembledResidual G.data (G.input s) (G.state s) () b := by
      rw [hysl, mul_sub, mul_div_cancel₀ _ hApos.ne']; linarith [h.1]
    have hδ0 : 0 ≤ A * (ysl - vsum G b s) := mul_nonneg hApos.le (by linarith)
    have hRs := hR s ⟨hs.1, hs.2.le⟩
    rw [hfeq s, hclo]
    have := mul_le_mul hRs.1 hδ hδ0 (hrlo0.trans hRs.1)
    nlinarith
  have hfhi : ∀ s ∈ Ico ta tb, (∀ j, (D.Vl j : ℝ) < mindValue (G.state s) j b () ∧
      mindValue (G.state s) j b () < D.Vh j) →
      (vsum G b s ≤ ysh → f s ≤ chi * (ysh - vsum G b s)) ∧ (ysh ≤ vsum G b s → f s ≤ 0) := by
    intro s hs hV
    have h := abs_le.mp (hsur s hs hV)
    have hδ : assembledResidual G.data (G.input s) (G.state s) () b ≤ A * (ysh - vsum G b s) := by
      rw [hysh, mul_sub, mul_div_cancel₀ _ hApos.ne']; linarith [h.2]
    have hRs := hR s ⟨hs.1, hs.2.le⟩
    have hR0 : 0 ≤ mindTrace (G.state s) 0 () + mindTrace (G.state s) 1 () + mindTrace (G.state s) 2 () :=
      hrlo0.trans hRs.1
    rw [hfeq s, hchi]
    constructor
    · intro hle
      rcases le_total 0 (assembledResidual G.data (G.input s) (G.state s) () b) with hd | hd
      · have := mul_le_mul hRs.2 hδ hd hrhi0
        nlinarith
      · have : η * (mindTrace (G.state s) 0 () + mindTrace (G.state s) 1 () + mindTrace (G.state s) 2 ()) *
            assembledResidual G.data (G.input s) (G.state s) () b ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hηr.le hR0) hd
        have : 0 ≤ η * rhi * A * (ysh - vsum G b s) :=
          mul_nonneg (mul_nonneg (mul_nonneg hηr.le hrhi0) hApos.le) (by linarith)
        linarith
    · intro hge
      have hd : assembledResidual G.data (G.input s) (G.state s) () b ≤ 0 := by
        have : A * (ysh - vsum G b s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hApos.le (by linarith)
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hηr.le hR0) hd
  -- the value sum at a time t, given the box before it
  have hEl : (E.ylo : ℝ) ≤ vsum G b ta := hE.1
  have hEh : vsum G b ta ≤ (E.yhi : ℝ) := hE.2.1
  have hexpU := exp_taylor hzl0 hzl1
  have hexpL := exp_taylor hzh0 hzh1
  have hYb : ∀ t ∈ Icc ta tb, (∀ s ∈ Ico ta t, ∀ j, (D.Vl j : ℝ) < mindValue (G.state s) j b () ∧
      mindValue (G.state s) j b () < D.Vh j) →
      ((YPhase.Ymin κ pv D E : ℚ) : ℝ) ≤ vsum G b t ∧ vsum G b t ≤ ((YPhase.Yexh S P η κ pv D E : ℚ) : ℝ) ∧
      (t = tb → ((E'.ylo : ℚ) : ℝ) ≤ vsum G b t ∧ vsum G b t ≤ E'.yhi) := by
    intro t ht hbox
    have hint : IntervalIntegrable f volume ta t := hfint ha0 ht.1
    have hY : ∀ u ∈ Icc ta t, vsum G b u - vsum G b ta = ∫ s in ta..u, f s :=
      fun u hu ↦ hYinc ha0 hu.1
    have hsub (s : ℝ) (hs : s ∈ Ico ta t) : s ∈ Ico ta tb := ⟨hs.1, hs.2.trans_le ht.2⟩
    have he1 : Real.exp (-clo * (t - ta)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    constructor
    · -- lower
      by_cases hc : E.ylo ≤ YPhase.Ysl κ pv D
      · have hc' : (E.ylo : ℝ) ≤ ysl := (Rat.cast_le (K := ℝ)).mpr hc
        have h := approach_lower' (vsum G b) f hclo0 ht.1 hint hY hEl hc'
          (fun s hs hlt ↦ hflo s (hsub s hs) (hbox s hs) hlt)
        simp only [YPhase.Ymin, hc, ite_true]
        nlinarith
      · have hc' : ysl < (E.ylo : ℝ) := (Rat.cast_lt (K := ℝ)).mpr (not_le.mp hc)
        have h := approach_floor' (vsum G b) f ht.1 hint hY (by linarith)
          (fun s hs hlt ↦ (mul_nonneg hclo0 (by linarith)).trans (hflo s (hsub s hs) (hbox s hs) hlt))
        simp only [YPhase.Ymin, hc, ite_false]
        exact h
    constructor
    · -- upper
      by_cases hc : E.yhi ≤ YPhase.Ysh κ pv D
      · have hc' : (E.yhi : ℝ) ≤ ysh := (Rat.cast_le (K := ℝ)).mpr hc
        have h := approach_upper' (vsum G b) f hchi0 ht.1 hint hY hEh hc'
          (fun s hs ↦ hfhi s (hsub s hs) (hbox s hs))
        have hmono : Real.exp (-chi * (tb - ta)) ≤ Real.exp (-chi * (t - ta)) :=
          Real.exp_le_exp.mpr (by nlinarith [ht.2])
        have hlo : (expLo (YPhase.zhi S P η D) : ℝ) ≤ Real.exp (-chi * (tb - ta)) := by
          have := hexpL.1; rw [hzh] at this; convert this using 2; ring
        simp only [YPhase.Yexh, hc, ite_true]
        push_cast
        nlinarith
      · have hc' : ysh < (E.yhi : ℝ) := (Rat.cast_lt (K := ℝ)).mpr (not_le.mp hc)
        have h := approach_ceiling' (vsum G b) f ht.1 hint hY hEh hc'.le
          (fun s hs hge ↦ (hfhi s (hsub s hs) (hbox s hs)).2 hge)
        simp only [YPhase.Yexh, hc, ite_false]
        exact h
    · -- at the phase's end
      intro htb
      subst htb
      constructor
      · by_cases hc : E.ylo ≤ YPhase.Ysl κ pv D
        · have hc' : (E.ylo : ℝ) ≤ ysl := (Rat.cast_le (K := ℝ)).mpr hc
          have h := approach_lower' (vsum G b) f hclo0 ht.1 hint hY hEl hc'
            (fun s hs hlt ↦ hflo s (hsub s hs) (hbox s hs) hlt)
          have hup : Real.exp (-clo * (tb - ta)) ≤ (expHi (YPhase.zlo S P η D) : ℝ) := by
            have := hexpU.2; rw [hzl] at this; convert this using 2; ring
          have hY' : ((YPhase.Yexl S P η κ pv D E : ℚ) : ℝ) ≤ vsum G b tb := by
            simp only [YPhase.Yexl, hc, ite_true]
            push_cast
            nlinarith
          exact (show ((E'.ylo : ℚ) : ℝ) ≤ YPhase.Yexl S P η κ pv D E by exact_mod_cast hYl).trans hY'
        · have hc' : ysl < (E.ylo : ℝ) := (Rat.cast_lt (K := ℝ)).mpr (not_le.mp hc)
          have h := approach_floor' (vsum G b) f ht.1 hint hY (by linarith)
            (fun s hs hlt ↦ (mul_nonneg hclo0 (by linarith)).trans (hflo s (hsub s hs) (hbox s hs) hlt))
          have hY' : ((YPhase.Yexl S P η κ pv D E : ℚ) : ℝ) ≤ vsum G b tb := by
            simp only [YPhase.Yexl, hc, ite_false]; exact h
          exact (show ((E'.ylo : ℚ) : ℝ) ≤ YPhase.Yexl S P η κ pv D E by exact_mod_cast hYl).trans hY'
      · -- the upper end bound is the within-phase bound at tb
        by_cases hc : E.yhi ≤ YPhase.Ysh κ pv D
        · have hc' : (E.yhi : ℝ) ≤ ysh := (Rat.cast_le (K := ℝ)).mpr hc
          have h := approach_upper' (vsum G b) f hchi0 ht.1 hint hY hEh hc'
            (fun s hs ↦ hfhi s (hsub s hs) (hbox s hs))
          have hlo : (expLo (YPhase.zhi S P η D) : ℝ) ≤ Real.exp (-chi * (tb - ta)) := by
            have := hexpL.1; rw [hzh] at this; convert this using 2; ring
          have hY' : vsum G b tb ≤ ((YPhase.Yexh S P η κ pv D E : ℚ) : ℝ) := by
            simp only [YPhase.Yexh, hc, ite_true]
            push_cast
            nlinarith
          exact hY'.trans (by exact_mod_cast hYh)
        · have hc' : ysh < (E.yhi : ℝ) := (Rat.cast_lt (K := ℝ)).mpr (not_le.mp hc)
          have h := approach_ceiling' (vsum G b) f ht.1 hint hY hEh hc'.le
            (fun s hs hge ↦ (hfhi s (hsub s hs) (hbox s hs)).2 hge)
          have hY' : vsum G b tb ≤ ((YPhase.Yexh S P η κ pv D E : ℚ) : ℝ) := by
            simp only [YPhase.Yexh, hc, ite_false]; exact h
          exact hY'.trans (by exact_mod_cast hYh)
  -- the surprise bounds at a time whose box holds up to it
  have hδb : ∀ s ∈ Ico ta tb, (∀ s' ∈ Icc ta s, ∀ j, (D.Vl j : ℝ) < mindValue (G.state s') j b () ∧
      mindValue (G.state s') j b () < D.Vh j) →
      (dlo : ℝ) ≤ assembledResidual G.data (G.input s) (G.state s) () b ∧
      assembledResidual G.data (G.input s) (G.state s) () b ≤ dhi := by
    intro s hs hbox
    have hYs := hYb s ⟨hs.1, hs.2.le⟩ (fun s' hs' ↦ hbox s' ⟨hs'.1, hs'.2.le⟩)
    have h := abs_le.mp (hsur s hs (hbox s ⟨hs.1, le_rfl⟩))
    have hd1 : (dlo : ℝ) ≤ κ + D.Abar * (YPhase.Yexh S P η κ pv D E : ℝ) - er := by
      have := (Rat.cast_le (K := ℝ)).mpr hdl; push_cast at this; exact this
    have hd2 : (κ : ℝ) + D.Abar * (YPhase.Ymin κ pv D E : ℝ) + er ≤ dhi := by
      have := (Rat.cast_le (K := ℝ)).mpr hdh; push_cast at this; exact this
    have hAb : (D.Abar : ℝ) = -A := by rw [hAdef]; ring
    rw [hAb] at hd1 hd2
    constructor <;> nlinarith [hYs.1, hYs.2.1]
  -- each value's drift band from the surprise band
  have hGb (j : Fin 3) (s : ℝ) (hs : s ∈ Icc ta tb) (hd : (dlo : ℝ) ≤ assembledResidual G.data (G.input s) (G.state s) () b ∧
      assembledResidual G.data (G.input s) (G.state s) () b ≤ dhi) :
      ((YPhase.Gl S P η dlo dhi j : ℚ) : ℝ) ≤ assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
        (.inr (.inr (.inl (j, b, ())))) ∧
      assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inr (.inr (.inl (j, b, ())))) ≤
        ((YPhase.Gh S P η dlo dhi j : ℚ) : ℝ) := by
    rw [hdrift]
    have hr' := hr s hs j
    have hr0 : 0 ≤ mindTrace (G.state s) j () := (G.physical s).2 j ()
    have e : mindTrace (G.state s) j () * η * assembledResidual G.data (G.input s) (G.state s) () b =
        mindTrace (G.state s) j () * (η * assembledResidual G.data (G.input s) (G.state s) () b) := by ring
    rw [e]
    have hlo := mul_lo_of hr0 hr'.1 hr'.2 (show (η : ℝ) * dlo ≤ η * assembledResidual G.data (G.input s) (G.state s) () b
      from mul_le_mul_of_nonneg_left hd.1 hηr.le)
    have hhi := mul_hi_of hr0 hr'.1 hr'.2 (show (η : ℝ) * assembledResidual G.data (G.input s) (G.state s) () b ≤ η * dhi
      from mul_le_mul_of_nonneg_left hd.2 hηr.le)
    simp only [YPhase.Gl, YPhase.Gh]
    push_cast
    constructor
    · refine le_trans ?_ hlo
      apply le_min
      · exact (min_le_left _ _).trans (min_le_left _ _) |>.trans_eq (by ring)
      · exact (min_le_right _ _).trans (min_le_left _ _) |>.trans_eq (by ring)
    · refine hhi.trans ?_
      apply max_le
      · exact (le_max_right _ _).trans_eq' (by ring) |>.trans (le_max_left _ _)
      · exact (le_max_right _ _).trans_eq' (by ring) |>.trans (le_max_right _ _)
  -- the box bootstrap
  let Q : ℝ → Prop := fun s ↦ ∀ j, (D.Vl j : ℝ) < mindValue (G.state s) j b () ∧
    mindValue (G.state s) j b () < D.Vh j
  have hVcont (j : Fin 3) : Continuous fun s ↦ mindValue (G.state s) j b () :=
    (continuous_apply _).comp G.state.continuous
  have hQc : IsClosed {s | ¬ Q s} := by
    have hQo : IsOpen {s | Q s} := by
      have : {s | Q s} = ⋂ j : Fin 3, ({s | (D.Vl j : ℝ) < mindValue (G.state s) j b ()} ∩
          {s | mindValue (G.state s) j b () < D.Vh j}) := by
        ext s; simp [Q]
      rw [this]
      exact isOpen_iInter_of_finite fun j ↦
        (isOpen_lt continuous_const (hVcont j)).inter (isOpen_lt (hVcont j) continuous_const)
    have := hQo.isClosed_compl
    rwa [Set.compl_ofPred] at this
  have hvband : ∀ σ ∈ Icc ta tb, (∀ s ∈ Ico ta σ, Q s) → ∀ j,
      (E.vl j : ℝ) + YPhase.Gl S P η dlo dhi j * (σ - ta) ≤ vdet G b j σ ∧
      vdet G b j σ ≤ (E.vh j : ℝ) + YPhase.Gh S P η dlo dhi j * (σ - ta) := by
    intro σ hσ hQ j
    have hinc := hvinc j ha0 hσ.1
    have hint := G.drift_integrable (.inr (.inr (.inl (j, b, ())))) ha0 hσ.1
    have hd : ∀ s ∈ Ioo ta σ, (dlo : ℝ) ≤ assembledResidual G.data (G.input s) (G.state s) () b ∧
        assembledResidual G.data (G.input s) (G.state s) () b ≤ dhi := fun s hs ↦
      hδb s ⟨hs.1.le, hs.2.trans_le hσ.2⟩ (fun s' hs' ↦ hQ s' ⟨hs'.1, hs'.2.trans_lt hs.2⟩)
    have hlo : ((YPhase.Gl S P η dlo dhi j : ℚ) : ℝ) * (σ - ta) ≤ ∫ s in ta..σ,
        assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inr (.inr (.inl (j, b, ())))) := by
      have := intervalIntegral.integral_mono_on_of_le_Ioo hσ.1 intervalIntegrable_const hint
        (fun s hs ↦ (hGb j s ⟨hs.1.le, hs.2.le.trans hσ.2⟩ (hd s hs)).1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    have hhi : ∫ s in ta..σ, assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
        (.inr (.inr (.inl (j, b, ())))) ≤ ((YPhase.Gh S P η dlo dhi j : ℚ) : ℝ) * (σ - ta) := by
      have := intervalIntegral.integral_mono_on_of_le_Ioo hσ.1 hint intervalIntegrable_const
        (fun s hs ↦ (hGb j s ⟨hs.1.le, hs.2.le.trans hσ.2⟩ (hd s hs)).2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    have he := hE.2.2 j
    constructor <;> linarith [he.1, he.2]
  have hQall : ∀ s ∈ Icc ta tb, Q s := by
    apply bootstrap_Icc Q hQc
    intro σ hσ hbefore j
    have hv := hvband σ hσ hbefore j
    have hξj := abs_le.mp (hξ σ ⟨ha0.trans hσ.1, hσ.2⟩ j)
    have hbox := hVbox j
    have hbl : (D.Vl j : ℝ) < E.vl j + min 0 ((YPhase.Gl S P η dlo dhi j : ℝ) * (tb - ta)) - pv := by
      have := (Rat.cast_lt (K := ℝ)).mpr hbox.1; push_cast at this; exact this
    have hbh : (E.vh j : ℝ) + max 0 ((YPhase.Gh S P η dlo dhi j : ℝ) * (tb - ta)) + pv < D.Vh j := by
      have := (Rat.cast_lt (K := ℝ)).mpr hbox.2; push_cast at this; exact this
    have hFl : min 0 ((YPhase.Gl S P η dlo dhi j : ℝ) * (tb - ta)) ≤ (YPhase.Gl S P η dlo dhi j : ℝ) * (σ - ta) := by
      rcases le_total 0 (YPhase.Gl S P η dlo dhi j : ℝ) with h | h
      · exact (min_le_left _ _).trans (mul_nonneg h (by linarith [hσ.1]))
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (by linarith [hσ.2]) h)
    have hFh : (YPhase.Gh S P η dlo dhi j : ℝ) * (σ - ta) ≤ max 0 ((YPhase.Gh S P η dlo dhi j : ℝ) * (tb - ta)) := by
      rcases le_total 0 (YPhase.Gh S P η dlo dhi j : ℝ) with h | h
      · exact (mul_le_mul_of_nonneg_left (by linarith [hσ.2]) h).trans (le_max_right _ _)
      · exact (mul_nonpos_of_nonpos_of_nonneg h (by linarith [hσ.1])).trans (le_max_left _ _)
    simp only [vdet] at hv
    constructor <;> linarith [hv.1, hv.2, hξj.1, hξj.2]
  refine ⟨⟨?_, ?_, fun j ↦ ?_⟩, fun s hs ↦ hδb s hs (fun s' hs' ↦ hQall s' ⟨hs'.1, hs'.2.trans hs.2.le⟩)⟩
  · exact ((hYb tb ⟨hab', le_rfl⟩ (fun s hs ↦ hQall s ⟨hs.1, hs.2.le⟩)).2.2 rfl).1
  · exact ((hYb tb ⟨hab', le_rfl⟩ (fun s hs ↦ hQall s ⟨hs.1, hs.2.le⟩)).2.2 rfl).2
  · have hv := hvband tb ⟨hab', le_rfl⟩ (fun s hs ↦ hQall s ⟨hs.1, hs.2.le⟩) j
    have ho := hVout j
    have h1 : ((E'.vl j : ℚ) : ℝ) ≤ E.vl j + YPhase.Gl S P η dlo dhi j * (tb - ta) := by
      have := (Rat.cast_le (K := ℝ)).mpr ho.1; push_cast at this; exact this
    have h2 : (E.vh j : ℝ) + YPhase.Gh S P η dlo dhi j * (tb - ta) ≤ ((E'.vh j : ℚ) : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).mpr ho.2; push_cast at this; exact this
    exact ⟨h1.trans hv.1, hv.2.trans h2⟩

end
end MindFormal.A705SharedDescriptions
