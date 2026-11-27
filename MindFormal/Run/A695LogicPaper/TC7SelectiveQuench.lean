import MindFormal.Run.A695LogicPaper.TC7NativeQuench

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

/-- Separate control and rival row bounds permit an arbitrarily precise
finite quench. The instruction pays its own writes but does not charge its
large input to the other receivers' row envelopes. -/
theorem selective_quench {C : Type*} [Fintype C]
    (W : C → C → ℝ) (x e r : C → ℝ) (control : C)
    {σ g ε η Q R d Mc Mr S : ℝ}
    (hσ : 0<σ) (hε : 0<ε) (hη : 0 ≤ η) (hηg : η ≤ g)
    (hMc : 0 ≤ Mc) (hMr : 0 ≤ Mr)
    (hWc : ∀ j,|W control j| ≤ Mc)
    (hWr : ∀ i,i≠control → ∀ j,|W i j| ≤ Mr)
    (hx : ∀ i,0 ≤ x i) (hS : ∑ i,x i ≤ S)
    (hQ : Q ≤ e control) (hR : -R ≤ r control)
    (hrival : ∀ i,i≠control → e i+r i ≤ d+R)
    (hU : 0 ≤ d+R+Mr*S)
    (hpaid : σ+(Fintype.card C : ℝ)*ε*(d+R+Mr*S) ≤
      η*ε*(Q-R-Mc*S)) :
    1-g-η ≤ normalizedTarget σ g
      (fun i ↦ ε*max (e i+r i+∑ j,W i j*x j) 0) control ∧
    ∀ i,i≠control → normalizedTarget σ g
      (fun k ↦ ε*max (e k+r k+∑ j,W k j*x j) 0) i=0 := by
  classical
  let J := fun i ↦ ε*max (e i+r i+∑ j,W i j*x j) 0
  have hJ (i : C) : 0 ≤ J i := mul_nonneg hε.le (le_max_right _ _)
  have hP := pool_pos σ J hσ hJ
  have hctrl : ε*(Q-R-Mc*S) ≤ J control := by
    have hp := row_prediction_bound (W control) x hMc hWc hx hS
    have hm := le_max_left (e control+r control+∑ j,W control j*x j) 0
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hp).1]) hε.le
  have hother (i : C) (hi : i≠control) : J i ≤ ε*(d+R+Mr*S) := by
    have hp := row_prediction_bound (W i) x hMr (hWr i hi) hx hS
    apply mul_le_mul_of_nonneg_left _ hε.le
    exact max_le (by linarith [hrival i hi,(abs_le.mp hp).2]) hU
  have hsum : (∑ i∈Finset.univ.erase control,J i) ≤
      (Fintype.card C : ℝ)*ε*(d+R+Mr*S) := by
    calc
      _ ≤ ∑ _i∈Finset.univ.erase control,ε*(d+R+Mr*S) :=
        Finset.sum_le_sum (fun i hi ↦ hother i (Finset.ne_of_mem_erase hi))
      _ = ((Finset.univ.erase control).card : ℝ)*(ε*(d+R+Mr*S)) := by simp
      _ ≤ (Fintype.card C : ℝ)*(ε*(d+R+Mr*S)) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hε.le hU)
        exact_mod_cast (show (Finset.univ.erase control).card ≤ Fintype.card C by
          simpa only [Finset.card_univ] using
            Finset.card_le_card (Finset.erase_subset control (Finset.univ : Finset C)))
      _ = _ := by ring
  have heq : pool σ J-J control=σ+∑ i∈Finset.univ.erase control,J i := by
    have h := Finset.add_sum_erase Finset.univ J (Finset.mem_univ control)
    unfold pool
    linarith
  have hO : pool σ J-J control ≤ η*J control := by
    have h := mul_le_mul_of_nonneg_left hctrl hη
    rw [heq]
    nlinarith
  have hJc : J control ≤ pool σ J := by
    have hn : 0 ≤ ∑ i∈Finset.univ.erase control,J i :=
      Finset.sum_nonneg (fun i _ ↦ hJ i)
    linarith
  have hOP : pool σ J-J control ≤ η*pool σ J :=
    hO.trans (mul_le_mul_of_nonneg_left hJc hη)
  refine ⟨?_,?_⟩
  · apply le_max_of_le_left
    have hr := (le_div_iff₀ hP).mpr
      (show (1-η)*pool σ J ≤ J control by nlinarith)
    linarith
  · intro i hi
    have hJi : J i ≤ pool σ J-J control := by
      have hs := Finset.single_le_sum (fun j (_ : j∈Finset.univ.erase control) ↦ hJ j)
        (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ i⟩)
      rw [heq]
      linarith
    change max (J i/pool σ J-g) 0=0
    apply max_eq_right
    apply sub_nonpos.mpr
    apply (div_le_iff₀ hP).mpr
    exact (hJi.trans hOP).trans (mul_le_mul_of_nonneg_right hηg hP.le)

/-- A concrete finite load attains any positive quench tolerance. All
bounds and the prior instruction load are fixed before its rates or noise. -/
def precisionLoad (M b d R Mr prior ε η : ℝ) : ℝ :=
  4*(R+36*(M+b)+d+prior+2+(1+6*ε*(d+R+12*Mr))/(ε*η)+1)

theorem precisionLoad_budget {m M b d R Mr prior ε η : ℝ}
    (hm : m∈Icc (0 : ℝ) (1/1000000))
    (hM : 0 ≤ M) (hb : 0 ≤ b) (hd : 0 ≤ d) (hR : 0 ≤ R)
    (hMr : 0 ≤ Mr) (hprior : 0 ≤ prior) (hε : 0<ε) (hη : 0<η) :
    let Q := precisionLoad M b d R Mr prior ε η
    0 ≤ Q ∧ prior ≤ Q ∧
      1+6*ε*(d+R+12*Mr) ≤ η*ε*(Q-R-12*quenchMatrixCap m M b (Q+d)) := by
  let V := (1+6*ε*(d+R+12*Mr))/(ε*η)
  let Q := precisionLoad M b d R Mr prior ε η
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q,precisionLoad]; positivity
  have hpriorQ : prior ≤ Q := by dsimp only [Q,precisionLoad]; linarith
  have hprod := mul_le_mul_of_nonneg_right hm.2 (show 0 ≤ Q+d+2 by positivity)
  have hL : Q/2-(R+36*(M+b)+d+prior+2) ≤
      Q-R-12*quenchMatrixCap m M b (Q+d) := by
    unfold quenchMatrixCap
    nlinarith
  have hVL : V ≤ Q-R-12*quenchMatrixCap m M b (Q+d) := by
    have hsame : Q=4*(R+36*(M+b)+d+prior+2+V+1) := rfl
    linarith
  have h := mul_le_mul_of_nonneg_left hVL (mul_nonneg hη.le hε.le)
  have hv : η*ε*V=1+6*ε*(d+R+12*Mr) := by
    dsimp only [V]
    field_simp
  rw [hv] at h
  exact ⟨hQ,hpriorQ,h⟩

end
end MindFormal.A695LogicPaper.TC7
