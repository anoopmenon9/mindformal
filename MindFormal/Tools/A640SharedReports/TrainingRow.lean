import MindFormal.Tools.A640SharedReports.AcquisitionConstants

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open scoped BigOperators

def trainingBracket (x r:Fin 3→ℝ) (W:Fin 3→Fin 3→ℝ) (i j:Fin 3):ℝ:=
  (1/2)*r j*(teachingInput-∑ k,W i k*x k)+(1/2)*x i*(r j-W i j)

theorem training_constant (w:ℝ) (i j:Fin 3):
    trainingBracket (fun _ ↦ 1/10) (fun _ ↦ 1/10) (fun _ _ ↦ w) i j=
      (13/200)*(teachingLimit-w):=by
  simp [trainingBracket,teachingLimit]
  ring

/-- The complete row is compared with the held activity/trace row, retaining
all three prediction terms and the binding term. -/
theorem training_bracket_distance (x r:Fin 3→ℝ) (W:Fin 3→Fin 3→ℝ)
    (w dx dr dw:ℝ) (hdx:0≤dx) (hdr:0≤dr) (hdw:0≤dw)
    (hr:∀ j,|r j|≤3/25) (hW:∀ i j,|W i j|≤1/50000)
    (hx:∀ i,|x i-1/10|≤dx) (hrd:∀ j,|r j-1/10|≤dr)
    (hWd:∀ i j,|W i j-w|≤dw) (i j:Fin 3):
    |trainingBracket x r W i j-(13/200)*(teachingLimit-w)|≤
      (601/10000)*dx+(263/2000)*dr+(51/625)*dw:=by
  have hsum (f:Fin 3→ℝ) {C:ℝ} (hb:∀ k,|f k|≤C):|∑ k,f k|≤3*C:=by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Fin 3,C:=Finset.sum_le_sum fun k _ ↦ hb k
      _ = _:=by simp
  have hsW:|∑ k,W i k|≤3*(1/50000):=hsum _ (hW i)
  have hsX:|∑ k,W i k*(x k-1/10)|≤3*((1/50000)*dx):=hsum _ (fun k ↦ by
    rw [abs_mul];exact mul_le_mul (hW i k) (hx k) (abs_nonneg _) (by norm_num))
  have hsD:|∑ k,(W i k-w)|≤3*dw:=hsum _ (hWd i)
  have hxpart:|-(1/2)*r j*(∑ k,W i k*(x k-1/10))+
      (1/2)*(x i-1/10)*(r j-W i j)|≤(601/10000)*dx:=by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_mul]
    norm_num
    have h1:=mul_le_mul (hr j) hsX (abs_nonneg _) (by norm_num : (0:ℝ)≤3/25)
    have h2:=mul_le_mul (hx i) ((abs_sub _ _).trans (add_le_add (hr j) (hW i j)))
      (abs_nonneg _) hdx
    nlinarith
  have hrpart:|(1/2)*(r j-1/10)*(teachingInput-(1/10)*∑ k,W i k)+
      (1/20)*(r j-1/10)|≤(263/2000)*dr:=by
    have hU:0≤teachingInput:=teachingInput_bounds.1.le
    have hUb:teachingInput≤1429/10000:=by norm_num [teachingInput]
    have hh:|teachingInput-(1/10)*∑ k,W i k|≤1429/10000+(1/10)*(3*(1/50000)):=by
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg hU,abs_mul]
      norm_num
      nlinarith
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_mul]
    norm_num
    have h1:=mul_le_mul (hrd j) hh (abs_nonneg _) hdr
    nlinarith [hrd j]
  have hwpart:|-(1/200)*(∑ k,(W i k-w))-(1/20)*(W i j-w)|≤(51/625)*dw:=by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    norm_num
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at hsD
    norm_num at hsD
    nlinarith [hsD,hWd i j]
  have hsum1:(∑ k,W i k*(x k-1/10))=(∑ k,W i k*x k)-(1/10)*(∑ k,W i k):=by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    ring
  have hsum2:(∑ k,(W i k-w))=(∑ k,W i k)-3*w:=by simp [Finset.sum_sub_distrib]
  have he:trainingBracket x r W i j-(13/200)*(teachingLimit-w)=
      (-(1/2)*r j*(∑ k,W i k*(x k-1/10))+(1/2)*(x i-1/10)*(r j-W i j))+
      ((1/2)*(r j-1/10)*(teachingInput-(1/10)*∑ k,W i k)+(1/20)*(r j-1/10))+
      (-(1/200)*(∑ k,(W i k-w))-(1/20)*(W i j-w)):=by
    rw [hsum1,hsum2]
    unfold trainingBracket teachingLimit
    ring
  rw [he]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add hxpart hrpart) hwpart)

end
end MindFormal.A640SharedReports
