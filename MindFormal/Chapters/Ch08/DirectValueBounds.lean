import MindFormal.Chapters.Ch08.ValueTransfer
import MindFormal.Tools.Corridor

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Coefficient estimates for (25), before any native noise/event assembly.
All contributors to the scalar residual are included. In particular, the
derivative term lambda*x is retained when activity is not quiet. -/
namespace MindFormal.DirectValueBounds
noncomputable section
open Set MeasureTheory
open scoped BigOperators Topology
variable {I : Type*} [Fintype I]

def writer (eta K : ℝ) (r gamma v : I → ℝ) (i : I) : ℝ :=
  eta * r i * (K + ∑ j, gamma j * v j)

/-- Splitting at the continuing reference bank retains the complete
moving-presence residual, without freezing another content's learning. -/
theorem writer_split (eta K : ℝ) (r rb gamma gb v vb : I → ℝ) (i : I) :
    writer eta K r gamma v i - writer eta K rb gb vb i =
      eta * r i * (∑ j, gamma j * (v j - vb j)) +
      eta * (r i - rb i) * (K + ∑ j, gb j * vb j) +
      eta * r i * (∑ j, (gamma j - gb j) * vb j) := by
  simp only [writer, mul_sub, sub_mul, Finset.sum_sub_distrib]
  ring

/-- The cancellation in lambda*x-a*(r-rbar) gives a*X, rather than
(lambda+a)*X. This is needed for the printed direct value budget. -/
theorem gamma_error {lam a X P x r rb : ℝ}
    (hlam : 0 ≤ lam) (ha : lam ≤ a) (hXP : X ≤ P)
    (hx : x ∈ Icc 0 X) (hr : r ∈ Icc 0 P) (hd : r - rb ∈ Icc 0 X) :
    |lam*x-a*r| ≤ a*P ∧ |(lam*x-a*r)-(-a*rb)| ≤ a*X := by
  have ha0 : 0 ≤ a := hlam.trans ha
  have hlx : lam*x ≤ a*X := mul_le_mul ha hx.2 hx.1 ha0
  have hap : a*X ≤ a*P := mul_le_mul_of_nonneg_left hXP ha0
  constructor
  · apply abs_le.mpr
    constructor
    · have h1 := mul_nonneg hlam hx.1
      have h2 := mul_le_mul_of_nonneg_left hr.2 ha0
      linarith
    · have h1 := mul_nonneg ha0 hr.1
      linarith
  · apply abs_le.mpr
    constructor
    · have h1 := mul_nonneg hlam hx.1
      have h2 := mul_le_mul_of_nonneg_left hd.2 ha0
      nlinarith only [h1,h2]
    · have h1 := mul_nonneg ha0 hd.1
      nlinarith only [hlx,h1]

theorem sum_product_bound (a v : I → ℝ) {A V : ℝ}
    (hA : 0 ≤ A) (hv : ∀ j, |v j| ≤ V) (ha : ∀ j, |a j| ≤ A) :
    |∑ j, a j*v j| ≤ Fintype.card I*A*V := by
  calc
    _ ≤ ∑ j, |a j*v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : I, A*V := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (ha j) (hv j) (abs_nonneg _) hA
    _ = _ := by simp; ring

/-- The value-dependent part of the error has exactly the source's
finite-content Lipschitz constant eta*m*a*P^2 when |gamma|<=a*P. -/
theorem linear_error_bound (eta : ℝ) (r gamma v vb : I → ℝ) (i : I)
    {P A : ℝ} (heta : 0 ≤ eta) (hP : 0 ≤ P) (hA : 0 ≤ A)
    (hr : |r i| ≤ P) (hg : ∀ j, |gamma j| ≤ A*P) :
    |eta*r i*(∑ j, gamma j*(v j-vb j))| ≤
      (eta*Fintype.card I*A*P^2)*‖v-vb‖ := by
  have hs := sum_product_bound gamma (v-vb) (mul_nonneg hA hP)
    (fun j ↦ by simpa only [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (v-vb) j) hg
  rw [abs_mul,abs_mul,abs_of_nonneg heta]
  calc
    _ ≤ (eta*P)*(Fintype.card I*(A*P)*‖v-vb‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hr heta) hs (abs_nonneg _)
        (mul_nonneg heta hP)
    _ = _ := by ring

/-- Expanding both coefficient differences yields (25)'s forcing
constant. The reference gamma=-a*rbar is bounded separately; its bank
continues to learn and is only enclosed by the declared V. -/
theorem coefficient_error_bound (eta K : ℝ) (r rb gamma gb vb : I → ℝ) (i : I)
    {P F X A V Kmax : ℝ}
    (heta : 0 ≤ eta) (hP : 0 ≤ P) (hF : 0 ≤ F) (hX : 0 ≤ X)
    (hA : 0 ≤ A)
    (hr : |r i| ≤ P) (hdr : |r i-rb i| ≤ X) (hK : |K| ≤ Kmax)
    (hgb : ∀ j, |gb j| ≤ A*F) (hdg : ∀ j, |gamma j-gb j| ≤ A*X)
    (hvb : ∀ j, |vb j| ≤ V) :
    |eta*(r i-rb i)*(K+∑ j, gb j*vb j) +
      eta*r i*(∑ j, (gamma j-gb j)*vb j)| ≤
      eta*X*(Kmax+Fintype.card I*A*(F+P)*V) := by
  have hs := sum_product_bound gb vb (mul_nonneg hA hF) hvb hgb
  have hd := sum_product_bound (gamma-gb) vb (mul_nonneg hA hX) hvb hdg
  have hk : |K+∑ j, gb j*vb j| ≤ Kmax+Fintype.card I*(A*F)*V :=
    (abs_add_le _ _).trans (add_le_add hK hs)
  calc
    _ ≤ |eta*(r i-rb i)*(K+∑ j, gb j*vb j)| +
        |eta*r i*(∑ j, (gamma j-gb j)*vb j)| := abs_add_le _ _
    _ ≤ (eta*X)*(Kmax+Fintype.card I*(A*F)*V) +
        (eta*P)*(Fintype.card I*(A*X)*V) := by
      simp only [abs_mul,abs_of_nonneg heta]
      apply add_le_add
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hdr heta) hk
          (abs_nonneg _) (mul_nonneg heta hX)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hr heta) hd
          (abs_nonneg _) (mul_nonneg heta hP)
    _ = _ := by ring

/-- A complete coefficient enclosure gives the full value drift error,
including the moving activity derivative, every donor and both error terms. -/
theorem writer_error_bound (eta K : ℝ) (r rb gamma gb v vb : I → ℝ) (i : I)
    {P F X A V Kmax : ℝ}
    (heta : 0 ≤ eta) (hP : 0 ≤ P) (hF : 0 ≤ F) (hX : 0 ≤ X)
    (hA : 0 ≤ A)
    (hr : |r i| ≤ P) (hdr : |r i-rb i| ≤ X) (hK : |K| ≤ Kmax)
    (hg : ∀ j, |gamma j| ≤ A*P) (hgb : ∀ j, |gb j| ≤ A*F)
    (hdg : ∀ j, |gamma j-gb j| ≤ A*X) (hvb : ∀ j, |vb j| ≤ V) :
    |writer eta K r gamma v i-writer eta K rb gb vb i| ≤
      (eta*Fintype.card I*A*P^2)*‖v-vb‖ +
        eta*X*(Kmax+Fintype.card I*A*(F+P)*V) := by
  rw [writer_split]
  rw [add_assoc]
  exact (abs_add_le _ _).trans (add_le_add
    (linear_error_bound eta r gamma v vb i heta hP hA hr hg)
    (coefficient_error_bound eta K r rb gamma gb vb i heta hP hF hX hA hr hdr hK hgb hdg hvb))

/-- The value-only Gronwall step has no reflection factor. Supplying
this integral inequality is not a full native certificate: its derivation
from actual III, the trace enclosure and the source event remains separate. -/
theorem value_gronwall {H z D L : ℝ} {e : ℝ → I → ℝ}
    (hz : 0 ≤ z) (hD : 0 ≤ D) (hL : 0 ≤ L) (he : Continuous e)
    (h : ∀ t ∈ Icc 0 H, ‖e t‖ ≤ z+D+L*∫ s in (0:ℝ)..t, ‖e s‖) :
    ∀ t ∈ Icc 0 H, ‖e t‖ ≤ (z+D)*Real.exp (L*t) :=
  pathwise_integral_gronwall (add_nonneg hz hD) hL (fun t ↦ ‖e t‖)
    he.norm (fun _ _ ↦ norm_nonneg _) h

end
end MindFormal.DirectValueBounds
