import MindFormal.Chapters.Ch07.A595Carried.CT1FrozenExtension

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory CoholdingExample ConceptPreparation AccessibleOutcome
open scoped NNReal BigOperators

variable {N : ℕ}

def probeBankBound (W : Bank N) (H : ℝ≥0) : ℝ :=
  (‖W‖+1+(9/10)*(H : ℝ))*Real.exp (((1/10)*(N : ℝ)+9/10)*H)

def probeWriteBound (W : Bank N) (H : ℝ≥0) : ℝ :=
  ((1/10)*(N : ℝ)+9/10)*probeBankBound W H+9/10

namespace ControlledBank
variable {P : Parameters} {H : ℝ≥0} {S : PhysicalState N 1 Unit Unit}
  {x : ℝ → Fin N → ℝ} (B : ControlledBank P H S x (fun _ ↦ 0))

theorem probe_bank_bound (hm : (P.m : ℝ) ≤ 1) (W : Bank N)
    (hS : ∀ i,mindTrace S.val i () ≤ 1)
    (hx : ∀ t ∈ Icc (0 : ℝ) H,∀ i,x t i ∈ Icc 0 1)
    (hW : ∀ i j,|mindRelation S.val i j-W i j| ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    ‖fullBank (B.state t)‖ ≤ probeBankBound W H := by
  have hs : ‖fullBank S.val‖ ≤ ‖W‖+1 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro ij
    change |mindRelation S.val ij.1 ij.2| ≤ ‖W‖+1
    have hw := (norm_le_pi_norm (W ij.1) ij.2).trans (norm_le_pi_norm W ij.1)
    change |W ij.1 ij.2| ≤ ‖W‖ at hw
    have hh := (abs_sub_le (mindRelation S.val ij.1 ij.2) (W ij.1 ij.2) 0)
    simp only [sub_zero] at hh
    exact (hh.trans (add_le_add (hW ij.1 ij.2) hw)).trans_eq (add_comm 1 ‖W‖)
  have hb := B.dose_bound hS hx continuous_const (fun _ ↦ rfl)
    (show (P.m : ℝ)*H ≤ H from mul_le_of_le_one_left H.coe_nonneg hm) ht
  exact hb.trans (mul_le_mul_of_nonneg_right (add_le_add hs le_rfl) (Real.exp_pos _).le)

theorem probe_bank_error (hm : (P.m : ℝ) ≤ 1) (W : Bank N)
    (hS : ∀ i,mindTrace S.val i () ≤ 1)
    (hx : ∀ t ∈ Icc (0 : ℝ) H,∀ i,x t i ∈ Icc 0 1)
    {ε : ℝ} (hε : ε ≤ 1) (hW : ∀ i j,|mindRelation S.val i j-W i j| ≤ ε)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (i j : Fin N) :
    |mindRelation (B.state t) i j-W i j| ≤ ε+(P.m : ℝ)*H*probeWriteBound W H := by
  have hb := B.bank_increment hS hx
    (fun s hs ↦ B.probe_bank_bound hm W hS hx (fun i j ↦ (hW i j).trans hε) hs) ht
  have hc := (norm_le_pi_norm (fullBank (B.state t)-fullBank S.val) (i,j)).trans hb
  change |mindRelation (B.state t) i j-mindRelation S.val i j| ≤ _ at hc
  have hm₀ : 0 ≤ (P.m : ℝ) := by exact_mod_cast P.m_pos.le
  have hwrite : calendarRelationL N P 1 1*probeBankBound W H+calendarRelationM P 1 1 0=
      (P.m : ℝ)*probeWriteBound W H := by
    dsimp only [calendarRelationL,calendarRelationM,probeWriteBound]
    ring
  rw [hwrite] at hc
  have hC : 0 ≤ probeWriteBound W H := by
    unfold probeWriteBound probeBankBound
    positivity
  apply (abs_sub_le _ (mindRelation S.val i j) _).trans
  exact (add_le_add hc (hW i j)).trans (by
    have hh := mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hm₀ hC)
    nlinarith)

end ControlledBank
end
end MindFormal.A595Carried.CT1
