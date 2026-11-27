import MindFormal.Chapters.Ch07.A595Carried.CT1FrozenProbe
import MindFormal.Chapters.Ch07.A595Carried.CT1BankBounds

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory CoholdingExample ConceptPreparation AccessibleOutcome
open scoped NNReal BigOperators

variable {N : ℕ}

/-- A row error is charged in every transformed receiver and in the full
normalizing pool. This is independent of signs in either relation bank. -/
theorem frozenTarget_bank_error (W V : Bank N) (x : Fin N → ℝ)
    (hx : ∀ i,x i ∈ Icc 0 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hW : ∀ i j,|W i j-V i j| ≤ ρ) (i : Fin N) :
    |frozenTarget W x i-frozenTarget V x i| ≤ (N : ℝ)^2/(17/1000)*ρ := by
  have hin (l : Fin N) : |frozenInputs W x l-frozenInputs V x l| ≤ N*ρ := by
    apply (abs_max_sub_max_le_abs _ _ 0).trans
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j,|W l j*x j-V l j*x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N,ρ := by
        apply Finset.sum_le_sum
        intro j _
        rw [← sub_mul,abs_mul,abs_of_nonneg (hx j).1]
        exact (mul_le_mul (hW l j) (hx j).2 (hx j).1 hρ).trans_eq (mul_one ρ)
      _ = _ := by simp
  have ht := normalizedTarget_lipschitz (σ := (17/1000 : ℝ)) (g := 1/10)
    (by norm_num) (frozenInputs W x) (frozenInputs V x)
    (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _) i
  calc
    _ ≤ (1/(17/1000 : ℝ))*∑ l,|frozenInputs W x l-frozenInputs V x l| := ht
    _ ≤ (1/(17/1000 : ℝ))*∑ _ : Fin N,(N : ℝ)*ρ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ hin l) (by norm_num)
    _ = _ := by simp; ring

namespace ControlledBank
variable {P : Parameters} {H : ℝ≥0} {S : PhysicalState N 1 Unit Unit}
    {x : ℝ → Fin N → ℝ} (B : ControlledBank P H S x (fun _ ↦ 0))

def path : C(HorizonTime H,State N) :=
  ⟨fun t ↦ B.state t,B.continuous.comp continuous_subtype_val⟩

theorem bank_increment (hS : ∀ i,mindTrace S.val i () ≤ 1)
    (hx : ∀ t ∈ Icc (0 : ℝ) H,∀ i,x t i ∈ Icc 0 1)
    {K : ℝ} (hW : ∀ t ∈ Icc (0 : ℝ) H,‖fullBank (B.state t)‖ ≤ K)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    ‖fullBank (B.state t)-fullBank S.val‖ ≤
      t*(calendarRelationL N P 1 1*K+calendarRelationM P 1 1 0) := by
  have hb := calendar_transition_bound P (H := H)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 0)
    x (fun s i ↦ mindTrace (B.state s) i ()) (fun _ ↦ 0)
    B.activity_continuous B.trace_continuous continuous_const
    (fun s ↦ fullBank (B.state s)) (fullBank_continuous.comp B.continuous) (fullBank S.val)
    (fun s hs i ↦ by
      rw [abs_of_nonneg (hx s ⟨hs.1,hs.2.trans ht.2⟩ i).1]
      exact (hx s ⟨hs.1,hs.2.trans ht.2⟩ i).2)
    (fun s hs i ↦ by
      rw [abs_of_nonneg (B.trace_unit hS hx ⟨hs.1,hs.2.trans ht.2⟩ i).1]
      exact (B.trace_unit hS hx ⟨hs.1,hs.2.trans ht.2⟩ i).2)
    (by intro _ _ _; norm_num) (fun s hs ↦ hW s ⟨hs.1,hs.2.trans ht.2⟩)
    (fun _ hs ↦ B.bank_equation continuous_const hs) ⟨le_rfl,H.coe_nonneg⟩ ht
  simpa only [B.initial,sub_zero] using hb

end ControlledBank
end
end MindFormal.A595Carried.CT1
