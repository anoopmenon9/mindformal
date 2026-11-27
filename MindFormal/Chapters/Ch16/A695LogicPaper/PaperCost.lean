import MindFormal.Chapters.Ch10.L82.PrimitiveDelivery

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Logic.L82.Paper
open scoped BigOperators

/-- Both payment ports are retained in the sum. This bound applies even
to erroneous displays and charges the absolute signed primary delivery. -/
theorem paper_delivery_difference_bound (n : ℕ) (u : Fin (n+4) → ℝ) (hu : 0≤u) :
    |paperDelivery n u 1-paperDelivery n u 0|≤∑ i,u i := by
  have hden : (0 : ℝ)<((n+4 : ℕ)+1 : ℝ) := by positivity
  have hw : ∀ i : Fin (n+4),0≤(i.val : ℝ)/((n+4 : ℕ)+1 : ℝ) ∧
      (i.val : ℝ)/((n+4 : ℕ)+1 : ℝ)≤1 := by
    intro i
    refine ⟨by positivity,(div_le_one hden).mpr ?_⟩
    exact_mod_cast (show i.val≤(n+4)+1 by omega)
  have hs : paperDelivery n u 1-paperDelivery n u 0=
      (∑ i∈computationalPorts n,((i.val : ℝ)/((n+4 : ℕ)+1 : ℝ))*u i)+
        u (negativePayment n)-u (positivePayment n) := by
    simp only [paperDelivery,LinearMap.coe_mk,AddHom.coe_mk,
      show ¬(1 : Fin 2)=0 by decide,ite_false,ite_true,deliveryWeight,add_mul,one_mul,
      Finset.sum_add_distrib]
    ring
  have hsum : (∑ i∈computationalPorts n,u i)+u (negativePayment n)+u (positivePayment n)=
      ∑ i,u i := by
    have hc : (computationalPorts n)ᶜ={negativePayment n,positivePayment n} := by
      ext i
      simp only [Finset.mem_compl,computationalPorts,Finset.mem_filter,Finset.mem_univ,
        true_and,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,
        negativePayment,positivePayment]
      omega
    have hne := payment_ports_distinct n
    have h := Finset.sum_add_sum_compl (computationalPorts n) u
    rw [hc,Finset.sum_pair hne.symm] at h
    simpa only [add_assoc] using h
  have hp : 0≤∑ i∈computationalPorts n,
      ((i.val : ℝ)/((n+4 : ℕ)+1 : ℝ))*u i :=
    Finset.sum_nonneg (fun i _ ↦ mul_nonneg (hw i).1 (hu i))
  have hcomp : (∑ i∈computationalPorts n,
      ((i.val : ℝ)/((n+4 : ℕ)+1 : ℝ))*u i)≤∑ i∈computationalPorts n,u i :=
    Finset.sum_le_sum (fun i _ ↦ (mul_le_mul_of_nonneg_right (hw i).2 (hu i)).trans_eq (one_mul _))
  rw [hs]
  calc
    _ ≤ |(∑ i∈computationalPorts n,
        ((i.val : ℝ)/((n+4 : ℕ)+1 : ℝ))*u i)+u (negativePayment n)|+
          |u (positivePayment n)| := by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le
          ((∑ i∈computationalPorts n,
            ((i.val : ℝ)/((n+4 : ℕ)+1 : ℝ))*u i)+u (negativePayment n))
              (-u (positivePayment n))
    _ = (∑ i∈computationalPorts n,
        ((i.val : ℝ)/((n+4 : ℕ)+1 : ℝ))*u i)+u (negativePayment n)+
          u (positivePayment n) := by
        rw [abs_of_nonneg (add_nonneg hp (hu _)),abs_of_nonneg (hu _)]
    _ ≤ (∑ i∈computationalPorts n,u i)+u (negativePayment n)+u (positivePayment n) := by
      linarith
    _ = _ := hsum

theorem sensory_sum_bound (n : ℕ) (fg : Finset (Fin (n+4))) (hfg : fg.card≤2) :
    (∑ i,sensoryCode n fg i)≤(9/4 : ℝ) := by
  have hg : 0<sensoryGain (n+4) := sensory_gain_positive _
  have hb : (∑ i,sensoryCode n fg i)≤(fg.card : ℝ)+(n+4 : ℕ)/sensoryGain (n+4) := by
    calc
      _ ≤ ∑ i : Fin (n+4),((if i∈fg then (1 : ℝ) else 0)+1/sensoryGain (n+4)) :=
        Finset.sum_le_sum (fun i _ ↦ by
          by_cases hi : i∈fg
          · simp only [sensoryCode,hi,ite_true]
            have h : 0≤1/sensoryGain (n+4) := by positivity
            linarith
          · simp only [sensoryCode,hi,ite_false,zero_add]; rfl)
      _ = _ := by simp [Finset.sum_add_distrib]; ring
  have hratio : ((n+4 : ℕ) : ℝ)/sensoryGain (n+4)≤1/4 := by
    apply (div_le_iff₀ hg).mpr
    unfold sensoryGain
    push_cast
    linarith
  have hf : (fg.card : ℝ)≤2 := by exact_mod_cast hfg
  linarith

/-- CRG.6's full 9/4 rate applies to every possible paper display,
including failed computation branches, with both actual payment elements. -/
theorem paper_processing_rate (n : ℕ) (fg : Finset (Fin (n+4))) (hfg : fg.card≤2) :
    |paperDelivery n (sensoryCode n fg) 1-paperDelivery n (sensoryCode n fg) 0|≤9/4 :=
  (paper_delivery_difference_bound n _ (fun i ↦ (sensory_code_bounds n fg i).1.le)).trans
    (sensory_sum_bound n fg hfg)

end
end MindFormal.A695LogicPaper.PrivatePaper
