import MindFormal.Chapters.Ch10.L82.PrimitiveFamily

set_option linter.style.header false
set_option linter.style.whitespace false

/-! CR0.2's two payment ports and unequal linear delivery. Every
computational display has positive delivery to both elements. A later
literal payment input changes the prescribed element, rather than a
world-side report or a supplied value jump. This is input algebra; the
resulting time evolution of III still belongs to the native run. -/
namespace MindFormal.Logic.L82.Paper
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq

def positivePayment (n : ℕ) : Fin (n+4) := ⟨n+2,by omega⟩
def negativePayment (n : ℕ) : Fin (n+4) := ⟨n+3,by omega⟩

def computationalPorts (n : ℕ) : Finset (Fin (n+4)) :=
  Finset.univ.filter fun i ↦ i.val<n+2

def deliveryWeight {n : ℕ} (i : Fin (n+4)) : ℝ := 1+i.val/((n+4:ℕ)+1:ℝ)

def paperDelivery (n : ℕ) : (Fin (n+4) → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun := fun u b ↦ if b=0 then
    (∑ i∈computationalPorts n,u i)+u (positivePayment n) else
    (∑ i∈computationalPorts n,deliveryWeight i*u i)+u (negativePayment n)
  map_add' := by
    intro u v
    ext b
    by_cases hb : b=0
    · simp [hb,Finset.sum_add_distrib]; ring
    · simp [hb,mul_add,Finset.sum_add_distrib]; ring
  map_smul' := by
    intro a u
    ext b
    by_cases hb : b=0
    · simp [hb,Finset.mul_sum,mul_add]
    · simp [hb,Finset.mul_sum,mul_add,mul_left_comm]

theorem delivery_weight_positive {n : ℕ} (i : Fin (n+4)) : 0<deliveryWeight i := by
  unfold deliveryWeight
  positivity

theorem paper_delivery_nonnegative (n : ℕ) (u : Fin (n+4) → ℝ) (hu : 0 ≤ u) :
    0 ≤ paperDelivery n u := by
  intro b
  change 0 ≤ if b=0 then _ else _
  split_ifs
  · exact add_nonneg (Finset.sum_nonneg fun i _ ↦ hu i) (hu _)
  · exact add_nonneg (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (delivery_weight_positive i).le (hu i)) (hu _)

theorem zero_port_computational (n : ℕ) : (0:Fin (n+4))∈computationalPorts n := by
  simp [computationalPorts]

theorem payment_ports_distinct (n : ℕ) : positivePayment n≠negativePayment n := by
  intro h
  have := congrArg Fin.val h
  simp [positivePayment,negativePayment] at this

theorem payment_ports_not_computational (n : ℕ) :
    positivePayment n∉computationalPorts n ∧ negativePayment n∉computationalPorts n := by
  simp [computationalPorts,positivePayment,negativePayment]

/-- Tonic input on even one computational port makes both actual
linear deliveries positive; learned values have not been held fixed. -/
theorem paper_delivery_positive (n : ℕ) (u : Fin (n+4) → ℝ)
    (hu : 0 ≤ u) (hzero : 0<u 0) : ∀ b,0<paperDelivery n u b := by
  have h₀ : 0<∑ i∈computationalPorts n,u i :=
    hzero.trans_le (Finset.single_le_sum (fun i _ ↦ hu i) (zero_port_computational n))
  have h₁ : 0<∑ i∈computationalPorts n,deliveryWeight i*u i :=
    (mul_pos (delivery_weight_positive 0) hzero).trans_le
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (delivery_weight_positive i).le (hu i))
        (zero_port_computational n))
  intro b
  change 0 < if b=0 then _ else _
  split_ifs
  · exact add_pos_of_pos_of_nonneg h₀ (hu _)
  · exact add_pos_of_pos_of_nonneg h₁ (hu _)

theorem positive_payment_element (n : ℕ) :
    paperDelivery n (Pi.single (positivePayment n) 1) 0=1 ∧
      paperDelivery n (Pi.single (positivePayment n) 1) 1=0 := by
  have hp := payment_ports_not_computational n
  constructor <;> simp [paperDelivery,Pi.single_apply,hp.1,payment_ports_distinct]

theorem negative_payment_element (n : ℕ) :
    paperDelivery n (Pi.single (negativePayment n) 1) 0=0 ∧
      paperDelivery n (Pi.single (negativePayment n) 1) 1=1 := by
  have hp := payment_ports_not_computational n
  constructor <;> simp [paperDelivery,Pi.single_apply,hp.2,payment_ports_distinct]

theorem positive_payment_increment (n : ℕ) (u : Fin (n+4) → ℝ) (a : ℝ) :
    paperDelivery n (u+a • Pi.single (positivePayment n) 1) 0=paperDelivery n u 0+a ∧
      paperDelivery n (u+a • Pi.single (positivePayment n) 1) 1=paperDelivery n u 1 := by
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    (positive_payment_element n).1,(positive_payment_element n).2,mul_one,mul_zero,add_zero]
  trivial

theorem negative_payment_increment (n : ℕ) (u : Fin (n+4) → ℝ) (a : ℝ) :
    paperDelivery n (u+a • Pi.single (negativePayment n) 1) 0=paperDelivery n u 0 ∧
      paperDelivery n (u+a • Pi.single (negativePayment n) 1) 1=paperDelivery n u 1+a := by
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    (negative_payment_element n).1,(negative_payment_element n).2,mul_one,mul_zero,add_zero]
  trivial

/-- The sensory code has fixed upper strength one even when the
foreground is a different command or has two members. -/
def sensoryCode (n : ℕ) (foreground : Finset (Fin (n+4))) (i : Fin (n+4)) : ℝ :=
  if i∈foreground then 1 else 1/sensoryGain (n+4)

theorem sensory_code_bounds (n : ℕ) (foreground : Finset (Fin (n+4))) (i : Fin (n+4)) :
    0<sensoryCode n foreground i ∧ sensoryCode n foreground i ≤ 1 := by
  have hg := sensory_gain_positive (n+4)
  unfold sensoryCode
  split_ifs
  · exact ⟨by norm_num,le_rfl⟩
  · refine ⟨div_pos one_pos hg,(div_le_one hg).mpr ?_⟩
    unfold sensoryGain
    norm_num
    positivity

theorem sensory_code_delivery (n : ℕ) (foreground : Finset (Fin (n+4))) :
    ∀ b,0<paperDelivery n (sensoryCode n foreground) b :=
  paper_delivery_positive n _ (fun i ↦ (sensory_code_bounds n foreground i).1.le)
    (sensory_code_bounds n foreground 0).1

end
end MindFormal.Logic.L82.Paper
