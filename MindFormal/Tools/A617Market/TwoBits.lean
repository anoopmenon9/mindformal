import MindFormal.Tools.A617Market.FiniteLaw

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A617Market
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {S Z : Type*} [Fintype S] [Fintype Z]

def fiberMass (P : S → ℝ) (record : S → Z) (z : Z) : ℝ :=
  ∑ s, if record s=z then P s else 0

def fiberMean (P : S → ℝ) (record : S → Z) (f : S → ℝ) (z : Z) : ℝ :=
  (∑ s, if record s=z then P s*f s else 0)/fiberMass P record z

def fiberVariance (P : S → ℝ) (record : S → Z) (f : S → ℝ) (z : Z) : ℝ :=
  (∑ s, if record s=z then P s*(f s-fiberMean P record f z)^2 else 0)/
    fiberMass P record z

theorem finite_conditioning_identity (P : S → ℝ) (record : S → Z) (f : S → ℝ)
    (hm : ∀ z, fiberMass P record z≠0) (g : Z → ℝ) :
    (∑ s, P s*f s*g (record s))=
      ∑ z, fiberMass P record z*fiberMean P record f z*g z := by
  simp only [fiberMean,mul_div_cancel₀ _ (hm _),mul_assoc]
  calc
    _ = ∑ s, ∑ z, if record s=z then P s*f s*g z else 0 := by simp [mul_assoc]
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_mul,ite_mul,zero_mul]

def privateCount (s : Bool × Bool) : Fin 3 :=
  ⟨s.1.toNat+s.2.toNat,by rcases s with ⟨x,y⟩; cases x <;> cases y <;> decide⟩

def firstBit (s : Bool × Bool) : ℝ := if s.1 then 1 else 0

/-- Independent fair bits have the four product weights 1/4. This is
conditioning on their exact count, rather than on a single paid price. -/
theorem two_bits_count_variance :
    (∀ z : Fin 3, fiberMean (fun _ : Bool × Bool ↦ (1/4:ℝ)) privateCount firstBit z=
      (z.val:ℝ)/2) ∧
    (∑ z : Fin 3, fiberMass (fun _ : Bool × Bool ↦ (1/4:ℝ)) privateCount z*
      fiberVariance (fun _ : Bool × Bool ↦ (1/4:ℝ)) privateCount firstBit z)=1/8 := by
  constructor
  · intro z
    fin_cases z <;> norm_num [fiberMean,fiberMass,privateCount,firstBit,Fintype.sum_prod_type,
      Fintype.sum_bool]
  · norm_num [fiberVariance,fiberMean,fiberMass,privateCount,firstBit,Fin.sum_univ_succ,
      Fintype.sum_prod_type,Fintype.sum_bool]

end
end MindFormal.A617Market
