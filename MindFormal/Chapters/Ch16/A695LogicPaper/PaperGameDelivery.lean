import MindFormal.Chapters.Ch16.A695LogicPaper.DrawFamily
import MindFormal.Chapters.Ch16.A695LogicPaper.PaperCost

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper Logic.L82.Paper
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Reserved coordinates 0 and 3 are the distinct payment ports.
Every ordinary three-square view uses a coordinate at least 4. -/
def gameComputational (n : ℕ) : Finset (Fin (n+4)) :=
  Finset.univ.filter (fun i ↦ i≠0 ∧ i≠3)

def gameDelivery (n : ℕ) : (Fin (n+4) → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun := fun u b ↦ if b=0 then
    (∑ i∈gameComputational n,u i)+u 0 else
    (∑ i∈gameComputational n,deliveryWeight i*u i)+u 3
  map_add' := by
    intro u v
    ext b
    by_cases hb : b=0
    · simp [hb,Finset.sum_add_distrib];ring
    · simp [hb,mul_add,Finset.sum_add_distrib];ring
  map_smul' := by
    intro a u
    ext b
    by_cases hb : b=0
    · simp [hb,Finset.mul_sum,mul_add]
    · simp [hb,Finset.mul_sum,mul_add,mul_left_comm]

theorem game_delivery_nonnegative (n : ℕ) (u : Fin (n+4) → ℝ) (hu : 0 ≤ u) :
    0 ≤ gameDelivery n u := by
  intro b
  change 0 ≤ if b=0 then _ else _
  split_ifs
  · exact add_nonneg (Finset.sum_nonneg (fun i _ ↦ hu i)) (hu _)
  · exact add_nonneg (Finset.sum_nonneg (fun i _ ↦
      mul_nonneg (delivery_weight_positive i).le (hu i))) (hu _)

def gameParameters (n : ℕ) (P : EnvelopeParameters n) : EnvelopeParameters n :=
  {P with parameters := {P.parameters with
    κ := gameDelivery n
    κ_nonnegative := game_delivery_nonnegative n}}

theorem game_delivery_difference (n : ℕ) (u : Fin (n+4) → ℝ) (hpay : u 0=u 3) :
    gameDelivery n u 1-gameDelivery n u 0=
      ∑ i∈gameComputational n,((i.val : ℝ)/((n+4 : ℕ)+1 : ℝ))*u i := by
  simp only [gameDelivery,LinearMap.coe_mk,AddHom.coe_mk,
    show ¬(1 : Fin 2)=0 by decide,ite_false,ite_true,deliveryWeight,add_mul,one_mul,
    Finset.sum_add_distrib,hpay]
  ring

theorem game_delivery_bound (n : ℕ) (u : Fin (n+4) → ℝ) (hu : 0 ≤ u) (hpay : u 0=u 3) :
    0 ≤ gameDelivery n u 1-gameDelivery n u 0 ∧
      gameDelivery n u 1-gameDelivery n u 0 ≤ ∑ i,u i := by
  rw [game_delivery_difference n u hpay]
  have hden : (0 : ℝ)<((n+4 : ℕ)+1 : ℝ) := by positivity
  have hw (i : Fin (n+4)) :
      ((i.val : ℝ)/((n+4 : ℕ)+1 : ℝ))∈Icc (0 : ℝ) 1 := by
    refine ⟨by positivity,(div_le_one hden).mpr ?_⟩
    exact_mod_cast (show i.val ≤ (n+4)+1 by omega)
  refine ⟨Finset.sum_nonneg (fun i _ ↦ mul_nonneg (hw i).1 (hu i)),?_⟩
  calc
    _ ≤ ∑ i∈gameComputational n,u i := Finset.sum_le_sum (fun i _ ↦ by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw i).2 (hu i))
    _ ≤ ∑ i,u i := Finset.sum_le_univ_sum_of_nonneg (fun i ↦ hu i)

/-- Both payment inputs coincide even after an erroneous paper view.
Draw foregrounds use separate coordinates 1 and 2. -/
theorem game_code_equal {Γ : Type*} [Fintype Γ] (draw v : View Γ) :
    sensoryCode (viewCount Γ) (drawForeground draw v) 0=
      sensoryCode (viewCount Γ) (drawForeground draw v) 3 := by
  have hv0 := (viewPort_reserved v).1
  have hv3 : viewPort v≠(3 : Fin (viewCount Γ+4)) := by
    intro h
    have he:=congrArg Fin.val h
    have hv : 4 ≤ (viewPort v).val:=by simp [viewPort]
    norm_num [Nat.mod_eq_of_lt (by omega : 3<viewCount Γ+4)] at he
    omega
  have h01 : (0 : Fin (viewCount Γ+4))≠1:=by simp
  have h02 : (0 : Fin (viewCount Γ+4))≠2:=by
    simp [Fin.ext_iff,Nat.mod_eq_of_lt (by omega : 2<viewCount Γ+4)]
  have h31 : (3 : Fin (viewCount Γ+4))≠1:=by
    simp [Fin.ext_iff,Nat.mod_eq_of_lt (by omega : 1<viewCount Γ+4),
      Nat.mod_eq_of_lt (by omega : 3<viewCount Γ+4)]
  have h32 : (3 : Fin (viewCount Γ+4))≠2:=by
    simp [Fin.ext_iff,Nat.mod_eq_of_lt (by omega : 2<viewCount Γ+4),
      Nat.mod_eq_of_lt (by omega : 3<viewCount Γ+4)]
  unfold drawForeground
  split_ifs
  · simp [sensoryCode,h01,h02,h31,h32]
  · simp [sensoryCode,hv0.symm,hv3.symm]

theorem game_code_rate {Γ : Type*} [Fintype Γ] (draw v : View Γ) :
    0 ≤ gameDelivery (viewCount Γ) (sensoryCode (viewCount Γ) (drawForeground draw v)) 1-
      gameDelivery (viewCount Γ) (sensoryCode (viewCount Γ) (drawForeground draw v)) 0 ∧
    gameDelivery (viewCount Γ) (sensoryCode (viewCount Γ) (drawForeground draw v)) 1-
      gameDelivery (viewCount Γ) (sensoryCode (viewCount Γ) (drawForeground draw v)) 0 ≤ 9/4 := by
  have hb := game_delivery_bound (viewCount Γ) _
    (fun i ↦ (sensory_code_bounds _ _ i).1.le) (game_code_equal draw v)
  exact ⟨hb.1,hb.2.trans (sensory_sum_bound _ _ (draw_foreground_card draw v).2)⟩

end
end MindFormal.A695LogicPaper.PaperGames
