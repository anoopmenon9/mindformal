import MindFormal.Tools.RationalExpr
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Kernel arithmetic for the affine leading coefficients of a scaled
quadratic reference. No approximation or numerical equality test is used. -/
namespace MindFormal.CoholdingCH1.Affine
noncomputable section

structure Coefficients where
  a : ℚ
  b : ℚ
  ok : Bool

def compute : RExpr (Fin 2) → Coefficients
  | .const c => ⟨c,0,true⟩
  | .var i => ⟨0,1,decide (i = 1)⟩
  | .add f g => let x := compute f; let y := compute g
      ⟨x.a+y.a,x.b+y.b,x.ok && y.ok⟩
  | .mul f g => let x := compute f; let y := compute g
      ⟨x.a*y.a,x.a*y.b+x.b*y.a,x.ok && y.ok && decide (x.b*y.b = 0)⟩
  | _ => ⟨0,0,false⟩

theorem sound (f : RExpr (Fin 2)) (hf : (compute f).ok = true) (ρ : Fin 2 → ℝ) :
    f.eval ρ = (compute f).a+(compute f).b*ρ 1 := by
  induction f with
  | const c => simp [compute,RExpr.eval]
  | var i =>
    have hi : i = 1 := by simpa only [compute,decide_eq_true_eq] using hf
    subst i; simp [compute,RExpr.eval]
  | add f g ihf ihg =>
    have hh : (compute f).ok = true ∧ (compute g).ok = true := by
      simpa only [compute,Bool.and_eq_true] using hf
    simp only [compute,RExpr.eval,Rat.cast_add,ihf hh.1,ihg hh.2]
    ring
  | mul f g ihf ihg =>
    have hh : ((compute f).ok = true ∧ (compute g).ok = true) ∧
        (compute f).b*(compute g).b = 0 := by
      simpa only [compute,Bool.and_eq_true,decide_eq_true_eq] using hf
    have hz : ((compute f).b:ℝ)*(compute g).b = 0 := by exact_mod_cast hh.2
    simp only [RExpr.eval,ihf hh.1.1,ihg hh.1.2]
    calc
      _ = ((compute f).a:ℝ)*(compute g).a+
          (((compute f).a:ℝ)*(compute g).b+(compute f).b*(compute g).a)*ρ 1+
          (((compute f).b:ℝ)*(compute g).b)*(ρ 1)^2 := by ring
      _ = _ := by simp only [hz,zero_mul,add_zero,compute,Rat.cast_mul,Rat.cast_add]
  | pos f _ => simp [compute] at hf
  | abs f _ => simp [compute] at hf
  | inv f _ => simp [compute] at hf

end
end MindFormal.CoholdingCH1.Affine
