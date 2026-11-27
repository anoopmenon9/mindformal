import MindFormal.Tools.RationalExpr
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! First-order arithmetic with a certified quadratic error. The positive
part and absolute value use their global Lipschitz property, so an actual
trajectory need not be assumed to stay on a prescribed smooth branch. -/
namespace MindFormal.CoholdingCH1.QuadraticJet
noncomputable section
open Set

def cadd : RExpr (Fin 2) → RExpr (Fin 2) → RExpr (Fin 2)
  | .const a, .const b => .const (a+b)
  | .const a, b => if a = 0 then b else .add (.const a) b
  | a, .const b => if b = 0 then a else .add a (.const b)
  | a,b => .add a b

def cmul : RExpr (Fin 2) → RExpr (Fin 2) → RExpr (Fin 2)
  | .const a, .const b => .const (a*b)
  | .const a, b => if a = 0 then .const 0 else if a = 1 then b else .mul (.const a) b
  | a, .const b => if b = 0 then .const 0 else if b = 1 then a else .mul a (.const b)
  | a,b => .mul a b

def cinv : RExpr (Fin 2) → RExpr (Fin 2)
  | .const a => .const a⁻¹
  | a => .inv a

theorem eval_cadd (a b : RExpr (Fin 2)) (ρ : Fin 2 → ℝ) :
    (cadd a b).eval ρ = a.eval ρ+b.eval ρ := by
  cases a <;> cases b <;> simp [cadd,RExpr.eval] <;> split_ifs <;> simp_all [RExpr.eval]

theorem eval_cmul (a b : RExpr (Fin 2)) (ρ : Fin 2 → ℝ) :
    (cmul a b).eval ρ = a.eval ρ*b.eval ρ := by
  cases a <;> cases b <;> simp [cmul,RExpr.eval] <;> split_ifs <;> simp_all [RExpr.eval]

theorem eval_cinv (a : RExpr (Fin 2)) (ρ : Fin 2 → ℝ) :
    (cinv a).eval ρ = (a.eval ρ)⁻¹ := by
  cases a <;> simp [cinv,RExpr.eval]

def cap : ℚ := 1/1000000
def box : Fin 2 → ℚ × ℚ := ![(0,cap),(0,40)]

structure Jet where
  a : RExpr (Fin 2)
  b : RExpr (Fin 2)
  k : ℚ
  ok : Bool

def Jet.linear (j : Jet) : RExpr (Fin 2) := cadd j.a (cmul (.var 0) j.b)
def mag (a : RExpr (Fin 2)) : ℚ := (a.bound box).mag

def Jet.add (x y : Jet) : Jet :=
  ⟨cadd x.a y.a,cadd x.b y.b,x.k+y.k,x.ok && y.ok⟩

def Jet.mul (_f g : RExpr (Fin 2)) (x y : Jet) : Jet :=
  ⟨cmul x.a y.a,cadd (cmul x.a y.b) (cmul x.b y.a),
    x.k*mag g+(mag x.a+cap*mag x.b)*y.k+mag x.b*mag y.b,
    x.ok && y.ok && (g.bound box).ok && (x.a.bound box).ok &&
      (x.b.bound box).ok && (y.b.bound box).ok⟩

def Jet.inverse (f : RExpr (Fin 2)) (x : Jet) : Jet :=
  ⟨cinv x.a,cmul (.const (-1)) (cmul x.b (cmul (cinv x.a) (cinv x.a))),
    (mag x.b*mag x.b+(mag x.a+cap*mag x.b)*x.k)/
      ((x.a.bound box).lo*(x.a.bound box).lo*(f.bound box).lo),
    x.ok && (f.bound box).ok && (x.a.bound box).ok && (x.b.bound box).ok &&
      decide (0 < (f.bound box).lo) && decide (0 < (x.a.bound box).lo)⟩

def Jet.branch (absolute : Bool) (x : Jet) : Jet :=
  if 0 ≤ (x.linear.bound box).lo then
    ⟨x.a,x.b,x.k,x.ok && (x.linear.bound box).ok⟩
  else if (x.linear.bound box).hi ≤ 0 then
    if absolute then
      ⟨cmul (.const (-1)) x.a,cmul (.const (-1)) x.b,x.k,
        x.ok && (x.linear.bound box).ok⟩
    else ⟨.const 0,.const 0,x.k,x.ok && (x.linear.bound box).ok⟩
  else ⟨.const 0,.const 0,0,false⟩

def compute : RExpr (Fin 2) → Jet
  | .const c => ⟨.const c,.const 0,0,true⟩
  | .var i => if i = 0 then ⟨.const 0,.const 1,0,true⟩
      else ⟨.var i,.const 0,0,true⟩
  | .add f g => (compute f).add (compute g)
  | .mul f g => Jet.mul f g (compute f) (compute g)
  | .inv f => (compute f).inverse f
  | .pos f => (compute f).branch false
  | .abs f => (compute f).branch true

def Valid (f : RExpr (Fin 2)) (j : Jet) (ρ : Fin 2 → ℝ) : Prop :=
  0 ≤ (j.k : ℝ) ∧ |f.eval ρ-j.a.eval ρ-ρ 0*j.b.eval ρ| ≤ j.k*(ρ 0)^2

theorem magnitude (f : RExpr (Fin 2)) (hf : (f.bound box).ok = true)
    (ρ : Fin 2 → ℝ) (hρ : RExpr.InBox box ρ) : |f.eval ρ| ≤ (mag f : ℝ) :=
  RExpr.abs_le_mag ((RExpr.bound_sound box f hf).1 ρ hρ)

theorem product_error {ε E F G A B C D K J a b d g : ℝ}
    (he : 0 ≤ ε) (heE : ε ≤ E) (hE : 0 ≤ E)
    (hK : 0 ≤ K) (_hJ : 0 ≤ J)
    (hf : |F-A-ε*B| ≤ K*ε^2) (hg : |G-C-ε*D| ≤ J*ε^2)
    (ha : |A| ≤ a) (hb : |B| ≤ b) (hd : |D| ≤ d) (hgg : |G| ≤ g) :
    |F*G-A*C-ε*(A*D+B*C)| ≤ (K*g+(a+E*b)*J+b*d)*ε^2 := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans hb
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hd
  have hg0 : 0 ≤ g := (abs_nonneg _).trans hgg
  have ha0 : 0 ≤ a := (abs_nonneg _).trans ha
  have hl : |A+ε*B| ≤ a+E*b := by
    calc |A+ε*B| ≤ |A|+|ε*B| := abs_add_le _ _
      _ = |A|+ε*|B| := by rw [abs_mul,abs_of_nonneg he]
      _ ≤ a+E*b := by gcongr
  calc
    _ = |(F-A-ε*B)*G+(A+ε*B)*(G-C-ε*D)+ε^2*B*D| := by congr 1; ring
    _ ≤ |F-A-ε*B| * |G|+|A+ε*B| * |G-C-ε*D|+ε^2*|B| * |D| := by
      have ht :=
        (abs_add_le ((F-A-ε*B)*G+(A+ε*B)*(G-C-ε*D)) (ε^2*B*D)).trans
          (add_le_add (abs_add_le _ _) le_rfl)
      rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ε)] at ht
      exact ht
    _ ≤ (K*ε^2)*g+(a+E*b)*(J*ε^2)+ε^2*b*d := by gcongr
    _ = _ := by ring

theorem inverse_error {ε E F A B K a b m n : ℝ}
    (he : 0 ≤ ε) (heE : ε ≤ E) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (hf : |F-A-ε*B| ≤ K*ε^2) (ha : |A| ≤ a) (hb : |B| ≤ b)
    (hm : 0 < m) (hn : 0 < n) (hAm : m ≤ A) (hFn : n ≤ F) :
    |F⁻¹-A⁻¹-ε*(-B*(A⁻¹*A⁻¹))| ≤
      ((b*b+(a+E*b)*K)/(m*m*n))*ε^2 := by
  have hA : 0 < A := hm.trans_le hAm
  have hF : 0 < F := hn.trans_le hFn
  have hb0 : 0 ≤ b := (abs_nonneg _).trans hb
  have ha0 : 0 ≤ a := (abs_nonneg _).trans ha
  have hnumer : |ε^2*B^2+(-A+ε*B)*(F-A-ε*B)| ≤
      (b*b+(a+E*b)*K)*ε^2 := by
    have hl : |-A+ε*B| ≤ a+E*b := by
      calc |-A+ε*B| ≤ |-A|+|ε*B| := abs_add_le _ _
        _ = |A|+ε*|B| := by rw [abs_neg,abs_mul,abs_of_nonneg he]
        _ ≤ a+E*b := by gcongr
    calc _ ≤ |ε^2*B^2|+|(-A+ε*B)*(F-A-ε*B)| := abs_add_le _ _
      _ = ε^2*(|B| * |B|)+|-A+ε*B| * |F-A-ε*B| := by
        rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ε),abs_pow]
        ring
      _ ≤ ε^2*(b*b)+(a+E*b)*(K*ε^2) := by gcongr
      _ = _ := by ring
  have hden : 0 < A^2*F := mul_pos (sq_pos_of_pos hA) hF
  have hden' : m*m*n ≤ A^2*F := by
    calc m*m*n ≤ A*A*F := by gcongr
      _ = _ := by ring
  have hnum0 : 0 ≤ (b*b+(a+E*b)*K)*ε^2 := by positivity
  calc
    _ = |(ε^2*B^2+(-A+ε*B)*(F-A-ε*B))/(A^2*F)| := by
      congr 1
      field_simp [hA.ne',hF.ne']
      ring
    _ = |ε^2*B^2+(-A+ε*B)*(F-A-ε*B)|/(A^2*F) := by
      rw [abs_div,abs_of_pos hden]
    _ ≤ ((b*b+(a+E*b)*K)*ε^2)/(m*m*n) :=
      div_le_div₀ (by positivity) hnumer (by positivity) hden'
    _ = _ := by ring

/-- Every successful finite computation supplies its complete error bound.
No differentiability at a positive-part or absolute-value corner is required. -/
theorem sound (f : RExpr (Fin 2)) (hf : (compute f).ok = true)
    (ρ : Fin 2 → ℝ) (hρ : RExpr.InBox box ρ) : Valid f (compute f) ρ := by
  have he : 0 ≤ ρ 0 := by simpa only [box,Matrix.cons_val_zero,Rat.cast_zero] using (hρ 0).1
  have heE : ρ 0 ≤ (cap : ℝ) := (hρ 0).2
  have hE : (0 : ℝ) ≤ cap := by norm_num [cap]
  induction f with
  | const c => simp [compute,Valid,RExpr.eval]
  | var i =>
    by_cases hi : i = 0
    · subst i; simp [compute,Valid,RExpr.eval]
    · simp [compute,hi,Valid,RExpr.eval]
  | add f g ihf ihg =>
    have hh : (compute f).ok = true ∧ (compute g).ok = true := by
      simpa only [compute,Jet.add,Bool.and_eq_true] using hf
    obtain ⟨hk,hf'⟩ := ihf hh.1
    obtain ⟨hj,hg'⟩ := ihg hh.2
    simp only [compute,Jet.add,Valid,eval_cadd,RExpr.eval,Rat.cast_add]
    refine ⟨add_nonneg hk hj,?_⟩
    calc _ = |(f.eval ρ-(compute f).a.eval ρ-ρ 0*(compute f).b.eval ρ)+
        (g.eval ρ-(compute g).a.eval ρ-ρ 0*(compute g).b.eval ρ)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  | mul f g ihf ihg =>
    have hh : (((((compute f).ok = true ∧ (compute g).ok = true) ∧
        (g.bound box).ok = true) ∧ ((compute f).a.bound box).ok = true) ∧
        ((compute f).b.bound box).ok = true) ∧ ((compute g).b.bound box).ok = true := by
      simpa only [compute,Jet.mul,Bool.and_eq_true] using hf
    obtain ⟨hk,hf'⟩ := ihf hh.1.1.1.1.1
    obtain ⟨hj,hg'⟩ := ihg hh.1.1.1.1.2
    have hgg := magnitude g hh.1.1.1.2 ρ hρ
    have ha := magnitude (compute f).a hh.1.1.2 ρ hρ
    have hb := magnitude (compute f).b hh.1.2 ρ hρ
    have hd := magnitude (compute g).b hh.2 ρ hρ
    have hgg0 := (abs_nonneg _).trans hgg
    have ha0 := (abs_nonneg _).trans ha
    have hb0 := (abs_nonneg _).trans hb
    have hd0 := (abs_nonneg _).trans hd
    have hh' := product_error he heE hE hk hj hf' hg' ha hb hd hgg
    simp only [compute,Jet.mul,Valid,eval_cadd,eval_cmul,RExpr.eval,
      Rat.cast_add,Rat.cast_mul]
    exact ⟨by positivity,hh'⟩
  | inv f ih =>
    have hh : (((((compute f).ok = true ∧ (f.bound box).ok = true) ∧
        ((compute f).a.bound box).ok = true) ∧ ((compute f).b.bound box).ok = true) ∧
        0 < (f.bound box).lo) ∧ 0 < ((compute f).a.bound box).lo := by
      simpa only [compute,Jet.inverse,Bool.and_eq_true,decide_eq_true_eq] using hf
    obtain ⟨hk,hf'⟩ := ih hh.1.1.1.1.1
    have ha := magnitude (compute f).a hh.1.1.1.2 ρ hρ
    have hb := magnitude (compute f).b hh.1.1.2 ρ hρ
    have ha0 := (abs_nonneg _).trans ha
    have hb0 := (abs_nonneg _).trans hb
    have hm : (0 : ℝ) < ((compute f).a.bound box).lo := by exact_mod_cast hh.2
    have hn : (0 : ℝ) < (f.bound box).lo := by exact_mod_cast hh.1.2
    have hAm := ((RExpr.bound_sound box (compute f).a hh.1.1.1.2).1 ρ hρ).1
    have hFn := ((RExpr.bound_sound box f hh.1.1.1.1.2).1 ρ hρ).1
    have hh' := inverse_error he heE hE hk hf' ha hb hm hn hAm hFn
    simp only [compute,Jet.inverse,Valid,eval_cmul,eval_cinv,RExpr.eval,
      Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_neg,Rat.cast_one]
    exact ⟨by positivity,by simpa only [neg_one_mul,neg_mul,one_mul] using hh'⟩
  | pos f ih =>
    by_cases hp : 0 ≤ ((compute f).linear.bound box).lo
    · have hh : (compute f).ok = true ∧ ((compute f).linear.bound box).ok = true := by
        simpa only [compute,Jet.branch,hp,ite_true,Bool.and_eq_true] using hf
      obtain ⟨hk,hf'⟩ := ih hh.1
      have hl := ((RExpr.bound_sound box (compute f).linear hh.2).1 ρ hρ).1
      have hl' : 0 ≤ (compute f).a.eval ρ+ρ 0*(compute f).b.eval ρ := by
        have hp' : (0 : ℝ) ≤ ((compute f).linear.bound box).lo := by exact_mod_cast hp
        simpa only [Jet.linear,eval_cadd,eval_cmul,RExpr.eval] using hp'.trans hl
      simp only [compute,Jet.branch,hp,ite_true,Valid,RExpr.eval]
      refine ⟨hk,?_⟩
      calc
        _ = |max (f.eval ρ) 0-max ((compute f).a.eval ρ+ρ 0*(compute f).b.eval ρ) 0| := by
          rw [max_eq_left hl']; congr 1; ring
        _ ≤ |f.eval ρ-((compute f).a.eval ρ+ρ 0*(compute f).b.eval ρ)| := abs_max_sub_max_le_abs _ _ _
        _ ≤ _ := by convert hf' using 1; congr 1; ring
    · by_cases hn : ((compute f).linear.bound box).hi ≤ 0
      · have hh : (compute f).ok = true ∧ ((compute f).linear.bound box).ok = true := by
          simpa only [compute,Jet.branch,hp,hn,ite_false,ite_true,Bool.false_eq_true,Bool.and_eq_true] using hf
        obtain ⟨hk,hf'⟩ := ih hh.1
        have hl := ((RExpr.bound_sound box (compute f).linear hh.2).1 ρ hρ).2
        have hl' : (compute f).a.eval ρ+ρ 0*(compute f).b.eval ρ ≤ 0 := by
          have hn' : (((compute f).linear.bound box).hi : ℝ) ≤ 0 := by exact_mod_cast hn
          simpa only [Jet.linear,eval_cadd,eval_cmul,RExpr.eval] using hl.trans hn'
        simp only [compute,Jet.branch,hp,hn,ite_false,ite_true,Valid,RExpr.eval,
          Bool.false_eq_true,Rat.cast_zero,mul_zero,sub_zero]
        refine ⟨hk,?_⟩
        calc _ = |max (f.eval ρ) 0-max ((compute f).a.eval ρ+ρ 0*(compute f).b.eval ρ) 0| := by rw [max_eq_right hl',sub_zero]
          _ ≤ |f.eval ρ-((compute f).a.eval ρ+ρ 0*(compute f).b.eval ρ)| := abs_max_sub_max_le_abs _ _ _
          _ ≤ _ := by convert hf' using 1; congr 1; ring
      · simp [compute,Jet.branch,hp,hn] at hf
  | abs f ih =>
    by_cases hp : 0 ≤ ((compute f).linear.bound box).lo
    · have hh : (compute f).ok = true ∧ ((compute f).linear.bound box).ok = true := by
        simpa only [compute,Jet.branch,hp,ite_true,Bool.and_eq_true] using hf
      obtain ⟨hk,hf'⟩ := ih hh.1
      have hl := ((RExpr.bound_sound box (compute f).linear hh.2).1 ρ hρ).1
      have hl' : 0 ≤ (compute f).a.eval ρ+ρ 0*(compute f).b.eval ρ := by
        have hp' : (0 : ℝ) ≤ ((compute f).linear.bound box).lo := by exact_mod_cast hp
        simpa only [Jet.linear,eval_cadd,eval_cmul,RExpr.eval] using hp'.trans hl
      simp only [compute,Jet.branch,hp,ite_true,Valid,RExpr.eval]
      refine ⟨hk,?_⟩
      calc
        _ = abs (abs (f.eval ρ)-abs ((compute f).a.eval ρ+ρ 0*(compute f).b.eval ρ)) := by
          rw [abs_of_nonneg hl']; congr 1; ring
        _ ≤ |f.eval ρ-((compute f).a.eval ρ+ρ 0*(compute f).b.eval ρ)| := abs_abs_sub_abs_le _ _
        _ ≤ _ := by convert hf' using 1; congr 1; ring
    · by_cases hn : ((compute f).linear.bound box).hi ≤ 0
      · have hh : (compute f).ok = true ∧ ((compute f).linear.bound box).ok = true := by
          simpa only [compute,Jet.branch,hp,hn,ite_false,ite_true,Bool.and_eq_true] using hf
        obtain ⟨hk,hf'⟩ := ih hh.1
        have hl := ((RExpr.bound_sound box (compute f).linear hh.2).1 ρ hρ).2
        have hl' : (compute f).a.eval ρ+ρ 0*(compute f).b.eval ρ ≤ 0 := by
          have hn' : (((compute f).linear.bound box).hi : ℝ) ≤ 0 := by exact_mod_cast hn
          simpa only [Jet.linear,eval_cadd,eval_cmul,RExpr.eval] using hl.trans hn'
        simp only [compute,Jet.branch,hp,hn,ite_false,ite_true,Valid,RExpr.eval,
          eval_cmul,Rat.cast_neg,Rat.cast_one,neg_one_mul]
        refine ⟨hk,?_⟩
        calc
          _ = abs (abs (f.eval ρ)-abs ((compute f).a.eval ρ+ρ 0*(compute f).b.eval ρ)) := by
            rw [abs_of_nonpos hl']; congr 1; ring
          _ ≤ |f.eval ρ-((compute f).a.eval ρ+ρ 0*(compute f).b.eval ρ)| := abs_abs_sub_abs_le _ _
          _ ≤ _ := by convert hf' using 1; congr 1; ring
      · simp [compute,Jet.branch,hp,hn] at hf

end
end MindFormal.CoholdingCH1.QuadraticJet
