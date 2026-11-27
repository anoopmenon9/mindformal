import MindFormal.Tools.A695LogicPaper.NativeOptimizer

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram

/-- The shared counter chain and first-row initialization are charged once.
Every other tuple pays its complete arithmetic and control block. -/
theorem optimizer_integer_cap (Q m n : ℕ) :
    Q+(2*(m+1)+n*(2*(m+1)+2))+
      (Q+1)^(m+1)*(n*(2*(m+1)+2)+5*(m+1)+7)≤
        100*(m+1)*(n+1)*(Q+1)^(m+1) := by
  have arithmetic : ∀ Q m n N : ℕ,Q≤N → 1≤N →
      Q+(2*(m+1)+n*(2*(m+1)+2))+
        N*(n*(2*(m+1)+2)+5*(m+1)+7)≤100*(m+1)*(n+1)*N := by
    intro Q m n N hQ hN
    have hT : 1≤(m+1)*(n+1) := by
      have hh : 0<(m+1)*(n+1) := by positivity
      omega
    have hi : 2*(m+1)+n*(2*(m+1)+2)≤6*((m+1)*(n+1)) := by nlinarith
    have hs : n*(2*(m+1)+2)+5*(m+1)+7≤20*((m+1)*(n+1)) := by nlinarith
    have hm1 := Nat.mul_le_mul_left (6*((m+1)*(n+1))) hN
    have hm2 := Nat.mul_le_mul_right N hT
    have hm3 := Nat.mul_le_mul_left N hs
    nlinarith
  apply arithmetic
  · have h := le_self_pow₀ (by omega : 1≤Q+1) (by omega : m+1≠0)
    omega
  · have hh : 0<(Q+1)^(m+1) := by positivity
    omega

/-- Literal NOR costs are bounded from the actual emitted command list.
All intermediate arithmetic must fit; no carry, rejected tuple, or candidate
comparison is removed from this count. -/
theorem compiled_optimizer_cap {m n : ℕ} (Q : ℕ)
    (pay : Fin (m+1) → Fin (n+1) → ℕ)
    (table : Fin (m+1) → Fin (n+1) → ℚ) (zeroReg one fresh : ℕ) (v : Values)
    (hp : ∀ i j,pay i j<fresh) (hz : zeroReg<fresh) (ho : one<fresh)
    (hzero : v zeroReg=0) (hone : v one=1)
    (hpay : ∀ i j,v (pay i j)=SecurityProgram.encodedTable table i j)
    (b physicalZero physicalOne : ℕ) (placement : Placement b) :
    (compile b physicalZero physicalOne (nativeOptimize Q pay zeroReg one fresh).commands
      placement).code.length≤10000*(m+1)*(n+1)*(Q+1)^(m+1)*(b+1)^2 := by
  have hs := nativeOptimize_spec Q pay table zeroReg one fresh v hp hz ho hzero hone hpay
  have ha := compile_cost b physicalZero physicalOne
    (nativeOptimize Q pay zeroReg one fresh).commands placement
  rw [hs.1] at ha
  have hh := Nat.mul_le_mul_right (100*(b+1)^2) (optimizer_integer_cap Q m n)
  have he : 100*(m+1)*(n+1)*(Q+1)^(m+1)*(100*(b+1)^2)=
      10000*(m+1)*(n+1)*(Q+1)^(m+1)*(b+1)^2 := by ring
  rw [he] at hh
  exact ha.trans hh

end MindFormal.A695LogicPaper.IntegerProgram
