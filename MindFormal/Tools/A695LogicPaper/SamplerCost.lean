import MindFormal.Tools.A695LogicPaper.NativeSampler

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram

theorem sampler_integer_cap (m attempts : ℕ) :
    5*attempts+4*m+1≤100*(m+attempts+2) := by omega

/-- The complete rejection and selection circuit satisfies the printed
cap, including the found flag, all later rejected/unused candidates and
computed row labels. The bit width includes every intermediate value. -/
theorem compiled_sampler_cap {m : ℕ} (counts : Fin (m+1) → ℕ)
    (zeroReg one bound : ℕ) (candidates : List ℕ) (fresh Q : ℕ) (v : Values)
    (hc : ∀ i,counts i<fresh) (hz : zeroReg<fresh) (ho : one<fresh) (hq : bound<fresh)
    (hx : ∀ r∈candidates,r<fresh) (hzero : v zeroReg=0) (hone : v one=1)
    (hbound : v bound+1=Q) (b physicalZero physicalOne : ℕ) (placement : Placement b) :
    (compile b physicalZero physicalOne
      (nativeSampler counts zeroReg one bound candidates fresh).commands placement).code.length≤
        10000*(m+candidates.length+2)*(b+1)^2 := by
  have hs := nativeSampler_spec counts zeroReg one bound candidates fresh Q v
    hc hz ho hq hx hzero hone hbound
  have ha := compile_cost b physicalZero physicalOne
    (nativeSampler counts zeroReg one bound candidates fresh).commands placement
  rw [hs.1] at ha
  have hh := Nat.mul_le_mul_right (100*(b+1)^2) (sampler_integer_cap m candidates.length)
  have he : 100*(m+candidates.length+2)*(100*(b+1)^2)=
      10000*(m+candidates.length+2)*(b+1)^2 := by ring
  rw [he] at hh
  exact ha.trans hh

end MindFormal.A695LogicPaper.IntegerProgram
