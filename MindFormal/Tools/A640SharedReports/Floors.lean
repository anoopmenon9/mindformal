import MindFormal.Tools.A640SharedReports.Rectangles

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section

def floorTheta (ν g H α x0 b:ℝ) : ℝ :=
  g+(α-Real.exp (-ν*H)*x0+4*b)/(1-Real.exp (-ν*H))

theorem floor_lower_margin {ν g H α x0 b σ own rivals:ℝ}
    (hν:0<ν) (hH:0<H) (hσ:0<σ) (ho:0 ≤ own) (hr:0 ≤ rivals)
    (ht:0<floorTheta ν g H α x0 b)
    (hfloor:σ<own*(1-floorTheta ν g H α x0 b)/floorTheta ν g H α x0 b-rivals) :
    α<expConv ν x0 (fun _ ↦ max (own/(σ+own+rivals)-g) 0) H-4*b := by
  have hh:0<1-Real.exp (-ν*H):=by
    have he:Real.exp (-ν*H)<1:=Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hs:=floor_positive hσ ho hr ht hfloor
  have hd:= (div_lt_iff₀ hh).mp (show
    (α-Real.exp (-ν*H)*x0+4*b)/(1-Real.exp (-ν*H))<own/(σ+own+rivals)-g by
      dsimp [floorTheta] at hs
      linarith)
  rw [expConv_constant hν]
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left (own/(σ+own+rivals)-g) 0) hh.le]

theorem floor_upper_margin {ν g H α x0 b σ own rivals:ℝ}
    (hν:0<ν) (hH:0<H) (hσ:0<σ) (ho:0 ≤ own) (hr:0 ≤ rivals)
    (ht:0<floorTheta ν g H α x0 (-b))
    (hg:g<floorTheta ν g H α x0 (-b))
    (hfloor:own*(1-floorTheta ν g H α x0 (-b))/floorTheta ν g H α x0 (-b)-rivals<σ) :
    expConv ν x0 (fun _ ↦ max (own/(σ+own+rivals)-g) 0) H+4*b<α := by
  have hh:0<1-Real.exp (-ν*H):=by
    have he:Real.exp (-ν*H)<1:=Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hs:=floor_negative hσ ho hr ht hfloor
  have hm:max (own/(σ+own+rivals)-g) 0<floorTheta ν g H α x0 (-b)-g:=
    max_lt_iff.mpr ⟨by linarith,by linarith⟩
  have hd:(1-Real.exp (-ν*H))*max (own/(σ+own+rivals)-g) 0<
      α-Real.exp (-ν*H)*x0-4*b := by
    dsimp [floorTheta] at hm
    have he:=(lt_div_iff₀ hh).mp (show max (own/(σ+own+rivals)-g) 0<
      (α-Real.exp (-ν*H)*x0+4*(-b))/(1-Real.exp (-ν*H)) by linarith)
    nlinarith only [he]
  rw [expConv_constant hν]
  linarith

end
end MindFormal.A640SharedReports
