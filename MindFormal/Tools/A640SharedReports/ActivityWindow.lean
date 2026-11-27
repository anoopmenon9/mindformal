import MindFormal.Tools.A640SharedReports.Rectangles
import MindFormal.Tools.ScalarRestart

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory

/-- Every window uses a restriction of the same reflected path and the
same innovation. A whole-horizon absolute cap b gives a window increment
cap 2b and hence the displayed 4b activity bill. -/
theorem scalar_window_enclosure {H ν b lo hi:ℝ} (hH:0 ≤ H) (hν:0<ν)
    (x ξ:C(HorizonTime H,ℝ)) (f T:ℝ→ℝ)
    (D:ScalarDynamics hH x ξ f)
    (linear:∀ s:HorizonTime H,f s=ν*(T s-x s))
    (hb:0 ≤ b) (hlo:0 ≤ lo) (hhi:0 ≤ hi)
    (c t:HorizonTime H) (hct:c ≤ t)
    (bounds:∀ s:HorizonTime H,s∈Icc c t → lo ≤ T s ∧ T s ≤ hi)
    (noise:∀ s:HorizonTime H,s ≤ t → |ξ s-ξ ⟨0,le_rfl,hH⟩| ≤ b) :
    expConv ν (x c) (fun _ ↦ lo) ((t:ℝ)-c)-4*b ≤ x t ∧
      x t ≤ expConv ν (x c) (fun _ ↦ hi) ((t:ℝ)-c)+4*b := by
  let hW:=sub_nonneg.mpr c.property.2
  let e:HorizonTime (H-c):=⟨(t:ℝ)-c,sub_nonneg.mpr hct,
    sub_le_sub_right t.property.2 c⟩
  let o:HorizonTime (H-c):=⟨0,le_rfl,hW⟩
  have hz:shiftTime c o=c:=by apply Subtype.ext;exact add_zero _
  have he:shiftTime c e=t:=by apply Subtype.ext;dsimp [e,shiftTime];ring
  obtain ⟨xl,hxl,hDl⟩:=A641Awareness.reference_dynamics hW hν (D.nonnegative c)
    (fun _ ↦ lo) intervalIntegrable_const (fun _ _ ↦ hlo)
  obtain ⟨xu,hxu,hDu⟩:=A641Awareness.reference_dynamics hW hν (D.nonnegative c)
    (fun _ ↦ hi) intervalIntegrable_const (fun _ _ ↦ hhi)
  have hlin (s:HorizonTime (H-c)) :
      f ((c:ℝ)+s)=ν*(T ((c:ℝ)+s)-shiftPath c x s):=linear (shiftTime c s)
  have hn (s:HorizonTime (H-c)) (hs:s ≤ e) :
      |shiftPath c ξ s-shiftPath c ξ o| ≤ 2*b := by
    change |ξ (shiftTime c s)-ξ (shiftTime c o)| ≤ 2*b
    rw [hz]
    have ht:shiftTime c s ≤ t:=by
      change (c:ℝ)+s ≤ t
      have hse:(s:ℝ) ≤ (t:ℝ)-c:=hs
      linarith
    have h1:=noise (shiftTime c s) ht
    have h2:=noise c hct
    exact (abs_sub_le (ξ (shiftTime c s)) (ξ ⟨0,le_rfl,hH⟩) (ξ c)).trans (by
      rw [abs_sub_comm (ξ ⟨0,le_rfl,hH⟩) (ξ c)]
      linarith)
  have hh:=A641Awareness.ordered_scalar_enclosure hW hν.le
    (shiftPath c x) xl xu (shiftPath c ξ) (fun s ↦ f ((c:ℝ)+s))
    (fun s ↦ ν*(lo-expConv ν (x c) (fun _ ↦ lo) s))
    (fun s ↦ ν*(hi-expConv ν (x c) (fun _ ↦ hi) s))
    (fun s ↦ T ((c:ℝ)+s)) (fun _ ↦ lo) (fun _ ↦ hi)
    (D.shift c) hDl hDu hlin
    (fun s ↦ by rw [hxl]) (fun s ↦ by rw [hxu])
    (by
      simp only [hxl,hxu,expConv_zero]
      change x c ≤ x (shiftTime c o) ∧ x (shiftTime c o) ≤ x c
      rw [hz]
      exact ⟨le_rfl,le_rfl⟩)
    (by positivity : 0 ≤ 2*b) e (by
      intro s hs
      apply bounds (shiftTime c s)
      constructor
      · change (c:ℝ) ≤ c+s
        linarith [s.property.1]
      · change (c:ℝ)+s ≤ t
        have hse:(s:ℝ) ≤ (t:ℝ)-c:=hs
        linarith) hn
  rw [hxl,hxu] at hh
  change _ ≤ x (shiftTime c e) ∧ x (shiftTime c e) ≤ _ at hh
  rw [he] at hh
  simpa only [e,show 2*(2*b)=4*b by ring] using hh

end
end MindFormal.A640SharedReports
