import MindFormal.Example.A640SharedReports.Acquisition
import MindFormal.Example.A640SharedReports.Blank
import MindFormal.Tools.A617Judgment.PulseBounds

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set MeasureTheory A617Judgment.SupportLearning
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {floor:Bool} {H:ℝ≥0} (R:LearningReference (comparisonData floor) H)
  (hstart:R.start.val=0) (hH:(1:ℝ)+1/5000≤H)
  (hxstart:∀ i,refX R 1 i≤3/25) (hrstart:∀ i,refR R 1 i≤3/25)
  (hWstart:∀ i j,|refW R 1 i j|≤11/1000000)
  (hu:∀ s∈Ioo (1:ℝ) (1+1/5000),R.input s=0)
include hstart hH hxstart hrstart hWstart hu

theorem stopped_preparation_blank {t:ℝ} (ht:t∈Icc 0 (1/5000))
    (hstop:∀ s∈Icc 0 t,∀ i j,|refW R (1+s) i j-refW R 1 i j|≤1/1000000)
    (i j:Fin 3):|refW R (1+t) i j-refW R 1 i j|≤1187/1000000000000:=by
  have hW:∀ s∈Icc 0 t,∀ i j,|refW R (1+s) i j|≤1/50000:=by
    intro s hs k l
    have hab:|refW R (1+s) k l|≤|refW R (1+s) k l-refW R 1 k l|+|refW R 1 k l|:=by
      simpa only [sub_add_cancel] using abs_add_le (refW R (1+s) k l-refW R 1 k l) (refW R 1 k l)
    linarith [hstop s hs k l,hWstart k l]
  have htH:(1:ℝ)+t≤H:=by linarith [ht.2]
  have bs:=ref_blank_caps R hstart (a:=1) (h:=t) (X:=3/25) (K:=1/50000)
    (by norm_num) ht.1 htH (by norm_num) (by norm_num) (by norm_num) hxstart hrstart
    (fun s hs ↦ hu s ⟨hs.1,by linarith [ht.2,hs.2]⟩)
    (fun s hs k l ↦ by
      have hh:=hW (s-1) ⟨by linarith [hs.1],by linarith [hs.2]⟩ k l
      simpa only [add_sub_cancel] using hh)
  have hb:=ref_relation_distance_bound R hstart i j (a:=1) (t:=t)
    (D:=teachingGain*(((3/2)*(1/50000)+1/2)*(3/25)*(3/25)+(1/2)*(1/50000)*(3/25)))
    (by norm_num) ht.1 htH (fun s hs ↦ by
      have hs':s-1∈Icc (0:ℝ) t:=⟨by linarith [hs.1],by linarith [hs.2]⟩
      have bss:=bs (s-1) hs'
      have hws:=hW (s-1) hs'
      simp only [add_sub_cancel] at bss hws
      exact ref_writer_blank_bound R (by norm_num) (by norm_num) (by norm_num)
        (hu s ⟨hs.1,by linarith [hs.2,ht.2]⟩) (fun k ↦ (bss k).1)
        (fun k ↦ (bss k).2) hws i j)
  have hm:teachingGain*(((3/2)*(1/50000)+1/2)*(3/25)*(3/25)+(1/2)*(1/50000)*(3/25))≤
      (824/1000000)*(((3/2)*(1/50000)+1/2)*(3/25)*(3/25)+(1/2)*(1/50000)*(3/25)):=
    mul_le_mul_of_nonneg_right teachingGain_upper.le (by norm_num)
  have hh:=mul_le_mul_of_nonneg_left hm ht.1
  nlinarith [ht.2]

/-- The blank interval's signed-link stopping box is removed. All entering
states and every D4 trace are carried through the original reference path. -/
theorem preparation_blank_closed:
    (∀ t∈Icc (0:ℝ) (1/5000),∀ i j,|refW R (1+t) i j-refW R 1 i j|<1/1000000) ∧
    (∀ t∈Icc (0:ℝ) (1/5000),∀ i j,|refW R (1+t) i j-refW R 1 i j|≤1187/1000000000000):=by
  let x:ℝ→(Fin 3×Fin 3→ℝ):=fun t p ↦ refW R (1+t) p.1 p.2-refW R 1 p.1 p.2
  have hxc:Continuous x:=by
    have hc:=refW_continuous R
    dsimp [x];fun_prop
  have hx0:x 0=0:=by ext p;simp [x]
  have hc:=coordinate_cap_close (T:=1/5000) (δ:=1187/1000000000000)
    (by norm_num) (by norm_num) (fun _:Fin 3×Fin 3 ↦ 1/1000000) (fun _ ↦ 0)
    (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)
    x (fun _ ↦ 0) hxc hx0 (fun _ _ _ ↦ by simp)
    (fun t ht hs p ↦ by
      simpa only [Pi.zero_apply,sub_zero] using
        stopped_preparation_blank R hstart hH hxstart hrstart hWstart hu ht
          (fun s hs' k l ↦ hs s hs' (k,l)) p.1 p.2)
  exact ⟨fun t ht k l ↦ hc.1 t ht (k,l),fun t ht k l ↦ by
    simpa only [Pi.zero_apply,sub_zero] using hc.2 t ht (k,l)⟩

theorem preparation_blank_pool:
    ∀ t∈Icc (0:ℝ) (1/5000),∀ i j,|refW R (1+t) i j|≤1/50000:=by
  have hc:=preparation_blank_closed R hstart hH hxstart hrstart hWstart hu
  intro t ht i j
  have hh:|refW R (1+t) i j|≤|refW R (1+t) i j-refW R 1 i j|+|refW R 1 i j|:=by
    simpa only [sub_add_cancel] using abs_add_le (refW R (1+t) i j-refW R 1 i j) (refW R 1 i j)
  linarith [hc.2 t ht i j,hWstart i j]

theorem preparation_blank_activity:
    ∀ t∈Icc (0:ℝ) (1/5000),∀ i,refX R (1+t) i≤
      (3/25)*Real.exp (-1000000*(1-3*(1/50000))*t):=by
  apply ref_blank_activity R (a:=1) (K:=1/50000) (by norm_num) (by norm_num) hH
    (by norm_num) (by norm_num) (by norm_num) hxstart hu
  intro s hs i j
  have hh:=preparation_blank_pool R hstart hH hxstart hrstart hWstart hu
    (s-1) ⟨by linarith [hs.1],by linarith [hs.2]⟩ i j
  simpa only [add_sub_cancel] using hh

theorem preparation_blank_trace:
    ∀ t∈Icc (0:ℝ) (1/5000),∀ i,refR R (1+t) i≤
      (3/25)*(1+1000000*t)*Real.exp (-1000000*(1-3*(1/50000))*t):=by
  apply ref_blank_trace R hstart (a:=1) (K:=1/50000) (by norm_num) (by norm_num) hH
    (by norm_num) (by norm_num) (by norm_num) hxstart hrstart hu
  intro s hs i j
  have hh:=preparation_blank_pool R hstart hH hxstart hrstart hWstart hu
    (s-1) ⟨by linarith [hs.1],by linarith [hs.2]⟩ i j
  simpa only [add_sub_cancel] using hh

end
end MindFormal.A640SharedReports.Source
