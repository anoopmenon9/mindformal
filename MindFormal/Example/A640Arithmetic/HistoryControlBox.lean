import MindFormal.Example.A640Arithmetic.HistoryControlTargets

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Arithmetic.History
noncomputable section
open Set MeasureTheory TaskPreparations
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def controlRead (s : State) : Fin 5 → ℝ :=
  ![-mindActivity s 0,mindActivity s 0,mindActivity s 1,mindActivity s 2,mindActivity s 4]
def controlCap : Fin 5 → ℝ :=
  ![-1/10+1/1000000,13/100+1/1000000,13/100+1/1000000,17/500+1/1000000,29/250+1/1000000]

namespace Corridor
variable {G : PhysicalGlobalData 8 2 Unit Unit} (C : Corridor G false)
include C

/-- A first-exit argument closes the unbalanced control on the actual
path, retaining every writer and the complete variable pool. -/
theorem control_enclosure : ∀ r∈Icc (0:ℝ) 10,
    ControlBox (mindActivity (G.state (101+r))) ∧
      mindActivity (G.state (101+r)) 4 < 29/250+1/1000000 := by
  have hstart (k : Fin 5) : controlRead (G.state 101) k ≤ controlCap k := by
    have h0 := abs_lt.mp (C.entering_activity 0)
    have h1 := abs_lt.mp (C.entering_activity 1)
    have h2 := abs_lt.mp (C.entering_activity 2)
    have h4 := abs_lt.mp (C.entering_activity 4)
    fin_cases k <;> norm_num [controlRead,controlCap,preparationActivity,rootTiny] at * <;> linarith
  have hc (k : Fin 5) : Continuous (fun r : ℝ≥0 ↦ controlRead (G.state (101+r)) k) := by
    have ha (i : Fin 8) : Continuous (fun r : ℝ≥0 ↦ mindActivity (G.state (101+r)) i) :=
      (continuous_apply _).comp (G.state.continuous.comp
        (by fun_prop : Continuous (fun r : ℝ≥0 ↦ (101:ℝ)+r)))
    fin_cases k
    · convert (ha 0).neg using 1
      funext r
      rfl
    · convert ha 0 using 1
      funext r
      rfl
    · convert ha 1 using 1
      funext r
      rfl
    · convert ha 2 using 1
      funext r
      rfl
    · convert ha 4 using 1
      funext r
      rfl
  have htube := continuous_prefix_barrier (T:=10)
    (fun r k ↦ controlRead (G.state (101+r)) k) controlCap hc
    (fun k ↦ by simpa only [NNReal.coe_zero,add_zero] using hstart k) ?_
  · intro r hr
    have hs := htube r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    rw [Real.coe_toNNReal r hr.1] at hs
    have h0 := hs 0
    have h1 := hs 1
    have h2 := hs 2
    have h3 := hs 3
    have h4 := hs 4
    norm_num [controlRead,controlCap] at h0 h1 h2 h3 h4
    refine ⟨⟨fun i ↦ (G.realPath (101+r)).property.1 i,by linarith,
      by linarith,by linarith,by linarith⟩,?_⟩
    linarith
  intro t ht hclosed
  have htH : (t:ℝ) ≤ 10 := by exact_mod_cast ht
  have hbox (r : ℝ≥0) (hr : r ≤ t) : ControlBox (mindActivity (G.state (101+r))) := by
    have h0 := hclosed r hr 0
    have h1 := hclosed r hr 1
    have h2 := hclosed r hr 2
    have h3 := hclosed r hr 3
    norm_num [controlRead,controlCap] at h0 h1 h2 h3
    exact ⟨fun i ↦ (G.realPath (101+r)).property.1 i,by linarith,by linarith,by linarith,by linarith⟩
  have hfield {r : ℝ} (hr : r∈Ioc (0:ℝ) t) := C.control_targets
    (t:=r) ⟨hr.1,hr.2.trans htH⟩ (by
      simpa only [Real.coe_toNNReal r hr.1.le] using
        hbox r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2))
  have hn {r : ℝ} (hr : r∈Icc (101:ℝ) (101+t)) (i : Fin 8) :
      |G.driver r.toNNReal (.inr (.inl i))-G.driver (101:ℝ).toNNReal (.inr (.inl i))| ≤ 2*tiny := by
    have h0 := C.noise 101 (by norm_num) (.inr (.inl i))
    have h1 := C.noise r ⟨by linarith [hr.1],by linarith [hr.2]⟩ (.inr (.inl i))
    exact (abs_sub _ _).trans (by linarith)
  have upper (i : Fin 8) (top : ℝ) (htop : 0 ≤ top)
      (hinit : mindActivity (G.state 101) i ≤ top)
      (hT : ∀ r∈Ioc (0:ℝ) t,G.target i (101+r) ≤ top)
      (s : ℝ≥0) (hs : s ≤ t) : mindActivity (G.state (101+s)) i ≤ top+4*tiny := by
    have hsT : (s:ℝ) ≤ t := by exact_mod_cast hs
    have hx := G.activity_from_bounds i (a:=101) (t:=101+s) (lo:=0) (hi:=top) (b:=2*tiny)
      (by norm_num) (by linarith [s.coe_nonneg]) le_rfl htop htop (by norm_num [tiny])
      (fun r hr ↦ ⟨(G.target_bounds i r).1,by
        have hh := hT (r-101) ⟨by linarith [hr.1],by linarith [hr.2]⟩
        simpa only [show 101+(r-101)=r by ring] using hh⟩)
      (fun r hr ↦ hn ⟨hr.1,by linarith [hr.2]⟩ i)
    rw [C.data,nu] at hx
    norm_num only [referenceActivity,add_sub_cancel_left,neg_mul,one_mul] at hx
    have hm := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hinit) (Real.exp_pos (-(s:ℝ))).le
    linarith [hx.2]
  have lower (s : ℝ≥0) (hs : s ≤ t) :
      1/10-1/2000000-4*tiny ≤ mindActivity (G.state (101+s)) 0 := by
    have hsT : (s:ℝ) ≤ t := by exact_mod_cast hs
    have hinit : 1/10-1/2000000 ≤ mindActivity (G.state 101) 0 := by
      have hh := abs_lt.mp (C.entering_activity 0)
      norm_num [preparationActivity,rootTiny] at hh
      linarith
    have hx := G.activity_from_bounds 0 (a:=101) (t:=101+s)
      (lo:=1/10-1/2000000) (hi:=1) (b:=2*tiny)
      (by norm_num) (by linarith [s.coe_nonneg]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [tiny])
      (fun r hr ↦ ⟨by
        have hh := (hfield (r:=r-101) ⟨by linarith [hr.1],by linarith [hr.2]⟩).1.1
        simpa only [show 101+(r-101)=r by ring] using hh,by
          have hh := (G.target_bounds 0 r).2
          linarith [G.data.activity.g_pos]⟩)
      (fun r hr ↦ hn ⟨hr.1,by linarith [hr.2]⟩ 0)
    rw [C.data,nu] at hx
    norm_num only [referenceActivity,add_sub_cancel_left,neg_mul,one_mul] at hx
    have hm := mul_nonneg (sub_nonneg.mpr hinit) (Real.exp_pos (-(s:ℝ))).le
    linarith [hx.1]
  have hinit (i : Fin 8) (top : ℝ) (hgap : preparationActivity i+1/1000000 ≤ top) :
      mindActivity (G.state 101) i ≤ top := by
    have hh := (abs_lt.mp (C.entering_activity i)).2
    have he : 20000*rootTiny < 1/1000000 := by norm_num [rootTiny]
    linarith
  intro s hs k
  have hp := upper 0 (13/100) (by norm_num) (hinit 0 _ (by norm_num [preparationActivity]))
    (fun r hr ↦ (hfield hr).1.2) s hs
  have hh := upper 1 (13/100) (by norm_num) (hinit 1 _ (by norm_num [preparationActivity]))
    (fun r hr ↦ (hfield hr).2.1) s hs
  have hc := upper 2 (17/500) (by norm_num) (hinit 2 _ (by norm_num [preparationActivity]))
    (fun r hr ↦ (hfield hr).2.2.1) s hs
  have hd := upper 4 (29/250) (by norm_num) (hinit 4 _ (by norm_num [preparationActivity]))
    (fun r hr ↦ (hfield hr).2.2.2.1) s hs
  have hl := lower s hs
  fin_cases k <;> norm_num [controlRead,controlCap,tiny] at * <;> linarith

end Corridor
end
end MindFormal.A640Arithmetic.History
