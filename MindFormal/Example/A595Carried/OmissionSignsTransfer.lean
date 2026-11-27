import MindFormal.Example.A595Carried.OmissionAwareness

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory OmissionLeading
open scoped NNReal

variable {N : ℕ} (F : Family N) (β : BindingInterval)

theorem Family.block_times (k : Fin N) :
    F.calendar.enter+(k : ℝ)*(10+F.calendar.γ) ∈ Icc (0 : ℝ) F.horizon ∧
      F.calendar.enter+(k : ℝ)*(10+F.calendar.γ)+10 ∈ Icc (0 : ℝ) F.horizon := by
  have ht := selected_block_times F.N_pos F.choice k
  refine ⟨F.practice_time ht.1,?_⟩
  simpa only [add_assoc,Family.calendar] using F.practice_time ht.2

/-- Every signed endpoint read pays two allowances from the smaller
order m squared budget, independently of the activity read budget. -/
theorem Family.sign_transfer (X : ℝ → State 2)
    (hx : ∀ t ∈ Icc (0 : ℝ) F.horizon,
      ‖X t - (reference (F.parameters β) F.calendar.display).state t‖ ≤ F.allowance) :
    ((β : ℝ) = 1/2 → ∀ k : Fin N,
      mindRelation (X (F.calendar.enter+(k : ℝ)*(10+F.calendar.γ)+10)) 1 0 <
        mindRelation (X (F.calendar.enter+(k : ℝ)*(10+F.calendar.γ))) 1 0) ∧
    ((β : ℝ) = 9/10 → ∀ k : Fin N,
      mindRelation (X (F.calendar.enter+(k : ℝ)*(10+F.calendar.γ))) 1 0 <
        mindRelation (X (F.calendar.enter+(k : ℝ)*(10+F.calendar.γ)+10)) 1 0) := by
  let P := F.parameters β
  let C := F.calendar
  let w := F.entry β
  let E := 2*writeError P (C.K P) C.d (C.N*C.γ) C.duration*C.duration
  have hw : P.m*uniformAcquisition/2 < w := F.entry_lower β
  have hw0 : 0 < w := F.entry_pos β
  have hm := P.m_pos
  have hk := uniformAcquisition_pos
  have hc := F.c_pos
  have hmargin : E < P.m^2*uniformAcquisition*F.c/32 :=
    selected_error_margin F.N_pos F.choice β.property (by norm_num : (0 : ℝ) ≤ 1) hc
  have hδ : F.allowance ≤ P.m^2*uniformAcquisition*F.c/64 := min_le_right _ _
  have hp' := mul_lt_mul_of_pos_right hw (show 0 < P.m*F.c/2 by positivity)
  have hcoord (t : ℝ) (ht : t ∈ Icc (0 : ℝ) F.horizon) :
      |mindRelation (X t) 1 0-mindRelation ((reference P C.display).state t) 1 0| ≤ F.allowance := by
    simpa only [Real.norm_eq_abs,mindRelation,Pi.sub_apply,P,C] using
      (norm_le_pi_norm _ (.inl (1,0) : Coord 2)).trans (hx t ht)
  constructor
  · intro hb k
    have ht := F.block_times k
    have ha := (abs_le.mp (hcoord _ ht.1)).1
    have hb' := (abs_le.mp (hcoord _ ht.2)).2
    have he := (abs_le.mp (selected_block_estimate F.N_pos F.choice β.property
      (by norm_num : (0 : ℝ) ≤ 1) k)).2
    have hs : F.c/2 < -blockNet (β : ℝ) k C.γ := by
      simpa only [hb,C,Family.calendar,selectedCalendar] using (F.choice.blocks k).1
    have hp := mul_lt_mul_of_pos_left hs (mul_pos hm hw0)
    change mindRelation ((reference P C.display).state
      (C.enter+((k : ℝ)*(10+C.γ)+10))) 1 0-
        mindRelation ((reference P C.display).state (C.enter+(k : ℝ)*(10+C.γ))) 1 0-
          P.m*w*blockNet (β : ℝ) k C.γ ≤ E at he
    rw [show C.enter+((k : ℝ)*(10+C.γ)+10)=C.enter+(k : ℝ)*(10+C.γ)+10 by ring] at he
    change mindRelation (X (C.enter+(k : ℝ)*(10+C.γ)+10)) 1 0 <
      mindRelation (X (C.enter+(k : ℝ)*(10+C.γ))) 1 0
    dsimp only [P,C,w,Family.parameters,Family.calendar,Family.entry] at *
    nlinarith
  · intro hb k
    have ht := F.block_times k
    have ha := (abs_le.mp (hcoord _ ht.1)).2
    have hb' := (abs_le.mp (hcoord _ ht.2)).1
    have he := (abs_le.mp (selected_block_estimate F.N_pos F.choice β.property
      (by norm_num : (0 : ℝ) ≤ 1) k)).1
    have hs : F.c/2 < blockNet (β : ℝ) k C.γ := by
      simpa only [hb,C,Family.calendar,selectedCalendar] using (F.choice.blocks k).2
    have hp := mul_lt_mul_of_pos_left hs (mul_pos hm hw0)
    change -E ≤ mindRelation ((reference P C.display).state
      (C.enter+((k : ℝ)*(10+C.γ)+10))) 1 0-
        mindRelation ((reference P C.display).state (C.enter+(k : ℝ)*(10+C.γ))) 1 0-
          P.m*w*blockNet (β : ℝ) k C.γ at he
    rw [show C.enter+((k : ℝ)*(10+C.γ)+10)=C.enter+(k : ℝ)*(10+C.γ)+10 by ring] at he
    change mindRelation (X (C.enter+(k : ℝ)*(10+C.γ))) 1 0 <
      mindRelation (X (C.enter+(k : ℝ)*(10+C.γ)+10)) 1 0
    dsimp only [P,C,w,Family.parameters,Family.calendar,Family.entry] at *
    nlinarith

end
end MindFormal.A595Carried.Omission
