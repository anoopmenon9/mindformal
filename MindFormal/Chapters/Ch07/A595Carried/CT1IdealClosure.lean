import MindFormal.Chapters.Ch07.A595Carried.CT1CalendarPlan

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set Filter
open scoped Topology BigOperators

variable {N : ℕ}

abbrev Bank (N : ℕ) := Fin N → Fin N → ℝ

def holdMap (a : Fin N → ℝ) (d : ℝ) (W : Bank N) : Bank N :=
  fun i ↦ coholdRow 1 (9/10) 0 (a i) a (W i) d

def attainable : Set (Bank N) := closure (Set.range (idealBank (N := N)))

theorem attainable_zero : (0 : Bank N) ∈ attainable := subset_closure ⟨[],rfl⟩

theorem holdMap_continuous (a : Fin N → ℝ) (d : ℝ) : Continuous (holdMap a d) := by
  unfold holdMap coholdRow
  fun_prop

theorem attainable_hold {W : Bank N} (hW : W ∈ attainable)
    (a : Fin N → ℝ) (ha : ∀ i,a i ∈ Icc 0 1) (hA : 0 < ∑ j,a j^2)
    {d : ℝ} (hd : 0 < d) : holdMap a d W ∈ attainable := by
  have hmem := mem_closure_image (holdMap_continuous a d).continuousAt hW
  apply closure_mono _ hmem
  rintro _ ⟨V,⟨bs,rfl⟩,rfl⟩
  exact ⟨⟨a,ha,hA,d,hd⟩::bs,rfl⟩

/-- The large-dose limit of the complete row. An inactive receiver
retains its orthogonal row component; it is never replaced by zero. -/
def holdLimit (a : Fin N → ℝ) (W : Bank N) : Bank N := fun i j ↦
  if a i=0 then W i j-(∑ l,a l*W i l)/(∑ l,a l^2)*a j
  else ((9/10)*a i/((1-9/10)*(∑ l,a l^2)+(9/10)*a i))*a j

theorem holdMap_tendsto (a : Fin N → ℝ) (ha : ∀ i,0 ≤ a i)
    (hA : 0 < ∑ j,a j^2) (W : Bank N) :
    Tendsto (fun d ↦ holdMap a d W) atTop (𝓝 (holdLimit a W)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have hd : 0 < (1-9/10)*(∑ l,a l^2)+(9/10)*a i := by
    nlinarith [ha i]
  have h₂ : Tendsto (fun d ↦ Real.exp (-(1*((1-9/10)*(∑ l,a l^2)+(9/10)*a i)*d)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,one_mul,neg_mul,id_eq] using
      (Real.tendsto_exp_atBot.comp
        ((tendsto_id : Tendsto (fun d : ℝ ↦ d) atTop atTop).const_mul_atTop_of_neg
          (neg_neg_of_pos hd)))
  by_cases hi : a i=0
  · have he := (tendsto_const_nhds (x := W i j-(∑ l,a l*W i l)/(∑ l,a l^2)*a j)).add
      (h₂.mul_const ((∑ l,a l*W i l)/(∑ l,a l^2)*a j))
    simpa only [holdMap,coholdRow,holdLimit,hi,mul_zero,zero_mul,neg_zero,Real.exp_zero,
      one_mul,add_zero,zero_div,ite_true] using he
  · have hai : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hi)
    have h₁ : Tendsto (fun d ↦ Real.exp (-(1*(9/10)*a i*d))) atTop (𝓝 0) := by
      simpa only [Function.comp_def,one_mul,neg_mul,id_eq] using
        (Real.tendsto_exp_atBot.comp
          ((tendsto_id : Tendsto (fun d : ℝ ↦ d) atTop atTop).const_mul_atTop_of_neg
            (by nlinarith : -((9/10)*a i) < 0)))
    have he := ((h₁.mul_const (W i j-(∑ l,a l*W i l)/(∑ l,a l^2)*a j)).add
      (h₂.mul_const ((∑ l,a l*W i l)/(∑ l,a l^2)*a j))).add
        ((((tendsto_const_nhds (x := (1 : ℝ))).sub h₂).mul_const
          ((9/10)*a i/((1-9/10)*(∑ l,a l^2)+(9/10)*a i))).mul_const (a j))
    simpa only [holdMap,coholdRow,holdLimit,hi,ite_false,mul_zero,zero_add,add_zero,
      zero_mul,one_mul,sub_zero] using he

theorem attainable_holdLimit {W : Bank N} (hW : W ∈ attainable)
    (a : Fin N → ℝ) (ha : ∀ i,a i ∈ Icc 0 1) (hA : 0 < ∑ j,a j^2) :
    holdLimit a W ∈ attainable := by
  exact isClosed_closure.mem_of_tendsto (holdMap_tendsto a (fun i ↦ (ha i).1) hA W)
    ((eventually_gt_atTop 0).mono fun d hd ↦ attainable_hold hW a ha hA hd)

theorem attainable_approx {W : Bank N} (hW : W ∈ attainable) {ε : ℝ} (hε : 0 < ε) :
    ∃ bs : List (TrainingBlock N),∀ i j,|idealBank bs i j-W i j| < ε := by
  obtain ⟨V,⟨bs,rfl⟩,hV⟩ := Metric.mem_closure_iff.mp hW ε hε
  refine ⟨bs,fun i j ↦ ?_⟩
  have he : ‖idealBank bs-W‖ < ε := by simpa only [dist_eq_norm,norm_sub_rev] using hV
  exact ((norm_le_pi_norm (idealBank bs-W) i).trans_lt he |>.trans_le' (norm_le_pi_norm
    ((idealBank bs-W) i) j))

end
end MindFormal.A595Carried.CT1
