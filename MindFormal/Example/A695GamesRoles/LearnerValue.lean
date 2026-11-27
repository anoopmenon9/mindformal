import MindFormal.Example.A695GamesRoles.LearnerBounds

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory CountableContinuationRepair RetainedEligibility
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable (G : SharpPath 7 2 Unit Unit) {K : ℕ} {arm : Bool}
    {epsilon H noise : ℝ} (he : epsilon ∈ Ioc (0 : ℝ) 1)
    (hn : noise ∈ Icc (0 : ℝ) (1 / 10))
    (hnoise : ∀ t ∈ Icc 0 H, ∀ c, |G.driver t.toNNReal c| ≤ noise)
    (hH : 0 ≤ H)
    (hk : ∀ t ∈ Icc 0 H, ∀ b, reward K (G.input t) b ∈ Icc (0 : ℝ) 28)

include hn hnoise hH hk in
theorem focal_value_bound
    (hd : G.data = nativeData 0 K epsilon he.1) (hs : G.state 0 = start arm 0) :
    ∀ t ∈ Icc 0 H, ∀ i b, |mindValue (G.state t) i b ()| ≤
      (H*(3000000*epsilon^6)+noise)*Real.exp (10000*epsilon^6*t) := by
  let row : Fin 7×Fin 2 → Coord := fun ib ↦ .inr (.inr (.inl (ib.1,ib.2,())))
  have hzero (i : Fin 7) (b : Fin 2) : mindValue (G.state 0) i b ()=0 := by
    simp [hs,start,mindValue,focalStart]
  have he6 : 0 ≤ epsilon^6 := pow_nonneg he.1.le 6
  have hg : epsilon^3 ∈ Icc (0 : ℝ) 1 := ⟨pow_nonneg he.1.le 3,pow_le_one₀ he.1.le he.2⟩
  have hbound : ∀ s ∈ Icc 0 H, ∀ ib : Fin 7×Fin 2,
      |assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (row ib)| ≤
        (10000*epsilon^6)*‖rowDisplacement G row s‖+3000000*epsilon^6 := by
    rintro s hst ⟨i,b⟩
    have hb := activity_trace_bound G he hd hs hn hnoise s hst
    have heta : (epsilon^6*(if b=0 then 36 else 72)) ∈ Icc (0 : ℝ) (72*epsilon^6) := by
      split_ifs <;> constructor <;> nlinarith
    have hh := movingWrite_error_scaled (E := ‖rowDisplacement G row s‖) he6 heta
      (by rw [abs_of_nonneg (hk s hst b).1]; exact (hk s hst b).2) hg (norm_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 2)
      (mindActivity (G.state s)) (fun j ↦ mindTrace (G.state s) j ()) 0
      (fun j ↦ mindValue (G.state s) j b ()) 0
      hb.1 (fun j ↦ hb.2 j ()) (by simp) (fun j ↦ by
        simpa only [Pi.zero_apply,sub_zero,abs_of_nonneg ((G.physical s).2 j ())] using (hb.2 j ()).2)
      (fun j ↦ by
        have hnorm := norm_le_pi_norm (rowDisplacement G row s) (j,b)
        change |mindValue (G.state s) j b ()-0| ≤ _
        rw [Real.norm_eq_abs] at hnorm
        change |mindValue (G.state s) j b ()-mindValue (G.state 0) j b ()| ≤ _ at hnorm
        simpa only [hzero] using hnorm)
      (by simp) i
    have hwriter : assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (row (i,b))=
        movingWrite (epsilon^6*(if b=0 then 36 else 72)) (reward K (G.input s) b)
          (epsilon^3) (mindActivity (G.state s)) (fun j ↦ mindTrace (G.state s) j ())
          (fun j ↦ mindValue (G.state s) j b ()) i := by
      dsimp [row]
      rw [hd,native_value 0 K epsilon he.1 _ _ _ (G.physical s)]
      norm_num only [Fin.isValue,Fin.reduceEq,ite_true]
      rfl
    rw [hwriter]
    simp only [retainedWrite,Pi.zero_apply,mul_zero,zero_mul,sub_zero] at hh
    have hcap : (1000000*epsilon^6)*epsilon^3 ≤ 1000000*epsilon^6 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hg.2
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1000000) he6)
    exact hh.trans (by nlinarith [hcap])
  intro t ht i b
  have hh := finite_rows_bound G row (fun _ ↦ rfl) hH (by positivity) (by positivity) hn.1
    (fun s hst ib ↦ hnoise s hst (row ib)) hbound t ht (i,b)
  change |mindValue (G.state t) i b ()-mindValue (G.state 0) i b ()| ≤ _ at hh
  simpa only [hzero,sub_zero] using hh

include hn hnoise hH hk in
theorem partner_value_comparison
    (hd : G.data = nativeData 1 K epsilon he.1) (hs : G.state 0 = start arm 1)
    (hi : ∀ b a t, IntervalIntegrable (fun s ↦ reward K (G.input s) b) volume a t) :
    ∀ t ∈ Icc 0 H, ∀ i b,
      |mindValue (G.state t) i b ()-filtered epsilon (fun s b ↦ reward K (G.input s) b) t i b| ≤
        (H*(1000000*epsilon*(2*epsilon^3*H+epsilon^3))+noise)*Real.exp (10000*epsilon*t) := by
  apply retained_value_comparison G he.1 hH
    ⟨pow_nonneg he.1.le 3,pow_le_one₀ he.1.le he.2⟩
    (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg he.1.le 3)) hH) hn.1
    (fun s b ↦ reward K (G.input s) b) hi hk
  · intro i b
    rw [hs]
    exact partner_retained_value i b
  · intro t ht i
    exact (activity_trace_bound G he hd hs hn hnoise t ht).1 i
  · intro t ht i
    exact (activity_trace_bound G he hd hs hn hnoise t ht).2 i ()
  · intro t ht i
    have hh := trace_displacement G he hd hs hn hnoise t ht i ()
    have hstart : mindTrace (G.state 0) i ()=eligibility i := by
      rw [hs]
      exact partner_retained_trace i
    rw [hstart] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left ht.2
      (mul_nonneg (by norm_num) (pow_nonneg he.1.le 3)))
  · intro t ht i b
    exact hnoise t ht _
  · intro s hst i b
    rw [hd,native_value 1 K epsilon he.1 _ _ _ (G.physical s)]
    norm_num only [Fin.isValue,Fin.reduceEq,ite_false]
    unfold movingWrite
    split_ifs <;> ring

end
end MindFormal.A695GamesRoles.Learner
