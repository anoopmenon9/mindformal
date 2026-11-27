import MindFormal.Chapters.Ch11.PageConsequences.Cohold
import MindFormal.Chapters.Ch11.PageConsequences.ActiveCap
import MindFormal.Tools.Corridor
set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.PageConsequences
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

set_option maxHeartbeats 1600000 in
-- Full finite-coordinate dynamics require this elaboration budget.
private theorem row_sum_bound {N : ℕ} (w x : Fin N → ℝ) {K X : ℝ}
    (hw : ∀ j, |w j| ≤ K) (hx : ∀ j, |x j| ≤ X) :
    |∑ j, w j*x j| ≤ N*K*X := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    ∑ j, |w j*x j| ≤ ∑ _j : Fin N, K*X := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hw j) (hx j) (abs_nonneg _) ((abs_nonneg _).trans (hw j))
    _ = _ := by simp; ring

set_option maxHeartbeats 1600000 in
-- Full finite-coordinate dynamics require this elaboration budget.
/-- P1's coefficient subtraction, retaining both full writers and every
predictor. Only the numerical activity/trace and comparison-row caps enter. -/
theorem cohold_coefficient {N : ℕ} (P : PageReductions.Flat.Parameters N)
    (U X K : ℝ) (hU : 0 ≤ U) (hX : 0 ≤ X) (hK : 0 ≤ K)
    (x r a w v : Fin N → ℝ) (i j : Fin N)
    (hx : ∀ k, |x k| ≤ X) (hr : ∀ k, |r k| ≤ X)
    (ha : ∀ k, |a k| ≤ X) (hv : ∀ k, |v k| ≤ K) :
    |P.gain*((1-P.β)*r j*(U-∑ k,w k*x k)+P.β*x i*(r j-w j))-
      (coholdLoss P.gain P.β (a i) a v+coholdSource P.gain P.β U (a i) a) j| ≤
    P.gain*PageReductions.Flat.loss P X*‖w-v‖+
      P.gain*((1-P.β)*U+2*P.β*X+(2*(1-P.β)*N*X+P.β)*K)*
        (‖x-a‖+‖r-a‖) := by
  let dx := ‖x-a‖
  let dr := ‖r-a‖
  let dw := ‖w-v‖
  have eps : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  have β := P.β_pos.le
  have ell := P.gain_pos.le
  have xn (k) : |x k-a k| ≤ dx := by exact norm_le_pi_norm (x-a) k
  have rn (k) : |r k-a k| ≤ dr := by exact norm_le_pi_norm (r-a) k
  have wn (k) : |w k-v k| ≤ dw := by exact norm_le_pi_norm (w-v) k
  have s0 := row_sum_bound v x hv hx
  have s1 := row_sum_bound (w-v) x wn hx
  have s2 := row_sum_bound v (x-a) hv xn
  let A := (1-P.β)*U*(r j-a j)
  let B := P.β*((x i-a i)*r j+a i*(r j-a j))
  let C := (1-P.β)*(r j*(∑ k,(w k-v k)*x k)+
    (r j-a j)*(∑ k,v k*x k)+a j*(∑ k,v k*(x k-a k)))
  let D := P.β*(x i*(w j-v j)+(x i-a i)*v j)
  have eqn : P.gain*((1-P.β)*r j*(U-∑ k,w k*x k)+P.β*x i*(r j-w j))-
      (coholdLoss P.gain P.β (a i) a v+coholdSource P.gain P.β U (a i) a) j =
      P.gain*(A+B-C-D) := by
    simp only [Pi.add_apply,coholdLoss_apply,coholdSource,A,B,C,D]
    have comm : ∑ k,a k*v k=∑ k,v k*a k := Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
    rw [comm]
    simp only [sub_mul,mul_sub,Finset.sum_sub_distrib]
    ring
  have ba : |A| ≤ (1-P.β)*U*dr := by
    dsimp [A]
    rw [abs_mul,abs_of_nonneg (mul_nonneg eps hU)]
    gcongr
    exact rn j
  have bb : |B| ≤ P.β*(dx*X+X*dr) := by
    dsimp [B]
    rw [abs_mul,abs_of_nonneg β]
    apply mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) β
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (xn i) (hr j) (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul (ha i) (rn j) (abs_nonneg _) hX)
  have bc : |C| ≤ (1-P.β)*(X*(N*dw*X)+dr*(N*K*X)+X*(N*K*dx)) := by
    dsimp [C]
    rw [abs_mul,abs_of_nonneg eps]
    apply mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) eps
    apply add_le_add ((abs_add_le _ _).trans ?_) ?_
    · rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (hr j) s1 (abs_nonneg _) hX)
        (mul_le_mul (rn j) s0 (abs_nonneg _) (norm_nonneg _))
    · rw [abs_mul]
      exact mul_le_mul (ha j) s2 (abs_nonneg _) hX
  have bd : |D| ≤ P.β*(X*dw+dx*K) := by
    dsimp [D]
    rw [abs_mul,abs_of_nonneg β]
    apply mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) β
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (hx i) (wn j) (abs_nonneg _) hX)
      (mul_le_mul (xn i) (hv j) (abs_nonneg _) (norm_nonneg _))
  rw [eqn,abs_mul,abs_of_nonneg ell]
  have tri : |A+B-C-D| ≤ |A|+|B|+|C|+|D| := by
    have h1 : |A+B-C-D| ≤ |A+B-C|+|D| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le (A+B-C) D
    have h2 : |A+B-C| ≤ |A+B|+|C| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le (A+B) C
    linarith only [h1,h2,abs_add_le A B]
  apply (mul_le_mul_of_nonneg_left tri ell).trans
  have sum := add_le_add (add_le_add (add_le_add ba bb) bc) bd
  apply (mul_le_mul_of_nonneg_left sum ell).trans
  dsimp [PageReductions.Flat.loss]
  have dx0 : 0 ≤ dx := norm_nonneg _
  have dr0 : 0 ≤ dr := norm_nonneg _
  have excess : 0 ≤ (P.β*X+(1-P.β)*N*X*K)*(dx+dr) := by positivity
  have exU : 0 ≤ (1-P.β)*U*dx := by positivity
  have exK : 0 ≤ P.β*K*dr := by positivity
  nlinarith only [mul_nonneg ell excess,mul_nonneg ell exU,mul_nonneg ell exK]

set_option maxHeartbeats 1600000 in
-- Full finite-coordinate dynamics require this elaboration budget.
/-- P1 on the original physical row. The integrated activity-plus-trace
discrepancy is computed from that run, and the entering row is paid explicitly.
No plateau, state discrepancy, or frozen writer is imposed on the run. -/
theorem cohold_row_error {N : ℕ} (P : PageReductions.Flat.Parameters N)
    (G : PhysicalGlobalData N 1 Unit Unit)
    (hd : G.data=canonicalPresenceData (PageReductions.Flat.mind P).drift)
    (hsat : P.saturated=false) (q H : ℝ≥0) (i : Fin N)
    (a w0 : Fin N → ℝ) {U X K δ bw : ℝ}
    (hU : 0 ≤ U) (hX : 0 ≤ X) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hbw : 0 ≤ bw)
    (hA : 0 < ∑ k,a k^2) (ha : ∀ k, |a k| ≤ X)
    (drive : ∀ t ∈ Icc (0:ℝ) H, G.input (q+t) i=U ∧ G.pulse (q+t) i=0)
    (caps : ∀ t ∈ Icc (0:ℝ) H, ∀ k,
      mindActivity (G.state (q+t)) k ≤ X ∧ mindTrace (G.state (q+t)) k () ≤ X)
    (comparison : ∀ t ∈ Icc (0:ℝ) H, ∀ k,
      |coholdRow P.gain P.β U (a i) a w0 t k| ≤ K)
    (hdi : (1-P.β)*(∑ k,a k^2)+P.β*a i ≠ 0)
    (entry : ‖mindRelation (G.state q) i-w0‖ ≤ δ)
    (noise : ∀ t ∈ Icc (0:ℝ) H, ∀ j, |(G.driver (q+t).toNNReal (.inl (i,j))-G.driver q (.inl
      (i,j)))| ≤ bw) :
    let D := ∫ s in (0:ℝ)..(H:ℝ),
      ‖mindActivity (G.state (q+s))-a‖+‖(fun k ↦ mindTrace (G.state (q+s)) k ())-a‖
    ∀ t ∈ Icc (0:ℝ) H,
      ‖mindRelation (G.state (q+t)) i-coholdRow P.gain P.β U (a i) a w0 t‖ ≤
      Real.exp (P.gain*PageReductions.Flat.loss P X*H)*
        (δ+bw+P.gain*((1-P.β)*U+2*P.β*X+(2*(1-P.β)*N*X+P.β)*K)*D) := by
  intro D
  let w := coholdRow P.gain P.β U (a i) a w0
  let f := fun t ↦ coholdLoss P.gain P.β (a i) a (w t)+coholdSource P.gain P.β U (a i) a
  let g := fun t ↦ ‖mindRelation (G.state (q+t)) i-w t‖
  let dist := fun t ↦ ‖mindActivity (G.state (q+t))-a‖+
    ‖(fun k ↦ mindTrace (G.state (q+t)) k ())-a‖
  let L := P.gain*PageReductions.Flat.loss P X
  let C := P.gain*((1-P.β)*U+2*P.β*X+(2*(1-P.β)*N*X+P.β)*K)
  have hc : Continuous w := by unfold w coholdRow; fun_prop
  have hfc : Continuous f := by unfold f; fun_prop
  have hgc : Continuous g := by unfold g mindRelation; fun_prop
  have hdc : Continuous dist := by unfold dist mindActivity mindTrace; fun_prop
  have eps : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  have β := P.β_pos.le
  have ell := P.gain_pos.le
  have hL : 0 ≤ L := by dsimp [L,PageReductions.Flat.loss]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := intervalIntegral.integral_nonneg H.coe_nonneg (fun s _ ↦ by positivity)
  have hbound : ∀ t ∈ Icc (0:ℝ) H, g t ≤ δ+bw+C*D+L*∫ s in (0:ℝ)..t,g s := by
    intro t ht
    have hi (j) : IntervalIntegrable (fun s ↦ assembledDrift G.data (G.input (q+s))
        (G.pulse (q+s)) (G.state (q+s)) (.inl (i,j))) volume 0 t := by
      have hh := (physicalGlobal_drift_coordinate_integrable G (.inl (i,j)) q.coe_nonneg
        (by linarith [ht.1] : (q:ℝ) ≤ q+t)).comp_add_left q
      simpa only [sub_self,add_sub_cancel_left] using hh
    have fi (j) : IntervalIntegrable (fun s ↦ f s j) volume 0 t :=
      ((continuous_apply j).comp hfc).intervalIntegrable _ _
    have bound (s) (hs : s ∈ Icc (0:ℝ) t) (j) :
        |assembledDrift G.data (G.input (q+s)) (G.pulse (q+s)) (G.state (q+s)) (.inl (i,j))-f s
          j| ≤
        L*g s+C*dist s := by
      have hsH : s ∈ Icc (0:ℝ) H := ⟨hs.1,hs.2.trans ht.2⟩
      have hh := cohold_coefficient P U X K hU hX hK
        (mindActivity (G.state (q+s))) (fun k ↦ mindTrace (G.state (q+s)) k ()) a
        (mindRelation (G.state (q+s)) i) (w s) i j
        (fun k ↦ abs_le.mpr ⟨by
          have h : 0 ≤ mindActivity (G.state (q+s)) k := (G.realPath (q+s)).property.1 k
          linarith, (caps s hsH k).1⟩)
        (fun k ↦ abs_le.mpr ⟨by
          have h : 0 ≤ mindTrace (G.state (q+s)) k () := (G.realPath (q+s)).property.2 k ()
          linarith, (caps s hsH k).2⟩)
        ha (comparison s hsH)
      rw [hd]
      change |((1-P.β)*PageFamily.presence P.saturated (mindTrace (G.state (q+s)) j)*
        (PageReductions.Flat.drive P.focus (G.input (q+s) i) (G.pulse (q+s) i) (mindValue
          (G.state (q+s)) i)-
          ∑ k,mindRelation (G.state (q+s)) i k*mindActivity (G.state (q+s)) k)+
        P.β*mindActivity (G.state (q+s)) i*
          (PageFamily.presence P.saturated (mindTrace (G.state (q+s)) j)-mindRelation (G.state
            (q+s)) i j))*
        P.gain-f s j| ≤ _
      simp only [PageFamily.presence,hsat,Bool.false_eq_true,ite_false,
        (drive s hsH).1,(drive s hsH).2,PageReductions.Flat.drive,mul_zero,add_zero]
      dsimp only [f]
      convert hh using 1 ; ring
    have hDN : (∫ s in (0:ℝ)..t,dist s) ≤ D := by
      have split := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hdc.intervalIntegrable 0 t) (hdc.intervalIntegrable t H)
      have pos : 0 ≤ ∫ s in t..(H:ℝ),dist s :=
        intervalIntegral.integral_nonneg ht.2 (fun s _ ↦ by dsimp [dist]; positivity)
      change _ ≤ ∫ s in (0:ℝ)..(H:ℝ),dist s
      linarith
    have hA0 : 0 ≤ δ+bw+C*D+L*∫ s in (0:ℝ)..t,g s := by
      have hn : 0 ≤ ∫ s in (0:ℝ)..t,g s := intervalIntegral.integral_nonneg ht.1 (fun s _ ↦
        norm_nonneg _)
      positivity
    apply (pi_norm_le_iff_of_nonneg hA0).mpr
    intro j
    rw [Real.norm_eq_abs]
    have ft : (∫ s in (0:ℝ)..t,f s j)=w t j-w0 j := by
      have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_pi.mp
          (coholdRow_hasDerivAt P.gain P.β U (a i) a w0 s hA hdi) j)
        (fi j)
      simpa only [coholdRow_zero] using he
    have he := physicalGlobal_increment G (.inl (i,j)) rfl q.coe_nonneg
      (by linarith [ht.1] : (q:ℝ) ≤ q+t)
    have shift := intervalIntegral.integral_comp_add_left
      (fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i,j)))
      (q:ℝ) (a := 0) (b := t)
    simp only [add_zero] at shift
    rw [← shift] at he
    have wn := noise t ht j
    have ee : mindRelation (G.state (q+t)) i j-w t j=
        (mindRelation (G.state q) i j-w0 j)+
        (∫ s in (0:ℝ)..t,assembledDrift G.data (G.input (q+s)) (G.pulse (q+s)) (G.state (q+s))
          (.inl (i,j))-f s j)+
        (G.driver (q+t).toNNReal (.inl (i,j))-G.driver q (.inl (i,j))) := by
      rw [intervalIntegral.integral_sub (hi j) (fi j),ft]
      change mindRelation (G.state (q+t)) i j-mindRelation (G.state q) i j=_ at he
      simp only [Real.toNNReal_coe] at he
      linarith only [he]
    have en : |mindRelation (G.state q) i j-w0 j| ≤ δ :=
      (norm_le_pi_norm (mindRelation (G.state q) i-w0) j).trans entry
    have integralBound := (intervalIntegral.abs_integral_le_integral_abs ht.1
      (f := fun s ↦ assembledDrift G.data (G.input (q+s)) (G.pulse (q+s)) (G.state (q+s)) (.inl
        (i,j))-f s j)).trans
      (intervalIntegral.integral_mono_on ht.1 ((hi j).sub (fi j)).abs
        (((hgc.const_mul L).add (hdc.const_mul C)).intervalIntegrable 0 t) (fun s hs ↦ bound s
          hs j))
    change |∫ s in (0:ℝ)..t,assembledDrift G.data (G.input (q+s)) (G.pulse (q+s)) (G.state
      (q+s)) (.inl (i,j))-f s j| ≤
      (∫ s in (0:ℝ)..t,L*g s+C*dist s) at integralBound
    rw [intervalIntegral.integral_add ((hgc.const_mul L).intervalIntegrable 0 t)
      ((hdc.const_mul C).intervalIntegrable 0 t),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at integralBound
    change |mindRelation (G.state (q+t)) i j-w t j| ≤ _
    rw [ee]
    have tri1 := abs_add_le (mindRelation (G.state q) i j-w0 j)
      (∫ s in (0:ℝ)..t,assembledDrift G.data (G.input (q+s)) (G.pulse (q+s)) (G.state (q+s))
        (.inl (i,j))-f s j)
    have tri2 := abs_add_le ((mindRelation (G.state q) i j-w0 j)+
      (∫ s in (0:ℝ)..t,assembledDrift G.data (G.input (q+s)) (G.pulse (q+s)) (G.state (q+s))
        (.inl (i,j))-f s j))
      ((G.driver (q+t).toNNReal (.inl (i,j))-G.driver q (.inl (i,j))))
    linarith [mul_le_mul_of_nonneg_left hDN hC]
  have result := pathwise_integral_gronwall (by positivity : 0 ≤ δ+bw+C*D) hL g hgc
    (fun _ _ ↦ norm_nonneg _) hbound
  intro t ht
  have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ht.2 hL)) (by positivity : 0 ≤ δ+bw+C*D)
  exact (result t ht).trans (hm.trans_eq (mul_comm _ _))

end
end MindFormal.PageConsequences
