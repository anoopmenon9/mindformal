import MindFormal.Example.A595Carried.CycleNoisyBox
import MindFormal.Example.A595Carried.CycleRecurrence

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable (G : PhysicalGlobalData 2 2 Unit Unit) (hd : G.data=reference.data)
  (hi : G.state 0=initial.val)
  (hu : ∀ t i,100≤ G.input t i ∧ G.input t i≤ 101)
  {H : ℝ≥0} {b : ℝ} (hb : 0≤ b) (hbsmall : b≤ 1/1000)
  (hn : ∀ s∈Icc (0:ℝ) H,∀ c : Coord,|G.driver s.toNNReal c|≤ b)

include hd hi hu hb hbsmall hn in
theorem noisy_presence {t : ℝ} (ht : t∈Icc (0:ℝ) H) (i : Fin 2) :
    G.data.presence (mindTrace (G.state t) i)=1/10 := by
  rw [hd]
  change cap (mindTrace (G.state t) i ())=1/10
  exact ValueWitnesses.NeutralFocus.cap_plateau
    (by linarith [(noisy_box G hd hi hu hb hbsmall hn t ht).2.2 i])

include hd hi hu hb hbsmall hn in
theorem noisy_gradient {t : ℝ} (ht : t∈Icc (0:ℝ) H) (i : Fin 2) (l : Unit) :
    G.data.presenceDerivative (mindTrace (G.state t) i) l=0 := by
  rw [hd]
  change canonicalPresenceGradient presence (mindTrace (G.state t) i) l=0
  unfold canonicalPresenceGradient
  have hr : 0≤ mindTrace (G.state t) i := fun l ↦ (G.realPath t).property.2 i l
  rw [ValueWitnesses.NeutralFocus.presence_fderiv _ hr]
  have hs : ValueWitnesses.NeutralFocus.capSlope (mindTrace (G.state t) i ())=0 := by
    unfold ValueWitnesses.NeutralFocus.capSlope
    rw [max_eq_right (by linarith [(noisy_box G hd hi hu hb hbsmall hn t ht).2.2 i])]
  simp only [hs,zero_smul,zero_apply]

include hd hi hu hb hbsmall hn in
theorem noisy_value_field {t : ℝ} (ht : t∈Icc (0:ℝ) H) (i : Fin 2) (b' : Fin 2) :
    assembledDrift G.data (G.input t) (G.pulse t) (G.state t)
      (.inr (.inr (.inl (i,b',())))) =
      (1/10)*reference.data.η b'*(G.input t b'/100-
        (1/10)*(mindValue (G.state t) 0 b' ()+mindValue (G.state t) 1 b' ())) := by
  have hp (j : Fin 2) : assembledPresenceRate G.data (G.state t) j=0 := by
    unfold assembledPresenceRate
    simp only [noisy_gradient G hd hi hu hb hbsmall hn ht,zero_mul,Finset.sum_const_zero]
  have hr : G.data.reward (G.input t) b'=G.input t b'/100 := by
    rw [hd]
    exact delivery_eq 1 (G.input t) b'
  have htau : G.data.τ ()=1 := by rw [hd]; exact reference_tau
  have hres : assembledResidual G.data (G.input t) (G.state t) () b'=
      G.input t b'/100-(1/10)*(mindValue (G.state t) 0 b' ()+mindValue (G.state t) 1 b' ()) := by
    unfold assembledResidual
    simp only [hr,hp,noisy_presence G hd hi hu hb hbsmall hn ht,htau,div_one,zero_sub,Fin.sum_univ_two]
    ring
  change G.data.presence _*G.data.η b'*G.data.response _ b'=_
  rw [noisy_presence G hd hi hu hb hbsmall hn ht,hd,reference_response]
  have he : assembledResidual reference.data (G.input t) (G.state t) () b'=
      G.input t b'/100-(1/10)*(mindValue (G.state t) 0 b' ()+mindValue (G.state t) 1 b' ()) := by
    rw [← hd]
    exact hres
  rw [he]

include hd hi hu hb hbsmall hn in
theorem noisy_value_difference {t : ℝ} (ht : t∈Icc (0:ℝ) H) (b' : Fin 2) :
    mindValue (G.state t) 0 b' ()-mindValue (G.state t) 1 b' ()=
      G.driver t.toNNReal (.inr (.inr (.inl (0,b',()))))-
        G.driver t.toNNReal (.inr (.inr (.inl (1,b',())))) := by
  have h0 := physicalGlobal_increment G (.inr (.inr (.inl (0,b',())))) rfl le_rfl ht.1
  have h1 := physicalGlobal_increment G (.inr (.inr (.inl (1,b',())))) rfl le_rfl ht.1
  have he : (∫ s in (0:ℝ)..t,assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
      (.inr (.inr (.inl (0,b',())))))=
      ∫ s in (0:ℝ)..t,assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
        (.inr (.inr (.inl (1,b',())))) := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht.1
    intro s hs
    dsimp only
    rw [noisy_value_field G hd hi hu hb hbsmall hn ⟨hs.1.le,hs.2.le.trans ht.2⟩,
      noisy_value_field G hd hi hu hb hbsmall hn ⟨hs.1.le,hs.2.le.trans ht.2⟩]
  rw [hi] at h0 h1
  simp only [Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,sub_zero] at h0 h1
  change mindValue (G.state t) 0 b' ()-0=_ at h0
  change mindValue (G.state t) 1 b' ()-0=_ at h1
  simp only [sub_zero] at h0 h1
  linarith

def meanValue (G : PhysicalGlobalData 2 2 Unit Unit) (b' : Fin 2) (t : ℝ) : ℝ :=
  (mindValue (G.state t) 0 b' ()+mindValue (G.state t) 1 b' ())/2

include hd hi hu hb hbsmall hn in
/-- The two-content average has the same stable scalar equation as the
reference, driven by the average of its two original innovations. -/
theorem noisy_mean_error (hinput : ∀ t∈Icc (0:ℝ) H,G.input t=reference.input t)
    {t : ℝ} (ht : t∈Icc (0:ℝ) H) (b' : Fin 2) :
    |meanValue G b' t-w b' t|≤ 2*b := by
  let z := fun s ↦ meanValue G b' s-w b' s
  let M := fun s : ℝ ↦ (G.driver s.toNNReal (.inr (.inr (.inl (0,b',()))))+
    G.driver s.toNNReal (.inr (.inr (.inl (1,b',())))))/2
  let c := reference.data.η b'/50
  have hc : 0≤ c := by
    dsimp only [c]
    rw [reference_eta]
    split_ifs <;> norm_num
  have zc : Continuous z := by
    apply Continuous.sub _ (w_continuous b')
    exact (((continuous_apply (.inr (.inr (.inl (0,b',()))))).comp G.state.continuous).add
      ((continuous_apply (.inr (.inr (.inl (1,b',()))))).comp G.state.continuous)).div_const 2
  have zs : z 0=0 := by
    dsimp only [z,meanValue,w]
    rw [hi,reference_initial]
    norm_num [initial,mindValue]
  have noise (s : ℝ) (hs : s∈Icc 0 t) : |M s|≤ b := by
    have h0 := abs_le.mp (hn s ⟨hs.1,hs.2.trans ht.2⟩ (.inr (.inr (.inl (0,b',())))))
    have h1 := abs_le.mp (hn s ⟨hs.1,hs.2.trans ht.2⟩ (.inr (.inr (.inl (1,b',())))))
    dsimp only [M]
    rw [abs_le]
    constructor <;> linarith
  have inc (a : ℝ) (ha : a∈Icc 0 t) : z t-z a=(∫ s in a..t,-c*z s)+(M t-M a) := by
    let D0 := fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
      (.inr (.inr (.inl (0,b',()))))
    let D1 := fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
      (.inr (.inr (.inl (1,b',()))))
    let DR := fun s ↦ assembledDrift reference.data (reference.input s) (reference.pulse s)
      (reference.state s) (.inr (.inr (.inl (0,b',()))))
    have h0i : IntervalIntegrable D0 volume a t :=
      physicalGlobal_drift_coordinate_integrable G _ ha.1 ha.2
    have h1i : IntervalIntegrable D1 volume a t :=
      physicalGlobal_drift_coordinate_integrable G _ ha.1 ha.2
    have hRi : IntervalIntegrable DR volume a t :=
      physicalGlobal_drift_coordinate_integrable reference _ ha.1 ha.2
    have he : (∫ s in a..t,-c*z s)=
        ((∫ s in a..t,D0 s)+(∫ s in a..t,D1 s))/2-(∫ s in a..t,DR s) := by
      calc
        _ = ∫ s in a..t,(D0 s+D1 s)/2-DR s := by
          apply intervalIntegral.integral_congr_Ioo_of_le ha.2
          intro s hs
          dsimp only [D0,D1,DR]
          rw [noisy_value_field G hd hi hu hb hbsmall hn
            ⟨ha.1.trans hs.1.le,hs.2.le.trans ht.2⟩,
            noisy_value_field G hd hi hu hb hbsmall hn
              ⟨ha.1.trans hs.1.le,hs.2.le.trans ht.2⟩,
            reference_value_drift (ha.1.trans hs.1.le),reference_residual (ha.1.trans hs.1.le),
            hinput s ⟨ha.1.trans hs.1.le,hs.2.le.trans ht.2⟩]
          dsimp only [c,z,meanValue,w]
          ring
        _ = _ := by
          rw [intervalIntegral.integral_sub ((h0i.add h1i).div_const 2) hRi,
            intervalIntegral.integral_div,intervalIntegral.integral_add h0i h1i]
    have h0 := physicalGlobal_increment G (.inr (.inr (.inl (0,b',())))) rfl ha.1 ha.2
    have h1 := physicalGlobal_increment G (.inr (.inr (.inl (1,b',())))) rfl ha.1 ha.2
    have hR := physicalGlobal_increment reference (.inr (.inr (.inl (0,b',())))) rfl ha.1 ha.2
    have hdr (s : ℝ) : reference.driver s.toNNReal (.inr (.inr (.inl (0,b',()))))=0 := rfl
    rw [hdr,hdr,sub_self,add_zero] at hR
    rw [he]
    dsimp only [z,meanValue,w,M,D0,D1,DR] at *
    change ((mindValue (G.state t) 0 b' ()+mindValue (G.state t) 1 b' ())/2-
      mindValue (reference.state t) 0 b' ())-_= _
    dsimp only [mindValue] at *
    linarith
  have zi : IntervalIntegrable (fun s ↦ -c*z s) volume 0 t :=
    (continuous_const.mul zc).intervalIntegrable 0 t
  have upper := noisy_integral_upper (K := 0) ht.1 z (fun s ↦ -c*z s) M zc zi inc
    zs.le (fun s _ hp ↦ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hp.le) noise
  have lower := noisy_integral_lower (K := 0) ht.1 z (fun s ↦ -c*z s) M zc zi inc
    zs.ge (fun s _ hp ↦ mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc) hp.le) noise
  rw [abs_le]
  constructor <;> linarith

include hd hi hu hb hbsmall hn in
/-- This uniform finite-run value error pays the independent original
value innovations, rather than identifying their paths across contents. -/
theorem noisy_value_error (hinput : ∀ t∈Icc (0:ℝ) H,G.input t=reference.input t)
    {t : ℝ} (ht : t∈Icc (0:ℝ) H) (i b' : Fin 2) :
    |mindValue (G.state t) i b' ()-w b' t|≤ 3*b := by
  have hav := abs_le.mp (noisy_mean_error G hd hi hu hb hbsmall hn hinput ht b')
  have hdiff := noisy_value_difference G hd hi hu hb hbsmall hn ht b'
  have h0 := abs_le.mp (hn t ht (.inr (.inr (.inl (0,b',())))))
  have h1 := abs_le.mp (hn t ht (.inr (.inr (.inl (1,b',())))))
  dsimp only [meanValue] at hav
  fin_cases i
  · change |mindValue (G.state t) 0 b' ()-w b' t|≤ 3*b
    rw [abs_le]
    constructor <;> linarith
  · change |mindValue (G.state t) 1 b' ()-w b' t|≤ 3*b
    rw [abs_le]
    constructor <;> linarith

end
end MindFormal.A595Carried.Cycle
