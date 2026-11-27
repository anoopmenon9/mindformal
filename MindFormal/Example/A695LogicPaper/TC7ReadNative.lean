import MindFormal.Example.A695LogicPaper.TC7NativeFields
import MindFormal.Example.A695LogicPaper.TC7ReadGeometry
import MindFormal.Run.A695LogicPaper.TC7ActivityTube

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MindFormal.OmissionTests
open scoped BigOperators

/-- Actual native targets at a common read retain the opposite strict
response margins. The auxiliary rows are bounded and suppressed inside
the full pool, including their actual context-column changes. -/
theorem calibrated_native_targets {ν lam : ℚ} (hν : 0<ν) (hlam : 0<lam)
    {ε noise p t ρ M : ℝ} (hε : ε∈Ioc (0 : ℝ) (1/10000000000))
    (G : PhysicalGlobalData 6 1 Unit Unit)
    (hd : G.data=(smallInstance hν hlam ε hε.1 noise).drift)
    (continued : Bool) (ht : p ≤ t)
    (hρ : ρ∈Icc (0 : ℝ) (cueGain 0/1000000))
    (hM : 0 ≤ M) (hMD : M*(ε*cueGain 0) ≤ 1/250)
    (hinput : G.input t=calibratedRead ε (ν : ℝ) p t)
    (hres : ∀ i,G.data.residue (mindTrace (G.state t) i)=0)
    (hx : ∀ i,G.x t i ≤ 2)
    (hxy : ∀ i,|G.x t i-readReference (ν : ℝ) (t-p) i| ≤ 3*(ε*cueGain 0))
    (hW : ∀ i : Fin 6,i.val<3 → ∀ j,|G.W t i j| ≤ 8)
    (hactive : ∀ i : Fin 6,i.val<3 → ∀ j : Fin 6,j.val<3 →
      |G.W t i j-armRow continued i j| ≤ ρ)
    (haux : ∀ i : Fin 6,3 ≤ i.val →
      G.W t i 0 ≤ 13/100 ∧ G.W t i 1 ≤ 13/100 ∧ G.W t i 2 ≤ -3/4 ∧
        ∀ j : Fin 6,3 ≤ j.val → |G.W t i j| ≤ M) :
    (∀ i,|G.target i t-readLevel i| ≤ 2*(ε*cueGain 0)) ∧
    (if continued then
      3/20+(ε*cueGain 0)/10000 ≤ G.target 0 t ∧
      G.target 1 t ≤ 3/20-(ε*cueGain 0)/10000
    else
      3/20+(ε*cueGain 0)/10000 ≤ G.target 1 t ∧
      G.target 0 t ≤ 3/20-(ε*cueGain 0)/10000) := by
  obtain ⟨_,_,hσ,hg,_,_,_,hψ,he,_⟩ := small_fields hν hlam ε hε.1 noise G hd
  have hν0 : 0 ≤ (ν : ℝ) := (Rat.cast_pos.mpr hν).le
  let D := ε*cueGain 0
  let R := ε*cueGain 1
  have hgain0 : 0<cueGain 0 := by
    nlinarith [cue_gain_margins.1,cue_gain_margins.2.1]
  have hD : D∈Ioc (0 : ℝ) (1/100) := by
    refine ⟨mul_pos hε.1 hgain0,?_⟩
    have hgain := (le_abs_self (cueGain 0)).trans (cue_gain_bound 0)
    have h := mul_le_mul_of_nonneg_left hgain hε.1.le
    dsimp only [D]
    nlinarith [hε.2]
  have hR : R∈Icc (0 : ℝ) (D/10) := by
    refine ⟨mul_nonneg hε.1.le cue_gain_margins.1.le,?_⟩
    have h := mul_le_mul_of_nonneg_left cue_gain_margins.2.1 hε.1.le
    dsimp only [D,R]
    nlinarith
  have hmax : max (t-p) 0=t-p := max_eq_left (sub_nonneg.mpr ht)
  have hε' : ε∈Ioc (0 : ℝ) (1/100) := ⟨hε.1,by linarith [hε.2]⟩
  have hxn (i : Fin 6) : 0 ≤ G.x t i := (G.realPath t).property.1 i
  have hS : ∑ i,G.x t i ≤ (12 : ℝ) := calc
    _ ≤ ∑ _ : Fin 6,(2 : ℝ) := Finset.sum_le_sum (fun i _ ↦ hx i)
    _ = _ := by norm_num
  have hcue : G.x t 2∈Icc (1/2 : ℝ) 2 := by
    have hc := (read_reference_cue hν0 (sub_nonneg.mpr ht)).1
    exact ⟨by linarith [(abs_le.mp (hxy 2)).1,hD.2],hx 2⟩
  have hpulse (i : Fin 6) : |G.pulse t i*(focusDrive : ℝ)| ≤ (focusDrive : ℝ) := by
    rcases G.pulse_mem t i with h | h <;> rw [h] <;> norm_num [focusDrive]
  let J : Fin 6 → ℝ := fun i ↦ ε*max
    (calibratedRead ε (ν : ℝ) p t i+G.pulse t i*(focusDrive : ℝ)+
      ∑ j,G.W t i j*G.x t j) 0
  have hJ (i : Fin 6) : 0 ≤ J i := mul_nonneg hε.1.le (le_max_right _ _)
  have htarget (i : Fin 6) : G.target i t=normalizedTarget 1 (1/100) J i := by
    unfold PhysicalGlobalData.target assembledInputs
    rw [hσ,hg,hψ]
    congr 2
    funext j
    simp only [rawInput,he,hinput,hres,add_zero]
    rfl
  have hcal (i : Fin 6) (hi : i.val<3) :
      |J i-(readBase i+ε*(armSign continued*cueGain i/2)*G.x t 2)| ≤ D/10000 := by
    have h := calibrated_read_error continued (G.W t) (G.x t) hε' hν0 hD.1.le hρ.1
      i hi (hW i hi) (hactive i hi) (fun j ↦ ⟨hxn j,hx j⟩) hS
      (fun j ↦ by rw [hmax]; exact hxy j) (hpulse i)
    exact h.trans (read_error_budget hε hρ)
  have hzero (i : Fin 6) (hi : 3 ≤ i.val) : J i=0 := by
    have hi' : ¬i.val<3 := by omega
    dsimp only [J]
    rw [calibratedRead,ite_eq_right hi',zero_add]
    apply inactive_read_zero (G.W t i) (G.x t) hM hMD
      ((le_abs_self _).trans (hpulse i)) hxn
    · linarith [read_reference_response (ν : ℝ) (t-p) 0 (by decide),
        (abs_le.mp (hxy 0)).2,hD.2]
    · linarith [read_reference_response (ν : ℝ) (t-p) 1 (by decide),
        (abs_le.mp (hxy 1)).2,hD.2]
    · exact hcue.1
    · intro j hj
      have h := (abs_le.mp (hxy j)).2
      rw [read_reference_inactive (ν : ℝ) (t-p) j hj] at h
      linarith
    · exact (haux i hi).1
    · exact (haux i hi).2.1
    · exact (haux i hi).2.2.1
    · exact (haux i hi).2.2.2
  have h0 : |J 0-(16/7+(if continued then 1 else -1)*D*G.x t 2/2)| ≤ D/10000 := by
    have hid : readBase 0+ε*(armSign continued*cueGain 0/2)*G.x t 2=
        16/7+(if continued then 1 else -1)*D*G.x t 2/2 := by
      cases continued <;> norm_num [readBase,armSign,D] <;> ring
    simpa only [hid] using hcal 0 (by decide)
  have h1 : |J 1-(16/7+(if continued then 1 else -1)*R*G.x t 2/2)| ≤ D/10000 := by
    have hid : readBase 1+ε*(armSign continued*cueGain 1/2)*G.x t 2=
        16/7+(if continued then 1 else -1)*R*G.x t 2/2 := by
      cases continued <;> norm_num [readBase,armSign,R] <;> ring
    simpa only [hid] using hcal 1 (by decide)
  have h2 : |J 2-61/7| ≤ D/10000 := by
    simpa only [readBase,show ¬((2 : Fin 6)=0 ∨ (2 : Fin 6)=1) by decide,
      ite_false,ite_true,cue_gain_cue,mul_zero,zero_div,zero_mul,add_zero] using
      hcal 2 (by decide)
  have hD1 : D∈Ioc (0 : ℝ) 1 := ⟨hD.1,by linarith [hD.2]⟩
  refine ⟨?_,?_⟩
  · intro i
    rw [htarget]
    exact retained_read_coarse continued J hD1 hR hcue hJ hzero h0 h1 h2 i
  · simpa only [htarget] using
      retained_read_pool continued J hD1 hR hcue hJ hzero h0 h1 h2

/-- The read comparison closes on the actual full native run. No
activity corridor or held target is supplied as a premise. -/
theorem native_common_read_tube {ν lam : ℚ} (hν : 0<ν) (hlam : 0<lam)
    {ε noise p L ρ M b : ℝ} (hε : ε∈Ioc (0 : ℝ) (1/10000000000))
    (G : PhysicalGlobalData 6 1 Unit Unit)
    (hd : G.data=(smallInstance hν hlam ε hε.1 noise).drift)
    (continued : Bool) (hp : 0 ≤ p) (hb : b∈Icc (0 : ℝ) (ε*cueGain 0/100))
    (hρ : ρ∈Icc (0 : ℝ) (cueGain 0/1000000))
    (hM : 0 ≤ M) (hMD : M*(ε*cueGain 0) ≤ 1/250)
    (hstart : ∀ i,|G.x p i-readInitial i| ≤ ε*cueGain 0/10)
    (hinput : ∀ s∈Ioc p (p+L),G.input s=calibratedRead ε (ν : ℝ) p s)
    (hres : ∀ s∈Ioc p (p+L),∀ i,G.data.residue (mindTrace (G.state s) i)=0)
    (hx : ∀ s∈Icc p (p+L),∀ i,G.x s i ≤ 2)
    (hnoise : ∀ s∈Icc (0 : ℝ) (p+L),∀ i,
      |G.driver s.toNNReal (.inr (.inl i))| ≤ b)
    (hW : ∀ s∈Ioc p (p+L),∀ i : Fin 6,i.val<3 → ∀ j,|G.W s i j| ≤ 8)
    (hactive : ∀ s∈Ioc p (p+L),∀ i : Fin 6,i.val<3 →
      ∀ j : Fin 6,j.val<3 → |G.W s i j-armRow continued i j| ≤ ρ)
    (haux : ∀ s∈Ioc p (p+L),∀ i : Fin 6,3 ≤ i.val →
      G.W s i 0 ≤ 13/100 ∧ G.W s i 1 ≤ 13/100 ∧ G.W s i 2 ≤ -3/4 ∧
        ∀ j : Fin 6,3 ≤ j.val → |G.W s i j| ≤ M) :
    (∀ s∈Icc (0 : ℝ) L,∀ i,
      |G.x (p+s) i-readReference (ν : ℝ) s i|<3*(ε*cueGain 0)) ∧
    (∀ s∈Ioc p (p+L),if continued then
      3/20+(ε*cueGain 0)/10000 ≤ G.target 0 s ∧
      G.target 1 s ≤ 3/20-(ε*cueGain 0)/10000
    else
      3/20+(ε*cueGain 0)/10000 ≤ G.target 1 s ∧
      G.target 0 s ≤ 3/20-(ε*cueGain 0)/10000) := by
  have hνeq := (small_fields hν hlam ε hε.1 noise G hd).1
  have hgain0 : 0<cueGain 0 := by
    nlinarith [cue_gain_margins.1,cue_gain_margins.2.1]
  have hD : 0<ε*cueGain 0 := mul_pos hε.1 hgain0
  have htube : ∀ s∈Icc (0 : ℝ) L,∀ i,
      |G.x (p+s) i-readReference (ν : ℝ) s i|<3*(ε*cueGain 0) := by
    simp only [readReference,← hνeq]
    apply native_activity_feedback_tube G id readLevel readInitial
      (δ:=2*(ε*cueGain 0)) (δ0:=ε*cueGain 0/10) (a:=p) (H:=L)
      (b:=b) (R:=3*(ε*cueGain 0)) hp
      (by positivity) (by positivity) hb.1
      (fun i ↦ by fin_cases i <;> norm_num [readLevel])
      (by linarith [hb.2]) hstart hnoise
    intro t ht hprefix s hs i
    have hsL : s∈Ioc p (p+L) := ⟨hs.1,by linarith [hs.2,ht.2]⟩
    have hxy (j : Fin 6) :
        |G.x s j-readReference (ν : ℝ) (s-p) j| ≤ 3*(ε*cueGain 0) := by
      have h := hprefix (s-p) ⟨by linarith [hs.1],by linarith [hs.2]⟩ j
      rw [add_sub_cancel] at h
      simpa only [id_eq,hνeq,readReference,PhysicalGlobalData.x] using h
    exact (calibrated_native_targets hν hlam hε G hd continued hs.1.le hρ
      hM hMD (hinput s hsL) (hres s hsL) (hx s ⟨hs.1.le,hsL.2⟩) hxy
      (hW s hsL) (hactive s hsL) (haux s hsL)).1 i
  refine ⟨htube,?_⟩
  intro s hs
  have hxy (j : Fin 6) :
      |G.x s j-readReference (ν : ℝ) (s-p) j| ≤ 3*(ε*cueGain 0) := by
    have h := (htube (s-p) ⟨by linarith [hs.1],by linarith [hs.2]⟩ j).le
    simpa only [add_sub_cancel] using h
  exact (calibrated_native_targets hν hlam hε G hd continued hs.1.le hρ
    hM hMD (hinput s hs) (hres s hs) (hx s ⟨hs.1.le,hs.2⟩) hxy
    (hW s hs) (hactive s hs) (haux s hs)).2

end
end MindFormal.A695LogicPaper.TC7
