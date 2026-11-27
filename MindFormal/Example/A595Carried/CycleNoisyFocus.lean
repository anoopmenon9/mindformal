import MindFormal.Example.A595Carried.CycleNoisyBox
import MindFormal.Example.A595Carried.CycleSafeLead
import MindFormal.Example.A595Carried.CycleFocus

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable (G : PhysicalGlobalData 2 2 Unit Unit) (hd : G.data=reference.data)
  (hr : G.reads=reference.reads) (hi : G.state 0=initial.val) (hp : G.pause true=1)
  (hu : ∀ t i,100≤ G.input t i ∧ G.input t i≤ 101)
  {H : ℝ≥0} {b : ℝ} (hb : 0≤ b) (hbsmall : b≤ 1/1000)
  (hn : ∀ s∈Icc (0:ℝ) H,∀ c : Coord,|G.driver s.toNNReal c|≤ b)
  (hsecond : ∀ s∈Icc (0:ℝ) H,G.input s 1=100)

include hd hi hu hb hbsmall hn hsecond in
theorem noisy_target_lead {t : ℝ} (ht : t∈Icc (0:ℝ) H)
    (hq : G.pulse t=heldMode (some 0)) : (1/10:ℝ)≤ G.target 0 t-G.target 1 t := by
  have hbds := noisy_box G hd hi hu hb hbsmall hn t ht
  have hx (i : Fin 2) : 0≤ mindActivity (G.state t) i ∧ mindActivity (G.state t) i≤ 1 := by
    refine ⟨(G.realPath t).property.1 i,?_⟩
    linarith [(hbds.2.1 i).2]
  have hW (i j : Fin 2) : |mindRelation (G.state t) i j|≤ 3 := by
    rw [abs_le]
    constructor <;> linarith [(hbds.1 i j).1,(hbds.1 i j).2]
  change (1/10:ℝ)≤ normalizedTarget G.data.activity.σ G.data.activity.g
    (assembledInputs G.data (G.input t) (G.pulse t) (G.state t)) 0-
    normalizedTarget G.data.activity.σ G.data.activity.g
      (assembledInputs G.data (G.input t) (G.pulse t) (G.state t)) 1
  rw [hd]
  exact safe_target_lead (G.state t) (G.input t) (G.pulse t) (hu t) (hsecond t ht) hq hx hW

include hd hi hu hb hbsmall hn hsecond in
theorem noisy_activity_lead {t : ℝ} (ht : t∈Icc (0:ℝ) H)
    (hq : ∀ s∈Ioo 0 t,G.pulse s=heldMode (some 0)) :
    (1/10:ℝ)-4*b≤ mindActivity (G.state t) 0-mindActivity (G.state t) 1 := by
  have hconv : (1/10:ℝ)≤ G.targetConv 0 t-G.targetConv 1 t := by
    change (1/10:ℝ)≤ expConv G.data.activity.ν (mindActivity (G.state 0) 0) (G.target 0) t-
      expConv G.data.activity.ν (mindActivity (G.state 0) 1) (G.target 1) t
    rw [expConv_difference _ _ (G.target_integrable 0 ht.1) (G.target_integrable 1 ht.1)]
    apply expConv_lower_open G.data.activity.ν_pos ht.1
    · rw [hi]
      norm_num [initial,mindActivity]
    · exact (G.target_integrable 0 ht.1).sub (G.target_integrable 1 ht.1)
    · intro s hs
      exact noisy_target_lead G hd hi hu hb hbsmall hn hsecond
        ⟨hs.1.le,hs.2.le.trans ht.2⟩ (hq s hs)
  have h0 := G.activity_near_targetConv 0 (ϖ := b)
    (fun s hs ↦ hn s hs (.inr (.inl 0))) t ht
  have h1 := G.activity_near_targetConv 1 (ϖ := b)
    (fun s hs ↦ hn s hs (.inr (.inl 1))) t ht
  linarith [(abs_le.mp h0).1,(abs_le.mp h1).2]

include hr in
theorem noisy_score_error (t : ℝ) (i : Fin 2) :
    |G.reads.scores true (G.realPath t) i-mindActivity (G.state t) i|≤ 1/5000 := by
  have hs : G.reads.scores true (G.realPath t) i=mindActivity (G.state t) i+
      (1/10000)*(Real.tanh (mindValue (G.state t) i 0 ())-
        Real.tanh (mindValue (G.state t) i 1 ())) := by rw [hr]; rfl
  rw [hs,add_sub_cancel_left,abs_le]
  have h0 := abs_lt.mp (Real.abs_tanh_lt_one (mindValue (G.state t) i 0 ()))
  have h1 := abs_lt.mp (Real.abs_tanh_lt_one (mindValue (G.state t) i 1 ()))
  constructor <;> linarith

include hd hr hi hu hb hbsmall hn in
theorem noisy_focus_qualifies {t : ℝ} (ht : t∈Icc (0:ℝ) H) (i : Fin 2) :
    0≤ G.reads.guards true (G.realPath t) i := by
  have hs := abs_le.mp (noisy_score_error G hr t i)
  have hx := (noisy_box G hd hi hu hb hbsmall hn t ht).2.1 i
  have hg : G.reads.guards true (G.realPath t) i=
      min (mindActivity (G.state t) i-1/20) (G.reads.scores true (G.realPath t) i) := by
    rw [hr]
    change min (_-((1/20:ℚ):ℝ)) (_-((0:ℚ):ℝ))=_
    norm_num
    rfl
  rw [hg]
  apply le_min <;> linarith

include hd hr hi hp hu hb hbsmall hn hsecond in
/-- Both noisy native clocks retain their release record. This induction
derives IV's winners from the paid original drivers and previous native pulses. -/
theorem noisy_focuses (k : ℕ) (hk : (k:ℝ)≤ H) :
    ((G.native H true).search k).event=some ((k:ℝ),0) := by
  have hall := RetellingSeparation.native_schedule_strict (G.native H true) (fun _ ↦ (0:Fin 2))
    (fun m hm prev ↦ by
      have hmH : (m:ℝ)≤ H := by simpa only [hp,mul_one] using hm
      have hq (s : ℝ) (hs : s∈Ioo 0 (m:ℝ)) : G.pulse s=heldMode (some 0) := by
        have hh := native_schedule_held_pulse (G.native H true) 0 prev hs.1.le
          (by simpa only [hp,mul_one] using hs.2)
        funext i
        rw [physicalGlobal_native_focus_field G H s ⟨hs.1.le,hs.2.le.trans hmH⟩ i,hh]
      have hl := noisy_activity_lead G hd hi hu hb hbsmall hn hsecond
        ⟨Nat.cast_nonneg m,hmH⟩ hq
      refine ⟨?_,?_⟩
      · simpa only [hp,mul_one] using noisy_focus_qualifies G hd hr hi hu hb hbsmall hn
          ⟨Nat.cast_nonneg m,hmH⟩ 0
      · intro j hj _
        have hj1 : j=1 := by fin_cases j <;> simp_all
        subst j
        simp only [hp,mul_one]
        have h0 := abs_le.mp (noisy_score_error G hr (m:ℝ) 0)
        have h1 := abs_le.mp (noisy_score_error G hr (m:ℝ) 1)
        linarith)
  simpa only [hp,mul_one] using hall k (by simpa only [hp,mul_one] using hk)

include hd hr hi hp hu hb hbsmall hn hsecond in
theorem noisy_pulse {t : ℝ} (ht : t∈Icc (0:ℝ) H) :
    G.pulse t=heldMode (some 0) := by
  let m := ⌊t⌋₊+1
  have htm : t<(m:ℝ) := by
    simpa only [m,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one t
  have prev (k : ℕ) (hk : k < m) :
      ((G.native H true).search k).event=some ((k:ℝ)*G.pause true,0) := by
    have hkt : (k:ℝ)≤ t := by
      have hkf : k≤ ⌊t⌋₊ := by omega
      exact (by exact_mod_cast hkf : (k:ℝ)≤ (⌊t⌋₊:ℝ)).trans (Nat.floor_le ht.1)
    simpa only [hp,mul_one] using
      noisy_focuses G hd hr hi hp hu hb hbsmall hn hsecond k (hkt.trans ht.2)
  have hh := native_schedule_held_pulse (G.native H true) 0 prev ht.1
    (by simpa only [hp,mul_one] using htm)
  funext i
  rw [physicalGlobal_native_focus_field G H t ht i,hh]

end
end MindFormal.A595Carried.Cycle
