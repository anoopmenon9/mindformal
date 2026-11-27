import MindFormal.Chapters.Ch02.CompanionPressTransfer
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.StateExperiment
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- 02.16 on each of the two continuing own-noise runs. `false` is
single-cue preparation and `true` compound preparation. The only reference
ODE is the verified mathematical comparison (16.1). Its quadrature, the
actual training error, the subsequent value motion, both native press
counts, the defined-trial group, and its conditional mean are conclusions.
All test margins below are inequalities of the computed comparisons. -/
theorem companion_suppression_on_own_noise
    (E : Bool → StateExperiment Ω N n T Λ J) (Ht : ℝ≥0)
    (B : ∀ g, OwnBox (E g) Ht) (C : ∀ g, LoadComparison (B g))
    (Rread : ∀ g, OutputComparison (C g)) (hHt : ∀ g, Ht ≤ (E g).horizon)
    (press base : Fin N) (b : Fin n) (a : T)
    (γ : Bool → Fin N → ℝ) (z : Bool → ℝ → ℝ)
    (e0 dv Lv Ev' : Bool → ℝ) {H av : ℝ} {h h' shock : ℝ → ℝ}
    (hH : 0 ≤ H) (htrain : H ≤ Ht) (hav : 0 < av)
    (he0 : ∀ g, 0 ≤ e0 g) (hdv : ∀ g, 0 ≤ dv g) (hLv : ∀ g, 0 ≤ Lv g)
    (hh : ∀ t, HasDerivAt h (h' t) t) (hh' : Continuous h')
    (hshock : IntervalIntegrable shock volume 0 H) (hz : ∀ g, Continuous (z g))
    (hzEq : ∀ g, ∀ t ∈ Icc 0 H, z g t = ∫ s in (0 : ℝ)..t,
      (E g).mind.drift.η b*h s*(shock s+(∑ j, γ g j^2)*
        (h' s-h s/(E g).mind.drift.τ a)*z g s))
    (hstart : ∀ g, ∀ ω ∈ (B g).stream, ∀ i,
      |mindValue ((E g).start.state ω).val i b a| ≤ e0 g)
    (hrow : ∀ g, ∀ t ∈ Icc 0 H, ∀ i,
      ∑ j, |(E g).mind.drift.η b*h t*(h' t-h t/(E g).mind.drift.τ a)*γ g i*γ g j| ≤ Lv g)
    (trainingInputs : Bool → ℝ → Set (Fin N → ℝ))
    (hTrainingInputs : ∀ g, ∀ ω ∈ (B g).stream, ∀ hist,
      ChronologicalHistory hist → ∀ t ∈ Icc 0 H,
      strictPastInput (E g).world.world t hist ω ∈ trainingInputs g t)
    (hdefect : ∀ g, ∀ s0 ∈ (B g).starts, ∀ s,
      InCorridorBox s0.val (B g).X (B g).Xr (B g).ρW (B g).ρv s →
      ∀ t ∈ Icc 0 H, ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ (B g).inputs → u ∈ trainingInputs g t →
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i,
      |assembledDrift (E g).mind.drift u q s (.inr (.inr (.inl (i,b,a))))-
        (E g).mind.drift.η b*h t*γ g i*(shock t+(h' t-h t/(E g).mind.drift.τ a)*
          ∑ j, γ g j*mindValue s j b a)| ≤ dv g)
    (hread : ∀ g, ∀ s0 ∈ (B g).starts, ∀ s : PhysicalState N n T Λ,
      InCorridorBox s0.val (B g).X (B g).Xr (B g).ρW (B g).ρv s.val →
      (E g).mind.reads.output (physicalReadState press s)=
        mindActivity s.val press-av*mindValue s.val press b a)
    (hEv' : ∀ g, companionError (B g) H (e0 g) (dv g) (Lv g)+
      (B g).Kv*((Ht : ℝ)-H)+2*(B g).ϖv ≤ Ev' g)
    {η τ pL q QS : ℝ} (hη : 0 < η) (hpL : 0 < pL) (hq : 0 < q) (hQS : 0 ≤ QS)
    (hmatched : ∀ g, (E g).mind.drift.η b=η ∧ (E g).mind.drift.τ a=τ)
    (hlight : ∀ g, γ g press=pL)
    (hQSsum : ∑ j, γ false j^2=QS) (hQCsum : ∑ j, γ true j^2=QS+q^2)
    (hshock0 : ∀ s, 0 ≤ shock s) (hpresence0 : ∀ s, 0 ≤ h s)
    {m : ℕ} (shockStart len hj Rj Bminus Bplus : Fin m → ℝ)
    (hlen : ∀ j, 0 < len j)
    (hin : ∀ j, 0 ≤ shockStart j ∧ shockStart j+len j ≤ H)
    (hdisj : ∀ j k, j ≠ k → Disjoint
      (Icc (shockStart j) (shockStart j+len j)) (Icc (shockStart k) (shockStart k+len k)))
    (hoff : ∀ s ∈ Icc 0 H, (∀ j, s ∉ Icc (shockStart j) (shockStart j+len j)) → shock s=0)
    (hbounds : ∀ j, ∀ s ∈ Icc (shockStart j) (shockStart j+len j),
      hj j ≤ h s ∧ Rj j ≤ shock s ∧ Bminus j ≤ shockFeedback τ h H s ∧
        shockFeedback τ h H s ≤ Bplus j)
    (hhj : ∀ j, 0 ≤ hj j) (hRj : ∀ j, 0 ≤ Rj j) (hBm : ∀ j, 0 < Bminus j)
    (valueMargin : Ev' false+Ev' true < η*pL*∑ j,
      len j*hj j*Rj j*Real.exp (-η*QS*Bplus j)*(1-Real.exp (-η*q^2*Bminus j)))
    (d onset D : ℝ) (LB UB LL UL : Bool → ℝ) (k : Bool → ℕ) (mB : ℕ) (mL : Bool → Option ℕ)
    (hd : H ≤ d) (hD : 0 ≤ D) (htest : onset+D ≤ Ht)
    (hBL : ∀ g, d ≤ LB g) (hBU : ∀ g, LB g ≤ UB g)
    (hclock : ∀ g, ∀ ω ∈ (B g).stream,
      d ≤ (((E g).supportHistory ω).native Ht false).release (k g) ∧
      (((E g).supportHistory ω).native Ht false).release (k g) ≤ (UB g) ∧
      (((E g).supportHistory ω).native Ht false).release (k g) < d+(E g).mind.pause false)
    (hbeforeB : ∀ g, ∀ t ∈ Ico d (LB g), ∀ i,
      trainedPressUpper (Rread g) press av (γ g press*z g H)
        (companionError (B g) H (e0 g) (dv g) (Lv g)) H t i < 0)
    (hqualB : ∀ g, 0 ≤ trainedPressLower (Rread g) press av (γ g press*z g H)
      (companionError (B g) H (e0 g) (dv g) (Lv g)) H (UB g) base)
    (hrivalsB : ∀ g, ∀ t ∈ Icc (LB g) ((UB g)+mB*(E g).mind.pause false), ∀ i, i ≠ base →
      trainedPressUpper (Rread g) press av (γ g press*z g H)
        (companionError (B g) H (e0 g) (dv g) (Lv g)) H t i < 0)
    (hpersistB : ∀ g, ∀ t ∈ Icc ((LB g)+(E g).mind.pause false) ((UB g)+mB*(E g).mind.pause false),
      0 ≤ trainedPressLower (Rread g) press av (γ g press*z g H)
        (companionError (B g) H (e0 g) (dv g) (Lv g)) H t base)
    (hlastB : ∀ g, (UB g)+mB*(E g).mind.pause false < onset)
    (hnextB : ∀ g, onset ≤ (LB g)+(mB+1)*(E g).mind.pause false)
    (hquiet : ∀ g, mL g=none → ∀ t ∈ Icc onset (onset+D), ∀ i,
      (i=base ∨ i=press) → trainedPressUpper (Rread g) press av (γ g press*z g H)
        (companionError (B g) H (e0 g) (dv g) (Lv g)) H t i < 0)
    (hLL : ∀ g, mL g ≠ none → onset ≤ (LL g) ∧ (LL g) ≤ (UL g))
    (hclockL : ∀ g, mL g ≠ none → (UB g)+(mB+1)*(E g).mind.pause false ≤ (UL g))
    (hbeforeL : ∀ g, mL g ≠ none → ∀ t ∈ Ico onset (LL g), ∀ i,
      trainedPressUpper (Rread g) press av (γ g press*z g H)
        (companionError (B g) H (e0 g) (dv g) (Lv g)) H t i < 0)
    (hqualL : ∀ g, mL g ≠ none → 0 ≤ trainedPressLower (Rread g) press av (γ g press*z g H)
      (companionError (B g) H (e0 g) (dv g) (Lv g)) H (UL g) press)
    (hrivalsL : ∀ g m, mL g=some m → ∀ t ∈ Icc (LL g) ((UL g)+m*(E g).mind.pause false), ∀ i,
      i ≠ press → trainedPressUpper (Rread g) press av (γ g press*z g H)
        (companionError (B g) H (e0 g) (dv g) (Lv g)) H t i < 0)
    (hpersistL : ∀ g m, mL g=some m →
      ∀ t ∈ Icc ((LL g)+(E g).mind.pause false) ((UL g)+m*(E g).mind.pause false),
      0 ≤ trainedPressLower (Rread g) press av (γ g press*z g H)
        (companionError (B g) H (e0 g) (dv g) (Lv g)) H t press)
    (hlastL : ∀ g m, mL g=some m → (UL g)+m*(E g).mind.pause false ≤ onset+D)
    (hnextL : ∀ g m, mL g=some m → onset+D < (LL g)+(m+1)*(E g).mind.pause false)
    (hε : ∀ g, (B g).errorProbability < 1)
    (ratioMargin :
      (B true).errorProbability/(1-(B true).errorProbability)+
        (B false).errorProbability/(1-(B false).errorProbability) <
      (((mL true).elim 0 (fun m ↦ m+1) : ℕ) : ℝ)/
        ((((mL true).elim 0 (fun m ↦ m+1) : ℕ) : ℝ)+((mB+1 : ℕ) : ℝ))-
      (((mL false).elim 0 (fun m ↦ m+1) : ℕ) : ℝ)/
        ((((mL false).elim 0 (fun m ↦ m+1) : ℕ) : ℝ)+((mB+1 : ℕ) : ℝ))) :
    (η*pL*∑ j, len j*hj j*Rj j*Real.exp (-η*QS*Bplus j)*
      (1-Real.exp (-η*q^2*Bminus j)) ≤ γ false press*z false H-γ true press*z true H) ∧
    (∀ g, z g H=learnedFactor ((E g).mind.drift.η b) ((E g).mind.drift.τ a)
      h shock H (∑ j, γ g j^2)) ∧
    (∃ good : Bool → Set Ω, (∀ g,
      MeasurableSet (good g) ∧ good g ⊆ (B g).stream ∧
      1-(B g).errorProbability ≤ (E g).ground.μ.real (good g) ∧
      ∀ ω ∈ good g,
      (∀ t ∈ Icc 0 H, ∀ i,
        |mindValue (((E g).supportHistory ω).state t) i b a-γ g i*z g t| ≤
          companionError (B g) H (e0 g) (dv g) (Lv g)) ∧
      (∀ t ∈ Icc H (Ht : ℝ), ∀ i,
        |mindValue (((E g).supportHistory ω).state t) i b a-γ g i*z g H| ≤ Ev' g) ∧
      nativePressesIn (((E g).supportHistory ω).native Ht false) base press (Ico d onset)=mB+1 ∧
      nativePressesIn (((E g).supportHistory ω).native Ht false) base press
        (Icc onset (onset+D))=(mL g).elim 0 (fun m ↦ m+1)) ∧
      ∀ ωS ∈ good false, ∀ ωC ∈ good true, ∀ t ∈ Icc H (Ht : ℝ),
        mindValue (((E true).supportHistory ωC).state t) press b a <
          mindValue (((E false).supportHistory ωS).state t) press b a) ∧
    (∫ ω, nativePressRatio (((E false).supportHistory ω).native Ht false) base press d onset D
      ∂cond (E false).ground.μ {ω | 0 <
        nativePressesIn (((E false).supportHistory ω).native Ht false) base press
          (Icc onset (onset+D))+
        nativePressesIn (((E false).supportHistory ω).native Ht false) base press (Ico d onset)}) <
    ∫ ω, nativePressRatio (((E true).supportHistory ω).native Ht false) base press d onset D
      ∂cond (E true).ground.μ {ω | 0 <
        nativePressesIn (((E true).supportHistory ω).native Ht false) base press
          (Icc onset (onset+D))+
        nativePressesIn (((E true).supportHistory ω).native Ht false) base press (Ico d onset)} := by
  have hcase (g : Bool) := (E g).companion_continuation_event (B g) (hHt g) press b a (γ g)
    hH htrain (he0 g) (hdv g) (hLv g) hh hh' hshock (hz g) (hzEq g) (hstart g)
    (hrow g) (trainingInputs g) (hTrainingInputs g) (hdefect g)
  have hrefGap : η*pL*∑ j, len j*hj j*Rj j*Real.exp (-η*QS*Bplus j)*
      (1-Real.exp (-η*q^2*Bminus j)) ≤ γ false press*z false H-γ true press*z true H := by
    rw [(hcase false).1,(hcase true).1,hQSsum,hQCsum,hlight false,hlight true,
      (hmatched false).1,(hmatched true).1,(hmatched false).2,(hmatched true).2]
    exact finite_shock_bound hη hpL hq hQS hH
      (continuous_iff_continuousAt.mpr fun t ↦ (hh t).continuousAt) hshock
      hshock0 hpresence0 shockStart len hj Rj Bminus Bplus hlen hin hdisj hoff hbounds hhj hRj hBm
  choose good hgood using fun g ↦ (hcase g).2
  have hcounts (g : Bool) (ω : Ω) (hω : ω ∈ good g) := by
    have hg := (hgood g).2.2.2 ω hω
    have hstream := (hgood g).2.1 hω
    have henclosure : ∀ t ∈ Icc d (onset+D), ∀ i,
        trainedPressLower (Rread g) press av (γ g press*z g H)
          (companionError (B g) H (e0 g) (dv g) (Lv g)) H t i ≤
          ((E g).supportHistory ω).reads.guards false (((E g).supportHistory ω).realPath t) i ∧
        ((E g).supportHistory ω).reads.guards false (((E g).supportHistory ω).realPath t) i ≤
          trainedPressUpper (Rread g) press av (γ g press*z g H)
            (companionError (B g) H (e0 g) (dv g) (Lv g)) H t i := by
      intro t ht i
      have ht' : t ∈ Icc (0 : ℝ) Ht := ⟨hH.trans (hd.trans ht.1),ht.2.trans htest⟩
      exact trained_press_guard_enclosure (Rread g) press b a hav.le (hread g) hstream ht'
        (hg.2.1 t ht').1
        (fun j ↦ (C g).path_error hg.1 hstream (fun s hs ↦ (hg.2.1 s hs).1)
          (fun s hs c ↦ ((hg.2.1 s hs).2 c).le) ht' j)
        (hg.2.2.2 t ⟨hd.trans ht.1,ht'.2⟩ press) i
    exact continuing_native_press_counts (((E g).supportHistory ω).native Ht false) base press
      (k g) mB (mL g) _ _ (hH.trans hd) htest hD (hBL g) (hBU g) (hclock g ω hstream)
      henclosure (hbeforeB g) (hqualB g) (hrivalsB g) (hpersistB g) (hlastB g) (hnextB g)
      (hquiet g) (hLL g) (hclockL g) (hbeforeL g) (hqualL g) (hrivalsL g) (hpersistL g)
      (hlastL g) (hnextL g)
  have hvtest (g : Bool) (ω : Ω) (hω : ω ∈ good g) (t : ℝ) (ht : t ∈ Icc H (Ht : ℝ))
      (i : Fin N) : |mindValue (((E g).supportHistory ω).state t) i b a-γ g i*z g H| ≤ Ev' g := by
    apply (((hgood g).2.2.2 ω hω).2.2.2 t ht i).trans
    change companionError (B g) H (e0 g) (dv g) (Lv g)+
      (B g).Kv*(t-H)+2*(B g).ϖv ≤ _
    have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 H) (B g).Kv_nonneg
    linarith [hEv' g]
  refine ⟨hrefGap,fun g ↦ (hcase g).1,⟨good,?_,?_⟩,?_⟩
  · intro g
    refine ⟨(hgood g).1,(hgood g).2.1,(hgood g).2.2.1,?_⟩
    intro ω hω
    have hg := (hgood g).2.2.2 ω hω
    refine ⟨hg.2.2.1,?_,hcounts g ω hω⟩
    exact hvtest g ω hω
  · intro ωS hS ωC hC t ht
    have hS' := abs_le.mp (hvtest false ωS hS t ht press)
    have hC' := abs_le.mp (hvtest true ωC hC t ht press)
    linarith
  · have hm (g : Bool) := (E g).native_press_conditional_mean Ht base press d onset D
      (good g) (hgood g).1 (hε g) (hgood g).2.2.1
      ((mL g).elim 0 (fun m ↦ m+1)) (mB+1) (by omega) (hcounts g)
    linarith [(hm false).2.2.2,(hm true).2.2.1]

end
end MindFormal.StateExperiment
