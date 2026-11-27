import MindFormal.Chapters.Ch11.PageConsequences.NativeAttention
set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.PageConsequences
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- TR2 P3 closes its complete recurrent target allowance and original
native focus/blank outcome from the two-writer cap. It assumes the source's
rival and preceding-blank holds, never qualification or the current winner. -/
theorem native_attention {N : ℕ} (P : PageReductions.Flat.Parameters N)
    (hsat : P.saturated=false) (hres : P.residue=0)
    (G : PhysicalGlobalData N 1 Unit Unit)
    (hd : G.data=canonicalPresenceData (PageReductions.Flat.mind P).drift)
    (hreads : G.reads=(PageReductions.Flat.mind P).reads)
    (H : ℝ≥0) (k : ℕ) (word : Fin N)
    (a d U X K0 K δ bx bw : ℝ)
    (ha : 0 ≤ a) (hdur : 0 < d) (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hδ : 0 ≤ δ) (hbx : 0 ≤ bx) (hbw : 0 ≤ bw)
    (hX : max (⨆ i,mindActivity (G.state 0) i) (1-P.activity.g)+2*bx ≤ X)
    (rstart : ∀ i,mindTrace (G.state 0) i () ≤ X)
    (Wstart : ∀ i j, |mindRelation (G.state 0) i j| ≤ K0)
    (input : ∀ t ∈ Icc (0:ℝ) H, ∀ i,G.input t i ≤ U)
    (display : ∀ t ∈ Ioo a (a+d),G.input t=fun i ↦ if i=word then U else 0)
    (blankInput : ∀ t ∈ Ioo (a+d) H,G.input t=0)
    (nx : ∀ t ∈ Icc (0:ℝ) H, ∀ i,|G.driver t.toNNReal (.inr (.inl i))| ≤ bx)
    (nw : ∀ t ∈ Icc (0:ℝ) H, ∀ i j,|G.driver t.toNNReal (.inl (i,j))| ≤ bw)
    (close : K0+P.gain*((1-P.β)*X*(U+P.focus+N*K*X)+P.β*X*(X+K))*H+bw < K)
    (hι : P.awareness ≤ P.attention) (hι0 : 0 < P.attention)
    (horizon : a+d ≤ H)
    (entry : mindActivity (G.state a) word ≤ δ)
    (expired : ∀ m < k, ∀ s i,((G.native H true).search m).event=some (s,i) → s+G.pause true ≤ a)
    (released : (G.native H true).release k ≤ a)
    (blank : ∀ t ∈ Ico ((G.native H true).release k) a, ∀ i,mindActivity (G.state t) i <
      P.attention)
    (rivals : ∀ t ∈ Icc a (a+d), ∀ i,i ≠ word → mindActivity (G.state t) i < P.attention) :
    let target := max (U/(P.activity.σ+U)-P.activity.g) 0
    let ab := max (P.focus/(P.activity.σ+P.focus)-P.activity.g) 0
    let dT := (N+1)*N*K*X/P.activity.σ
    let ζ := δ+dT+8*bx
    let early := Real.log (target/(target-P.attention+ζ))/P.activity.ν
    let late := Real.log (target/(target-P.attention-ζ))/P.activity.ν
    ζ < min P.attention (target-P.attention) → late ≤ d →
    ab+ζ < P.attention →
    d+max 0 (Real.log ((X-ab)/(P.attention-ζ-ab))/P.activity.ν) < G.pause true →
    ∃ τ, τ ∈ Icc (a+early) (a+late) ∧
      ((G.native H true).search k).event=some (τ,word) ∧
      (∀ t ∈ Ico a τ,G.pulse t=0) ∧
      ((G.native H true).search (k+1)).event=none ∧
      (∀ m,k < m → ((G.native H true).search m).event=none) ∧
      (∀ t ∈ Icc (τ+G.pause true) H,G.pulse t=0) := by
  classical
  intro target ab dT ζ early late room duration blankroom refractory
  have cap := flat_active_cap P hsat G hd H U X K0 K bx bw hU hbx hbw hK hX rstart Wstart input
    nx nw close
  have hX0 : 0 ≤ X := by
    have hh := le_max_right (⨆ i,mindActivity (G.state 0) i) (1-P.activity.g)
    linarith [P.activity.g_lt_one]
  have hσ := P.activity.σ_pos
  have hT : 0 ≤ dT := by dsimp [dT]; positivity
  have hn (s t : ℝ) (hs : s ∈ Icc (0:ℝ) H) (ht : t ∈ Icc (0:ℝ) H) (i) :
      |G.driver t.toNNReal (.inr (.inl i))-G.driver s.toNNReal (.inr (.inl i))| ≤ 2*bx := by
    have hh := norm_sub_le (G.driver t.toNNReal (.inr (.inl i))) (G.driver s.toNNReal (.inr
      (.inl i)))
    simp only [Real.norm_eq_abs] at hh
    linarith [nx t ht i,nx s hs i]
  have target0 (t) (ht : t ∈ Ioo a (a+d)) (hp : G.pulse t=0) : |G.target word t-target| ≤ dT := by
    have htH : t ∈ Icc (0:ℝ) H := ⟨ha.trans ht.1.le,ht.2.le.trans horizon⟩
    have he := active_target_error P hres (G.state t) (G.input t) (G.pulse t)
      (G.realPath t).property (G.input_nonneg t)
      (fun i ↦ (G.pulse_mem t i).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ h ▸ zero_le_one))
      (fun i ↦ (cap t htH).1 i |>.1) (fun i j ↦ ((cap t htH).2 i j).le) word
    have hg : G.target word t=normalizedTarget P.activity.σ P.activity.g
        (assembledInputs (canonicalPresenceData (PageReductions.Flat.mind P).drift)
          (G.input t) (G.pulse t) (G.state t)) word := by
      unfold PhysicalGlobalData.target
      rw [hd]
      rfl
    rw [hg] at ⊢
    convert he using 1
    rw [display t ht,hp]
    simp [normalizedTarget,pool,target,Finset.sum_ite_eq',Finset.mem_univ]
  obtain ⟨τ,ht,hit,pre⟩ := native_word P G hd hreads H k word a d target δ dT bx ha hdur hδ hT hbx
    hι hι0 room horizon duration entry expired released blank rivals target0
    (fun t ht ↦ hn a t ⟨ha,by linarith⟩ ⟨ha.trans ht.1,ht.2.trans horizon⟩ word)
  have early0 : 0 ≤ early := by
    have hζ : 0 ≤ ζ := by dsimp [ζ]; positivity
    have hroom := lt_min_iff.mp room
    have den : 0 < target-P.attention+ζ := by linarith [hroom.2]
    exact div_nonneg (Real.log_nonneg ((one_le_div den).mpr (by linarith [hroom.1])))
      P.activity.ν_pos.le
  have post := native_blank P G hd hreads H k word a d τ X ab δ dT bx ha hdur.le hbx hT
    (le_max_right _ _) hδ hX0 (by linarith [ht.1]) hit blankroom refractory
    (fun i ↦ ((cap (a+d) ⟨by linarith,horizon⟩).1 i).1)
    (fun t ht i ↦ undriven_target P hres G hd t i
      (fun j ↦ ((cap t ⟨by linarith [ht.1],ht.2.le⟩).1 j).1)
      (fun j l ↦ ((cap t ⟨by linarith [ht.1],ht.2.le⟩).2 j l).le)
      (by rw [blankInput t ht]; rfl))
    (fun t ht i ↦ hn (a+d) t ⟨by linarith,horizon⟩ ⟨by linarith [ht.1],ht.2⟩ i)
  exact ⟨τ,ht,hit,pre,post⟩

/-- Timing uncertainty is paid as jump height times time uncertainty. The
trace's exponential factor is at most one on the physical word interval. -/
theorem attention_timing_error {ℓ Rp lam fU fA lo t hi : ℝ}
    (hlam : 0 ≤ lam) (hlo : 0 ≤ lo) (hlt : lo ≤ t) (hth : t ≤ hi) :
    |(ℓ*Rp*(fU-fA))*(∫ s in lo..t,Real.exp (-lam*s))| ≤
      |ℓ*Rp*(fU-fA)| *(hi-lo) := by
  have ep : Continuous (fun s : ℝ ↦ Real.exp (-lam*s)) := by fun_prop
  have nn : 0 ≤ ∫ s in lo..t,Real.exp (-lam*s) :=
    intervalIntegral.integral_nonneg hlt (fun _ _ ↦ (Real.exp_pos _).le)
  have ub := intervalIntegral.integral_mono_on (μ := volume) hlt (ep.intervalIntegrable lo t)
    (intervalIntegrable_const (c := (1:ℝ))) (fun s hs ↦
      Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))
  simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one] at ub
  rw [abs_mul,abs_of_nonneg nn]
  exact mul_le_mul_of_nonneg_left (ub.trans (by linarith)) (abs_nonneg _)

/-- The local dose gain is positive with the earlier trace held fixed.
It is not a monotonicity claim for a whole page or its final read. -/
theorem attention_dose_increment {ℓ Rp lam fU fA start duration : ℝ}
    (hℓ : 0 < ℓ) (hRp : 0 < Rp) (hlam : 0 < lam)
    (hf : fU < fA) (ht : start < duration) :
    ℓ*Rp/lam*(fU*(1-Real.exp (-lam*start))+
      fA*(Real.exp (-lam*start)-Real.exp (-lam*duration)))-
      ℓ*Rp/lam*fU*(1-Real.exp (-lam*duration)) > 0 := by
  have hex : 0 < Real.exp (-lam*start)-Real.exp (-lam*duration) := by
    apply sub_pos.mpr
    exact Real.exp_lt_exp.mpr (by nlinarith)
  have pos := mul_pos (div_pos (mul_pos hℓ hRp) hlam) (mul_pos (sub_pos.mpr hf) hex)
  convert pos using 1 ; ring

/-- The displayed P3 forcing is strictly raised by a positive attention
increment. This derives the coefficient inequality used in the local dose
comparison, including either clipped-target branch. -/
theorem attention_forcing_increase {σ β g U h : ℝ} (hσ : 0 < σ)
    (hβ : 0 < β) (hβ1 : β < 1) (hU : 0 ≤ U) (hh : 0 < h) :
    (1-β)*U+β*max (U/(σ+U)-g) 0 <
      (1-β)*(U+h)+β*max ((U+h)/(σ+(U+h))-g) 0 := by
  have hden : 0 < σ+U := by linarith
  have hden' : 0 < σ+(U+h) := by linarith
  have ratio : U/(σ+U) ≤ (U+h)/(σ+(U+h)) := by
    apply (div_le_div_iff₀ hden hden').mpr
    nlinarith
  have clips := max_le_max_right (0:ℝ) (sub_le_sub_right ratio g)
  have grow : 0 < (1-β)*h := mul_pos (by linarith) hh
  nlinarith [mul_le_mul_of_nonneg_left clips hβ.le]

/-- P3's actual primitive coefficients discharge its positive local gain;
the earlier sender trace is held fixed only in this named comparison. -/
theorem native_attention_dose_gain {N : ℕ} (P : PageReductions.Flat.Parameters N)
    {Rp U start duration : ℝ} (hRp : 0 < Rp) (hU : 0 ≤ U) (ht : start < duration) :
    let f := fun v ↦ (1-P.β)*v+P.β*max (v/(P.activity.σ+v)-P.activity.g) 0
    P.gain*Rp/P.rate*(f U*(1-Real.exp (-P.rate*start))+
      f (U+P.focus)*(Real.exp (-P.rate*start)-Real.exp (-P.rate*duration)))-
      P.gain*Rp/P.rate*f U*(1-Real.exp (-P.rate*duration)) > 0 := by
  intro f
  apply attention_dose_increment P.gain_pos hRp P.rate_pos
    (attention_forcing_increase P.activity.σ_pos P.β_pos P.β_lt_one hU P.focus_pos) ht

/-- With the same single focus window, an absent earlier sender trace
has zero dose while a positive trace has positive dose. Thus counting that
one pulse cannot determine its integral; the complete segment data is needed. -/
theorem attention_count_insufficient {ℓ Rp lam f : ℝ}
    (hℓ : 0 < ℓ) (hRp : 0 < Rp) (hlam : 0 < lam) (hf : 0 < f) :
    (ℓ*(0:ℝ)/lam*(f*(1-Real.exp (-lam))))=0 ∧
      0 < ℓ*Rp/lam*(f*(1-Real.exp (-lam))) := by
  constructor
  · ring
  · have he : 0 < 1-Real.exp (-lam) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    exact mul_pos (div_pos (mul_pos hℓ hRp) hlam) (mul_pos hf he)

/-- IV supplies the actual half-open pulse and both eligibility tests.
The refractory price and endpoint-inclusive finite count are native outcomes. -/
theorem native_attention_cost {N : ℕ} (P : PageReductions.Flat.Parameters N)
    (G : PhysicalGlobalData N 1 Unit Unit)
    (hreads : G.reads=(PageReductions.Flat.mind P).reads) (H : ℝ≥0) :
    (Set.Finite {k | ((G.native H true).search k).event ≠ none} ∧
      Set.ncard {k | ((G.native H true).search k).event ≠ none} ≤
        1+⌊(H:ℝ)/G.pause true⌋₊) ∧
    ∀ k τ word, ((G.native H true).search k).event=some (τ,word) →
      P.awareness ≤ mindActivity (G.state τ) word ∧
      P.attention ≤ mindActivity (G.state τ) word ∧
      (k:ℝ)*G.pause true ≤ τ ∧
      (∀ t ∈ Ico τ (τ+G.pause true), t ≤ H →
        G.pulse t=fun i ↦ if i=word then 1 else 0) ∧
      (k:ℝ)*G.pause true ≤ H := by
  classical
  refine ⟨native_schedule_finite_count (G.native H true),?_⟩
  intro k τ word hit
  have ht := ((G.native H true).search k).attained τ word hit
  have hg := ht.2.2
  change 0 ≤ G.reads.guards true (G.realPath τ) word at hg
  rw [hreads] at hg
  change 0 ≤ min (mindActivity (G.state τ) word-P.awareness)
    (mindActivity (G.state τ) word-P.attention) at hg
  obtain ⟨hw,ha⟩ := le_min_iff.mp hg
  have lower := native_event_time_lower (G.native H true) k τ word hit
  refine ⟨by linarith,by linarith,lower,?_,lower.trans ht.2.1⟩
  intro t htt htH
  have hτ0 : 0 ≤ τ :=
    (mul_nonneg (Nat.cast_nonneg k) (G.native H true).positive_pause.le).trans lower
  ext i
  rw [physicalGlobal_native_focus_field G H t ⟨hτ0.trans htt.1,htH⟩ i]
  by_cases hi : i=word
  · subst i
    simpa using native_pulse_on_selected (G.native H true) hit htt
  · simp only [hi,ite_false]
    unfold nativeFocusPulse
    apply ite_eq_right
    rintro ⟨n,s,hn,hst,hts⟩
    rcases lt_trichotomy n k with hnlt | hneq | hngt
    · have sep := native_event_separated (G.native H true) hnlt hn hit
      linarith [htt.1]
    · subst n
      have eq := Option.some.inj (hn.symm.trans hit)
      exact hi (congrArg Prod.snd eq)
    · have sep := native_event_separated (G.native H true) hngt hit hn
      linarith [htt.2]

end
end MindFormal.PageConsequences
