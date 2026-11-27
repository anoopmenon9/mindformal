import MindFormal.Chapters.Ch11.PageConsequences.ActiveCap
import MindFormal.Chapters.Ch11.PageConsequences.Cohold
import MindFormal.Run.NativePrefixExclusion
import MindFormal.Run.NativeHeldFocus
import Mathlib.Topology.Order.DenselyOrdered
set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.PageConsequences
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- A target may jump at the focus time; continuity of the physical activity
extends its pre-event bound to the endpoint without changing that target. -/
theorem activity_bounds_open {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (i : Fin N) {a t lo hi b : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (hlh : lo ≤ hi) (hb : 0 ≤ b)
    (target : ∀ s ∈ Ioo a t, lo ≤ G.target i s ∧ G.target i s ≤ hi)
    (noise : ∀ s ∈ Icc a t, |G.driver s.toNNReal (.inr (.inl i))-
      G.driver a.toNNReal (.inr (.inl i))| ≤ b) :
    referenceActivity G.data.activity.ν lo (mindActivity (G.state a) i) (t-a)-2*b ≤
      mindActivity (G.state t) i ∧
    mindActivity (G.state t) i ≤
      referenceActivity G.data.activity.ν hi (mindActivity (G.state a) i) (t-a)+2*b := by
  by_cases h : a=t
  · subst t
    simp only [sub_self,referenceActivity,mul_zero,Real.exp_zero,mul_one]
    constructor <;> linarith
  have hab : a < t := lt_of_le_of_ne hat h
  have bounds (s) (hs : s ∈ Ico a t) := G.activity_from_bounds i ha hs.1 hlo hhi hlh hb
    (fun r hr ↦ target r ⟨hr.1,hr.2.trans_lt hs.2⟩)
    (fun r hr ↦ noise r ⟨hr.1,hr.2.trans hs.2.le⟩)
  have hc : Continuous (fun s ↦ mindActivity (G.state s) i) := by unfold mindActivity; fun_prop
  have hl : Continuous (fun s ↦ referenceActivity G.data.activity.ν lo
      (mindActivity (G.state a) i) (s-a)-2*b) := by unfold referenceActivity; fun_prop
  have hu : Continuous (fun s ↦ referenceActivity G.data.activity.ν hi
      (mindActivity (G.state a) i) (s-a)+2*b) := by unfold referenceActivity; fun_prop
  have ht : t ∈ closure (Ico a t) := by rw [closure_Ico h]; exact ⟨hat,le_rfl⟩
  exact ⟨le_on_closure (fun s hs ↦ (bounds s hs).1) hl.continuousOn hc.continuousOn ht,
    le_on_closure (fun s hs ↦ (bounds s hs).2) hc.continuousOn hu.continuousOn ht⟩

/-- Before the pending native slot, every earlier pulse has expired and
every later slot is still in the future. This is obtained from chronology. -/
theorem pulse_before_pending {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (k : ℕ) (a t : ℝ)
    (ht : t ∈ Icc (0:ℝ) H) (hat : a ≤ t)
    (expired : ∀ m < k, ∀ s i, ((G.native H true).search m).event=some (s,i) →
      s+G.pause true ≤ a)
    (pending : ∀ s i, ((G.native H true).search k).event=some (s,i) → t < s) :
    G.pulse t=0 := by
  ext i
  rw [physicalGlobal_native_focus_field G H t ht i]
  unfold nativeFocusPulse
  apply ite_eq_right
  rintro ⟨m,s,he,hst,hts⟩
  by_cases hm : m < k
  · linarith [expired m hm s i he]
  cases hk : ((G.native H true).search k).event with
  | none =>
    have hn := native_terminal_after (G.native H true) k m (by omega) hk
    rw [hn] at he
    contradiction
  | some p =>
    have hp := pending p.1 p.2 hk
    by_cases hmk : m=k
    · subst m
      have heq := congrArg Prod.fst (Option.some.inj (hk.symm.trans he))
      linarith
    · have hh := native_event_separated (G.native H true) (by omega : k < m) hk he
      linarith [G.pause_pos true]

/-- TR2 P3's native first focus is bracketed by the full relation target
error and the entering/noise allowance. The pending search is an actual IV
slot. Past expiration and the preceding blank are checked numerically;
qualification, the event and its winner are conclusions. -/
theorem native_word {N : ℕ} (P : PageReductions.Flat.Parameters N)
    (G : PhysicalGlobalData N 1 Unit Unit)
    (hd : G.data=canonicalPresenceData (PageReductions.Flat.mind P).drift)
    (hreads : G.reads=(PageReductions.Flat.mind P).reads)
    (H : ℝ≥0) (k : ℕ) (word : Fin N)
    (a d target δ dT bx : ℝ) (ha : 0 ≤ a) (_hdur : 0 < d)
    (hδ : 0 ≤ δ) (hT : 0 ≤ dT) (hb : 0 ≤ bx)
    (hι : P.awareness ≤ P.attention) (hι0 : 0 < P.attention)
    (room : δ+dT+8*bx < min P.attention (target-P.attention))
    (horizon : a+d ≤ H)
    (duration : Real.log (target/(target-P.attention-(δ+dT+8*bx)))/P.activity.ν ≤ d)
    (entry : mindActivity (G.state a) word ≤ δ)
    (expired : ∀ m < k, ∀ s i, ((G.native H true).search m).event=some (s,i) →
      s+G.pause true ≤ a)
    (released : (G.native H true).release k ≤ a)
    (blank : ∀ t ∈ Ico ((G.native H true).release k) a, ∀ i,
      mindActivity (G.state t) i < P.attention)
    (rivals : ∀ t ∈ Icc a (a+d), ∀ i, i ≠ word →
      mindActivity (G.state t) i < P.attention)
    (target0 : ∀ t ∈ Ioo a (a+d), G.pulse t=0 → |G.target word t-target| ≤ dT)
    (noise : ∀ t ∈ Icc a (a+d),
      |G.driver t.toNNReal (.inr (.inl word))-G.driver a.toNNReal (.inr (.inl word))| ≤ 2*bx) :
    let ζ := δ+dT+8*bx
    let early := Real.log (target/(target-P.attention+ζ))/P.activity.ν
    let late := Real.log (target/(target-P.attention-ζ))/P.activity.ν
    ∃ t, t ∈ Icc (a+early) (a+late) ∧
      ((G.native H true).search k).event=some (t,word) ∧
      (∀ s ∈ Ico a t, G.pulse s=0) := by
  classical
  intro ζ early late
  have hζ : 0 ≤ ζ := by dsimp [ζ]; positivity
  have hroom : ζ < P.attention ∧ ζ < target-P.attention := lt_min_iff.mp room
  have htarget : 0 < target := by linarith
  have hν : G.data.activity.ν=P.activity.ν := by rw [hd]; rfl
  have hlow : 0 ≤ target-dT := by dsimp [ζ] at hroom; linarith
  have hup : 0 ≤ target+dT := by positivity
  have hl : 0 ≤ late := div_nonneg (Real.log_nonneg
    ((one_le_div (by linarith : 0 < target-P.attention-ζ)).mpr (by linarith))) P.activity.ν_pos.le
  have tlate : a+late ∈ Icc (0:ℝ) H := ⟨by linarith,(by linarith [duration,horizon])⟩
  have quiet {t : ℝ} (ht : t ∈ Icc a (a+d))
      (pending : ∀ s i, ((G.native H true).search k).event=some (s,i) → t < s) :
      G.pulse t=0 := pulse_before_pending G H k a t
        ⟨ha.trans ht.1,ht.2.trans horizon⟩ ht.1 expired pending
  have track (t) (ht : t ∈ Icc a (a+d))
      (pending : ∀ s ∈ Ioo a t, ∀ u i,
        ((G.native H true).search k).event=some (u,i) → s < u) :
      |mindActivity (G.state t) word-referenceActivity P.activity.ν target 0 (t-a)| ≤ ζ := by
    have enc := activity_bounds_open G word ha ht.1 hlow hup (by linarith) (by positivity : 0 ≤
      2*bx)
      (fun s hs ↦ by
        have hx := abs_le.mp (target0 s ⟨hs.1,hs.2.trans_le ht.2⟩
          (quiet ⟨hs.1.le,hs.2.le.trans ht.2⟩ (pending s hs)))
        exact ⟨by linarith [hx.1],by linarith [hx.2]⟩)
      (fun s hs ↦ noise s ⟨hs.1,hs.2.trans ht.2⟩)
    rw [hν] at enc
    have e0 := (Real.exp_pos (-P.activity.ν*(t-a))).le
    have e1 : Real.exp (-P.activity.ν*(t-a)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [P.activity.ν_pos,ht.1])
    have x0 : 0 ≤ mindActivity (G.state a) word := (G.realPath a).property.1 word
    dsimp [referenceActivity,ζ] at enc ⊢
    exact abs_le.mpr ⟨by nlinarith [mul_nonneg hT (sub_nonneg.mpr e1),mul_nonneg x0 e0],
      by nlinarith [mul_le_mul_of_nonneg_right entry e0,
        mul_le_mul_of_nonneg_left e1 hδ,mul_nonneg hT (sub_nonneg.mpr e1)]⟩
  have after (t i) (he : ((G.native H true).search k).event=some (t,i)) : a ≤ t := by
    have att := ((G.native H true).search k).attained t i he
    by_contra hn
    have hb' := blank t ⟨att.1,lt_of_not_ge hn⟩ i
    have hg : G.reads.guards true (G.realPath t) i < 0 := by
      rw [hreads]
      exact (min_le_right _ _).trans_lt (sub_neg.mpr hb')
    exact not_lt_of_ge att.2.2 hg
  have chosen : ∃ t i, ((G.native H true).search k).event=some (t,i) ∧ t ≤ a+late := by
    by_contra hn
    push Not at hn
    have tr := track (a+late) ⟨by linarith,by linarith [duration]⟩ (by
      intro s hs t i he
      exact hs.2.trans_le (le_of_lt (hn t i he)))
    have value : referenceActivity P.activity.ν target 0 late=P.attention+ζ := by
      convert referenceActivity_at_passage P.activity.ν_pos
        (by linarith : (0:ℝ) < P.attention+ζ) (by linarith : P.attention+ζ < target) using 1
      congr 1
      dsimp [passageTime,late]
      congr 2 ; ring
    simp only [add_sub_cancel_left,value] at tr
    have qualifies : 0 ≤ G.reads.guards true (G.realPath (a+late)) word := by
      rw [hreads]
      change 0 ≤ min (mindActivity (G.state (a+late)) word-P.awareness)
        (mindActivity (G.state (a+late)) word-P.attention)
      exact le_min (by linarith [(abs_le.mp tr).1]) (by linarith [(abs_le.mp tr).1])
    cases he : ((G.native H true).search k).event with
    | none => exact not_lt_of_ge qualifies (((G.native H true).search k).deferred he
        (a+late) ⟨released.trans (by linarith),tlate.2⟩ word)
    | some p => exact not_lt_of_ge qualifies (((G.native H true).search k).earliest
        p.1 p.2 he (a+late) (released.trans (by linarith)) (hn p.1 p.2 he) word)
  obtain ⟨t,i,he,hle⟩ := chosen
  have hat := after t i he
  have ht : t ∈ Icc a (a+d) := ⟨hat,by linarith [duration]⟩
  have att := ((G.native H true).search k).attained t i he
  have hi : i=word := by
    by_contra hne
    have hr := rivals t ht i hne
    have hneg : G.reads.guards true (G.realPath t) i < 0 := by
      rw [hreads]
      exact (min_le_right _ _).trans_lt (sub_neg.mpr hr)
    exact not_lt_of_ge att.2.2 hneg
  subst i
  have tr := track t ht (by
    intro s hs u i hu
    have heq := Option.some.inj (he.symm.trans hu)
    have htime := congrArg Prod.fst heq
    linarith [hs.2])
  have hx : P.attention ≤ mindActivity (G.state t) word := by
    have hh := att.2.2
    rw [hreads] at hh
    exact sub_nonneg.mp ((le_min_iff.mp hh).2)
  have va : referenceActivity P.activity.ν target 0 early=P.attention-ζ := by
    convert referenceActivity_at_passage P.activity.ν_pos
      (by linarith : (0:ℝ) < P.attention-ζ) (by linarith : P.attention-ζ < target) using 1
    congr 1
    dsimp [passageTime,early]
    congr 2 ; ring
  have et : early ≤ t-a := (referenceActivity_strictMono P.activity.ν_pos htarget).le_iff_le.mp
    (by rw [va]; linarith [(abs_le.mp tr).2])
  refine ⟨t,⟨by linarith,hle⟩,he,?_⟩
  intro s hs
  apply quiet ⟨hs.1,hs.2.le.trans ht.2⟩
  intro u i hu
  have heq := congrArg Prod.fst (Option.some.inj (he.symm.trans hu))
  linarith [hs.2]

/-- An undriven receiver's full-pool target is bounded even while a native
focus is active. Every incoming relation is charged by the recurrent error. -/
theorem undriven_target {N : ℕ} (P : PageReductions.Flat.Parameters N)
    (hres : P.residue=0) (G : PhysicalGlobalData N 1 Unit Unit)
    (hd : G.data=canonicalPresenceData (PageReductions.Flat.mind P).drift)
    (t : ℝ) (i : Fin N) {X K : ℝ}
    (hx : ∀ j, mindActivity (G.state t) j ≤ X)
    (hw : ∀ j k, |mindRelation (G.state t) j k| ≤ K)
    (input : G.input t i=0) :
    G.target i t ≤ max (P.focus/(P.activity.σ+P.focus)-P.activity.g) 0+
      (N+1)*N*K*X/P.activity.σ := by
  classical
  let J := fun j ↦ G.input t j+P.focus*G.pulse t j
  have hJ (j) : 0 ≤ J j := add_nonneg (G.input_nonneg t j)
    (mul_nonneg P.focus_pos.le ((G.pulse_mem t j).elim (fun h ↦ h ▸ le_rfl)
      (fun h ↦ h ▸ zero_le_one)))
  have err := active_target_error P hres (G.state t) (G.input t) (G.pulse t)
    (G.realPath t).property (G.input_nonneg t)
    (fun j ↦ (G.pulse_mem t j).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ h ▸ zero_le_one)) hx hw i
  have hp := pool_pos P.activity.σ J P.activity.σ_pos hJ
  have hfσ : 0 < P.activity.σ+P.focus := add_pos P.activity.σ_pos P.focus_pos
  have base : normalizedTarget P.activity.σ P.activity.g J i ≤
      max (P.focus/(P.activity.σ+P.focus)-P.activity.g) 0 := by
    apply max_le_max_right
    apply sub_le_sub_right
    have hi := G.pulse_mem t i
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
    rcases hi with hi | hi
    · simp only [J,input,hi,mul_zero,add_zero,zero_div]
      exact div_nonneg P.focus_pos.le hfσ.le
    · have hJi : J i=P.focus := by simp [J,input,hi]
      have hs : J i ≤ ∑ j, J j := Finset.single_le_sum (fun j _ ↦ hJ j) (Finset.mem_univ i)
      rw [hJi]
      exact div_le_div_of_nonneg_left P.focus_pos.le hfσ
        (by dsimp [pool]; linarith [hs])
  have he : G.target i t-normalizedTarget P.activity.σ P.activity.g J i ≤
      (N+1)*N*K*X/P.activity.σ := by
    have he := (abs_le.mp err).2
    unfold PhysicalGlobalData.target
    rw [hd]
    change normalizedTarget P.activity.σ P.activity.g _ i-_ ≤ _
    exact he
  linarith

/-- The source's explicit post-word decay time. The strict time inequality
also covers a cap already below the blank equilibrium and the zero endpoint. -/
theorem blank_decay {ν ab X ι ζ s : ℝ} (hν : 0 < ν) (room : ab+ζ < ι)
    (hs : max 0 (Real.log ((X-ab)/(ι-ζ-ab))/ν) < s) :
    referenceActivity ν ab X s+ζ < ι := by
  have hs0 : 0 < s := lt_of_le_of_lt (le_max_left _ _) hs
  have e0 := Real.exp_pos (-ν*s)
  have den : 0 < ι-ζ-ab := by linarith
  by_cases hX : X-ab ≤ 0
  · dsimp [referenceActivity]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hX e0.le]
  have hx : 0 < X-ab := lt_of_not_ge hX
  have hlog : Real.log ((X-ab)/(ι-ζ-ab)) < ν*s := by
    have hh := lt_of_le_of_lt (le_max_right _ _) hs
    simpa only [mul_comm] using (div_lt_iff₀ hν).mp hh
  have he : (X-ab)/(ι-ζ-ab) < Real.exp (ν*s) :=
    (Real.log_lt_iff_lt_exp (div_pos hx den)).mp hlog
  have hp : (X-ab)*Real.exp (-ν*s) < ι-ζ-ab := by
    have hh := (div_lt_iff₀ den).mp he
    have hm := mul_lt_mul_of_pos_right hh e0
    have ee : Real.exp (ν*s)*Real.exp (-ν*s)=1 := by rw [← Real.exp_add]; ring_nf; simp
    calc
      (X-ab)*Real.exp (-ν*s) < (Real.exp (ν*s)*(ι-ζ-ab))*Real.exp (-ν*s) := hm
      _ = (ι-ζ-ab)*(Real.exp (ν*s)*Real.exp (-ν*s)) := by ring
      _ = ι-ζ-ab := by rw [ee,mul_one]
  dsimp [referenceActivity]
  linarith

/-- After an eligible word, the source's refractory inequality puts the
next native release strictly beyond the decay time. The full blank target
bound comes from the preceding coefficient lemma, not from assumed focus. -/
theorem native_blank {N : ℕ} (P : PageReductions.Flat.Parameters N)
    (G : PhysicalGlobalData N 1 Unit Unit)
    (hd : G.data=canonicalPresenceData (PageReductions.Flat.mind P).drift)
    (hreads : G.reads=(PageReductions.Flat.mind P).reads)
    (H : ℝ≥0) (k : ℕ) (word : Fin N) (a d τ X ab δ dT bx : ℝ)
    (ha : 0 ≤ a) (hdur : 0 ≤ d) (hb : 0 ≤ bx) (hT : 0 ≤ dT)
    (hab : 0 ≤ ab) (hδ : 0 ≤ δ) (_hX : 0 ≤ X)
    (hta : a ≤ τ) (hit : ((G.native H true).search k).event=some (τ,word))
    (room : ab+(δ+dT+8*bx) < P.attention)
    (refractory : d+max 0 (Real.log ((X-ab)/(P.attention-(δ+dT+8*bx)-ab))/P.activity.ν) <
      G.pause true)
    (entry : ∀ i, mindActivity (G.state (a+d)) i ≤ X)
    (target : ∀ s ∈ Ioo (a+d) H, ∀ i, G.target i s ≤ ab+dT)
    (noise : ∀ s ∈ Icc (a+d) H, ∀ i,
      |G.driver s.toNNReal (.inr (.inl i))-
       G.driver (a+d).toNNReal (.inr (.inl i))| ≤ 2*bx) :
    ((G.native H true).search (k+1)).event=none ∧
    (∀ m, k < m → ((G.native H true).search m).event=none) ∧
    (∀ t ∈ Icc (τ+G.pause true) H, G.pulse t=0) := by
  have hν : G.data.activity.ν=P.activity.ν := by rw [hd]; rfl
  have neg (t : ℝ) (ht : t ∈ Icc (τ+G.pause true) H) (i : Fin N) :
      mindActivity (G.state t) i < P.attention := by
    have td0 := le_max_left (0:ℝ)
      (Real.log ((X-ab)/(P.attention-(δ+dT+8*bx)-ab))/P.activity.ν)
    have decay := blank_decay (X := X) P.activity.ν_pos room (s := t-(a+d))
      (by linarith [ht.1])
    have hat : a+d ≤ t := by linarith [ht.1]
    have bounds := activity_bounds_open G i (by linarith) hat le_rfl
      (by positivity : 0 ≤ ab+dT) (by positivity) (by positivity : 0 ≤ 2*bx)
      (fun s hs ↦ ⟨le_max_right _ _, target s ⟨hs.1,hs.2.trans_le ht.2⟩ i⟩)
      (fun s hs ↦ noise s ⟨hs.1,hs.2.trans ht.2⟩ i)
    rw [hν] at bounds
    have e0 := (Real.exp_pos (-P.activity.ν*(t-(a+d)))).le
    have e1 : Real.exp (-P.activity.ν*(t-(a+d))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [P.activity.ν_pos])
    have move := mul_le_mul_of_nonneg_right (entry i) e0
    dsimp [referenceActivity] at bounds decay
    nlinarith [mul_nonneg hT (sub_nonneg.mpr e1)]
  have noNext : ((G.native H true).search (k+1)).event=none := by
    apply (native_none_iff _).mpr
    intro t ht i
    have hr := (G.native H true).next_release k τ word hit
    rw [hr] at ht
    rw [hreads]
    exact (min_le_right _ _).trans_lt (sub_neg.mpr (neg t ht i))
  have later (m) (hm : k < m) := native_terminal_after (G.native H true)
    (k+1) m (by omega) noNext
  refine ⟨noNext,later,?_⟩
  intro t ht
  ext i
  rw [physicalGlobal_native_focus_field G H t ⟨by linarith [G.pause_pos true,ht.1],ht.2⟩ i]
  unfold nativeFocusPulse
  apply ite_eq_right
  rintro ⟨m,s,he,hst,hts⟩
  by_cases hm : k < m
  · rw [later m hm] at he; contradiction
  by_cases hmk : m=k
  · subst m
    have heq := congrArg Prod.fst (Option.some.inj (hit.symm.trans he))
    linarith [ht.1]
  have sep := native_event_separated (G.native H true) (by omega : m < k) he hit
  linarith [ht.1]

end
end MindFormal.PageConsequences
