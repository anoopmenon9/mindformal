import MindFormal.Chapters.Ch13.ProspectCurves
import MindFormal.Chapters.Ch13.Utility
import MindFormal.Equations.Scores
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.Prospect
noncomputable section
open Set
open scoped BigOperators

/-- PT1.11's complete residual. All contents outside the outcome bank remain. -/
def routingResidual {N : ℕ} {K : Type*} [Fintype K] (presence read : Fin N → ℝ) (codes : Finset (Fin N))
    (prob : K → ℝ) (standalone : K → Fin N → ℝ) (mass baseline : ℝ) : ℝ :=
  (∑ c ∈ codes, (presence c-mass*∑ j, prob j*standalone j c)*read c) +
    (∑ c ∈ codesᶜ, presence c*read c)-baseline

theorem routing_identity {N : ℕ} {K : Type*} [Fintype K] (presence read : Fin N → ℝ)
    (codes : Finset (Fin N)) (prob V : K → ℝ)
    (standalone : K → Fin N → ℝ) (mass baseline : ℝ)
    (h_standalone : ∀ j, ∑ c ∈ codes, standalone j c*read c=V j) :
    (∑ c, presence c*read c)-baseline-mass*∑ j, prob j*V j =
      routingResidual presence read codes prob standalone mass baseline := by
  classical
  have hbank : (∑ c ∈ codes, (mass*∑ j, prob j*standalone j c)*read c)=
      mass*∑ j, prob j*V j := by
    rw [show (∑ j, prob j*V j)=(∑ j, prob j*∑ c ∈ codes, standalone j c*read c) by
      simp only [h_standalone]]
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro c _
    ring
  unfold routingResidual
  simp only [sub_mul,Finset.sum_sub_distrib]
  rw [hbank]
  have hs := Finset.sum_add_sum_compl codes (fun c ↦ presence c*read c)
  linarith

/-- PT1.11 is a cardinal forecast criterion in both directions, allowing
projected cancellation; it does not assume coordinatewise factorization. -/
theorem full_routing_iff {N n : ℕ} {K T Λ J : Type*} [Fintype K] [Fintype T]
    (I : EquationInstance N n T Λ J) (s : MindState (Fin N) n T Λ)
    (projection : T → Fin n → ℝ) (codes : Finset (Fin N))
    (prob V : K → ℝ) (standalone : K → Fin N → ℝ) (mass baseline : ℝ)
    (h_standalone : ∀ j, ∑ c ∈ codes, standalone j c*
      (∑ a, ∑ b, projection a b*mindValue s c b a)=V j) :
    (projectedForecast I projection s=baseline+mass*∑ j, prob j*V j) ↔
      routingResidual (fun c ↦ I.presence (mindTrace s c))
        (fun c ↦ ∑ a, ∑ b, projection a b*mindValue s c b a)
        codes prob standalone mass baseline=0 := by
  have he := routing_identity (fun c ↦ I.presence (mindTrace s c))
    (fun c ↦ ∑ a, ∑ b, projection a b*mindValue s c b a)
    codes prob V standalone mass baseline h_standalone
  change projectedForecast I projection s-baseline-mass*∑ j, prob j*V j=_ at he
  rw [← he]
  constructor <;> intro h <;> linarith

/-- PT1.12 across an entire finite menu, with one common positive target,
local read and bar. The exact deadline, ties and deferral are retained. -/
theorem finite_prospect_race {N M K : ℕ} (weights : Fin M → Fin N → Fin K → ℝ)
    (V : Fin K → ℝ) (ν target bar offset χ : ℝ) (deadline : Fin M → ℝ)
    (hν : 0 < ν) (hT : 0 < target) (hχ : 0 < χ)
    (hH : ∀ m, 0  ≤  deadline m)
    (hneed : ∀ m i, 0 < bar-(offset+χ*∑ j, weights m i j*V j)) :
    let score := fun m i ↦ ∑ j, weights m i j*V j
    let need := fun m i ↦ bar-(offset+χ*score m i)
    (∀ m i, (∃ t  ≤  deadline m,
      FirstAt (fun _ ↦ referenceActivity ν target 0) (need m) t i) ↔
        need m i  ≤  referenceActivity ν target 0 (deadline m) ∧
        ∀ j, score m j  ≤  score m i ∧ (score m j=score m i → i  ≤  j)) ∧
    (∀ m, (∀ t ∈ Icc 0 (deadline m), ∀ i,
      referenceActivity ν target 0 t<need m i) ↔
        ∀ i, referenceActivity ν target 0 (deadline m)<need m i) ∧
    (∀ m i j, score m j<score m i → need m j<target →
      passageTime ν target 0 (need m i)<passageTime ν target 0 (need m j)) := by
  intro score need
  refine ⟨?_,?_,?_⟩
  · intro m i
    rw [Choice.held_first_iff (fun _ ↦ target) (need m) hν (hH m) (hneed m) i]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro j
    simp only [hT,true_implies,mul_le_mul_iff_left₀ hT,
      mul_right_cancel_iff_of_pos hT]
    have horder : need m i ≤ need m j ↔ score m j ≤ score m i := by
      dsimp [need]; constructor <;> intro hh <;> nlinarith
    have heq : need m i=need m j ↔ score m j=score m i := by
      dsimp [need]; constructor <;> intro hh <;> nlinarith
    rw [horder,heq]
  · intro m
    exact Choice.held_deferral_iff _ _ hν (hH m) (fun _ ↦ hT.le)
  · intro m i j hij hj
    exact Choice.utility_arrival hν hχ hij (hneed m i) hj

/-- The existing native event and score-first predicate describe the same
search, including its deadline. No selection event is assumed. -/
theorem native_score_first_iff {N : ℕ} (f : ℝ → Fin N → ℝ) (bar H : ℝ)
    (S : NativeSearch (fun t i ↦ f t i-bar) f 0 H) (t : ℝ) (i : Fin N) :
    S.event=some (t,i) ↔ t ≤ H ∧ ScoreFirstAt (fun i t ↦ f t i) bar t i := by
  rw [native_event_iff S i]
  constructor
  · rintro ⟨ht,htH,hq,hb,hm,hp⟩
    refine ⟨htH,ht,by linarith,?_,?_,?_⟩
    · intro s hs hst j
      linarith [hb s hs hst j]
    · intro j
      by_cases hj : bar ≤ f t j
      · exact hm j (by linarith)
      · linarith
    · intro j hj
      exact hp j (by linarith) hj
  · rintro ⟨htH,ht,hq,hb,hm,hp⟩
    exact ⟨ht,htH,by linarith,fun s hs hst j ↦ by linarith [hb s hs hst j],
      fun j _ ↦ hm j,fun j _ hj ↦ hp j hj⟩

/-- Cumulative-event increments have nonnegative weights and telescope.
The arguments are ordered cumulative probabilities, not separate events. -/
theorem cumulative_weights (w : ℝ → ℝ) (cum : ℕ → ℝ) (K : ℕ)
    (hw : Monotone w) (hc : Monotone cum) (h0 : w (cum 0)=0) :
    (∀ j<K, 0 ≤ w (cum (j+1))-w (cum j)) ∧
    (∑ j ∈ Finset.range K, (w (cum (j+1))-w (cum j)))=w (cum K) := by
  refine ⟨fun j _ ↦ sub_nonneg.mpr (hw (hc (Nat.le_succ j))),?_⟩
  simpa only [h0,sub_zero] using Finset.sum_range_sub (fun j ↦ w (cum j)) K


/-- Complete finite PT1.10--12 comparison: independently calibrated outcome
banks, zero full routing residual and a separately calibrated local read.
The local read, common-target deadline race, deferral and native search's
first qualification, maximum and priority are all retained. -/
theorem complete_prospect_comparison {N n M K O : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ]
    (I : EquationInstance N n T Λ J) (port : Fin O ↪o Fin N)
    (outcomes : Fin M → Fin O → MindState (Fin N) n T Λ)
    (options : Fin M → MindState (Fin N) n T Λ)
    (projection : T → Fin n → ℝ) (codes : Finset (Fin N))
    (weights : Fin M → Fin O → Fin K → ℝ) (V : Fin K → ℝ)
    (standalone : Fin K → Fin N → ℝ) (mass baseline offset χ target : ℝ)
    (u q : Fin M → Fin N → ℝ) (deadline : Fin M → ℝ)
    (h_standalone : ∀ m i j, ∑ c ∈ codes, standalone j c*
      (∑ a, ∑ b, projection a b*mindValue (outcomes m i) c b a)=V j)
    (h_routing : ∀ m i, routingResidual
      (fun c ↦ I.presence (mindTrace (outcomes m i) c))
      (fun c ↦ ∑ a, ∑ b, projection a b*mindValue (outcomes m i) c b a)
      codes (weights m i) standalone mass baseline=0)
    (h_local : ∀ m i x, 0 ≤ x → physicalReadReal I.reads.output x (mindValue (options m) (port i))=
      x+offset+χ*∑ j, weights m i j*V j)
    (h_target : ∀ m i, normalizedTarget I.activity.σ I.activity.g
      (assembledInputs I.drift (u m) (q m) (options m)) (port i)=target)
    (hT : 0 < target) (hχ : 0 < χ) (hH : ∀ m, 0 ≤ deadline m)
    (hneed : ∀ m i, 0 < I.reads.actionBar-(offset+χ*∑ j, weights m i j*V j)) :
    let score := fun m i ↦ ∑ j, weights m i j*V j
    let need := fun m i ↦ I.reads.actionBar-(offset+χ*score m i)
    let read := fun m t i ↦ referenceActivity I.activity.ν target 0 t+offset+χ*score m i
    (∀ m i, projectedForecast I projection (outcomes m i)=baseline+mass*score m i) ∧
    (∀ m i t, 0 ≤ t → physicalReadReal I.reads.output
      (referenceActivity I.activity.ν
        (normalizedTarget I.activity.σ I.activity.g
          (assembledInputs I.drift (u m) (q m) (options m)) (port i)) 0 t)
      (mindValue (options m) (port i))=read m t i) ∧
    (∀ m i, (∃ t ≤ deadline m,
      FirstAt (fun _ ↦ referenceActivity I.activity.ν target 0) (need m) t i) ↔
        need m i ≤ referenceActivity I.activity.ν target 0 (deadline m) ∧
        ∀ j, score m j ≤ score m i ∧ (score m j=score m i → i ≤ j)) ∧
    (∀ m, (∀ t ∈ Icc 0 (deadline m), ∀ i,
      referenceActivity I.activity.ν target 0 t<need m i) ↔
        ∀ i, referenceActivity I.activity.ν target 0 (deadline m)<need m i) ∧
    (∀ m (S : NativeSearch (fun t i ↦ read m t i-I.reads.actionBar)
        (read m) 0 (deadline m)) i,
      (∃ t, S.event=some (t,i)) ↔
        need m i ≤ referenceActivity I.activity.ν target 0 (deadline m) ∧
        ∀ j, score m j ≤ score m i ∧ (score m j=score m i → i ≤ j)) ∧
    (∀ m (S : NativeSearch (fun t i ↦ read m t i-I.reads.actionBar)
        (read m) 0 (deadline m)),
      S.event=none ↔ ∀ i, referenceActivity I.activity.ν target 0 (deadline m)<need m i) ∧
    (∀ m r, Nonempty (NativeSearch (fun t i ↦ read m t i-I.reads.actionBar)
      (read m) r (deadline m))) ∧
    (∀ m r (S : NativeSearch (fun t i ↦ read m t i-I.reads.actionBar)
        (read m) r (deadline m)) t i,
      S.event=some (t,i) ↔ r ≤ t ∧ t ≤ deadline m ∧ I.reads.actionBar ≤ read m t i ∧
        (∀ s, r ≤ s → s<t → ∀ j, read m s j<I.reads.actionBar) ∧
        (∀ j, I.reads.actionBar ≤ read m t j → read m t j ≤ read m t i) ∧
        (∀ j, I.reads.actionBar ≤ read m t j → read m t j=read m t i → i ≤ j)) := by
  intro score need read
  have hν := I.activity.ν_pos
  have ht := finite_prospect_race weights V I.activity.ν target I.reads.actionBar offset χ
    deadline hν hT hχ hH hneed
  refine ⟨?_,?_,ht.1,ht.2.1,?_,?_,?_,?_⟩
  · intro m i
    exact (full_routing_iff I (outcomes m i) projection codes (weights m i) V standalone
      mass baseline (h_standalone m i)).mpr (h_routing m i)
  · intro m i t ht
    rw [h_target]
    apply h_local
    have he := Real.exp_le_one_iff.mpr (show -I.activity.ν*t ≤ 0 by nlinarith)
    dsimp [referenceActivity]
    nlinarith
  · intro m S i
    have hb (t : ℝ) : S.event=some (t,i) ↔ t ≤ deadline m ∧
        FirstAt (fun _ ↦ referenceActivity I.activity.ν target 0) (need m) t i := by
      rw [native_score_first_iff]
      apply and_congr_right
      intro _
      apply scoreFirstAt_iff_firstAt
      · intro j
        dsimp [read,referenceActivity]
        fun_prop
      · intro j
        have hn := hneed m j
        simpa [read,referenceActivity] using (show offset+χ*score m j<I.reads.actionBar by
          dsimp [score]; linarith)
      · intro j s _
        dsimp [read,need]
        constructor <;> intro h <;> linarith
    rw [show (∃ t, S.event=some (t,i)) ↔
      (∃ t ≤ deadline m,
        FirstAt (fun _ ↦ referenceActivity I.activity.ν target 0) (need m) t i) from
      exists_congr hb]
    exact ht.1 m i
  · intro m S
    rw [native_none_iff]
    have he : (∀ t ∈ Icc 0 (deadline m), ∀ i,
        read m t i-I.reads.actionBar<0) ↔
      (∀ t ∈ Icc 0 (deadline m), ∀ i,
        referenceActivity I.activity.ν target 0 t<need m i) := by
      apply forall_congr'
      intro t
      apply forall_congr'
      intro _
      apply forall_congr'
      intro i
      dsimp [read,need]
      constructor <;> intro h <;> linarith
    exact he.trans (ht.2.1 m)
  · intro m r
    apply native_search_exists
    intro i
    apply Continuous.continuousOn
    dsimp [read,referenceActivity]
    fun_prop
  · intro m r S t i
    simpa only [sub_nonneg,sub_neg] using native_event_iff S i


/-- Cumulative mass of an ordered tail (gains) or head (losses).
The caller orders gain events from best inward and loss events from worst inward. -/
def cumulativeMass (p : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, p j

def rankWeight (w : ℝ → ℝ) (p : ℕ → ℝ) {K : ℕ} (j : Fin K) : ℝ :=
  w (cumulativeMass p (j.val+1))-w (cumulativeMass p j.val)

theorem rank_weight_properties (w : ℝ → ℝ) (p : ℕ → ℝ) (K : ℕ)
    (hp : ∀ j, 0 ≤ p j) (htotal : cumulativeMass p K ≤ 1)
    (hw : MonotoneOn w (Icc 0 1)) (hw0 : w 0=0) :
    (∀ j : Fin K, 0 ≤ rankWeight w p j) ∧
    (∑ j : Fin K, rankWeight w p j)=w (cumulativeMass p K) := by
  have hm : Monotone (cumulativeMass p) := by
    intro i j hij
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
      (fun k _ _ ↦ hp k)
  have hc (k : ℕ) (hk : k ≤ K) : cumulativeMass p k ∈ Icc (0:ℝ) 1 :=
    ⟨Finset.sum_nonneg (fun j _ ↦ hp j), (hm hk).trans htotal⟩
  constructor
  · intro j
    exact sub_nonneg.mpr (hw (hc j.val j.isLt.le) (hc (j.val+1) j.isLt)
      (hm (Nat.le_succ j.val)))
  · unfold rankWeight
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
      w (cumulativeMass p (j+1))-w (cumulativeMass p j))]
    change (∑ j ∈ Finset.range K, (w (cumulativeMass p (j+1))-w (cumulativeMass p j)))=_
    simpa [cumulativeMass,hw0] using
      Finset.sum_range_sub (fun j ↦ w (cumulativeMass p j)) K

/-- PT1.10--11 for both signed outcome families at once. Ordered cumulative
increments, their total masses, and the full forecast-routing criterion are
separate from any acquisition claim. Nothing identifies individual event
weights w(p_j) with these rank weights. -/
theorem cumulative_routing {N n L G : ℕ} {T Λ J : Type*} [Fintype T]
    (I : EquationInstance N n T Λ J) (s : MindState (Fin N) n T Λ)
    (projection : T → Fin n → ℝ) (codes : Finset (Fin N))
    (pLoss pGain : ℕ → ℝ) (wLoss wGain : ℝ → ℝ)
    (hpLoss : ∀ j, 0 ≤ pLoss j) (hpGain : ∀ j, 0 ≤ pGain j)
    (hLoss : cumulativeMass pLoss L ≤ 1) (hGain : cumulativeMass pGain G ≤ 1)
    (hwLoss : MonotoneOn wLoss (Icc 0 1)) (hwGain : MonotoneOn wGain (Icc 0 1))
    (hwLoss0 : wLoss 0=0) (hwGain0 : wGain 0=0)
    (V : Fin L ⊕ Fin G → ℝ) (standalone : (Fin L ⊕ Fin G) → Fin N → ℝ)
    (mass baseline : ℝ)
    (h_standalone : ∀ j, ∑ c ∈ codes, standalone j c*
      (∑ a, ∑ b, projection a b*mindValue s c b a)=V j) :
    let weights := Sum.elim (rankWeight wLoss pLoss) (rankWeight wGain pGain)
    (∀ j, 0 ≤ weights j) ∧
    (∑ j : Fin L, weights (.inl j))=wLoss (cumulativeMass pLoss L) ∧
    (∑ j : Fin G, weights (.inr j))=wGain (cumulativeMass pGain G) ∧
    ((projectedForecast I projection s=baseline+mass*∑ j, weights j*V j) ↔
      routingResidual (fun c ↦ I.presence (mindTrace s c))
        (fun c ↦ ∑ a, ∑ b, projection a b*mindValue s c b a)
        codes weights standalone mass baseline=0) := by
  intro weights
  obtain ⟨hl,htl⟩ := rank_weight_properties wLoss pLoss L hpLoss hLoss hwLoss hwLoss0
  obtain ⟨hg,htg⟩ := rank_weight_properties wGain pGain G hpGain hGain hwGain hwGain0
  exact ⟨fun j ↦ by cases j with | inl j => exact hl j | inr j => exact hg j,
    htl,htg,full_routing_iff I s projection codes weights V standalone mass baseline h_standalone⟩

end
end MindFormal.Prospect
