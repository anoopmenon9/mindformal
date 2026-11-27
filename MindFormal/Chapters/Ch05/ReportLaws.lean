import MindFormal.Chapters.Ch04.LearningWindows
import MindFormal.Chapters.Ch05.ClauseProofs
import MindFormal.Run.ChapterBundles
import MindFormal.Chapters.Ch05.ReadIdentifications
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
Chapter 5's live report laws: a reference label read through per-draw target windows becomes
the native record on the corridor event, so a report probability is within the failure bound
of its reference law; and the reference laws of 05.15 (15.5) and the other one-slot reads,
derived from the entries' own preparation laws. The general forms here are for any case of
noise; the statements in `Chapters/Ch05` apply them at constant noise.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 05.14 (14.5), 05.15, 05.17, 05.18: on the corridor event a target window for the reference
label of draw z at slot k, from its phase p z to its deadline U z, with the slot released inside
it, makes that label the native record of slot k. So the probability that slot k records
`answer z` is within the failure bound of the probability that the reference label is
`answer z`. -/
theorem learningRun_label_law (C : LearningRun Ω N n T Λ J 𝒩) (k : ℕ)
    (label answer : Ω → Fin N) (p U : Ω → ℝ)
    (W : ∀ z ∈ C.good, LearningTargetWindow C z (label z) (p z) (U z))
    (release : ∀ z ∈ C.good, p z ≤ (C.schedule z).release k ∧ (C.schedule z).release k ≤ U z) :
    |C.data.μ.real {z | (C.record k z).2 = .inl (answer z)} -
      C.data.μ.real {z | label z = answer z}| ≤ C.control.failure := by
  have hrec (z : Ω) (hz : z ∈ C.good) : (C.record k z).2 = .inl (label z) :=
    (learningRun_window_at C z hz k (label z) (W z hz).margins (release z hz)).1
  have h := criterion_probability_sandwich C.data.μ C.good {z | label z = answer z}
    {z | label z = answer z} {z | (C.record k z).2 = .inl (answer z)}
    (learningRun_good_spec C).2.2
    (fun z hz ↦ by
      change (C.record k z).2 = .inl (answer z)
      rw [hrec z hz.1, show label z = answer z from hz.2])
    (fun z hz ↦ by
      have h1 : (C.record k z).2 = .inl (answer z) := hz.2
      rw [hrec z hz.1] at h1
      exact Sum.inl_injective h1)
  exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

/-- A finite sum of the probabilities of events, each measurable, is the integral of how many
of them occur. -/
theorem sum_measureReal_eq_integral_card {ι : Type*} [Fintype ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ι → Set Ω) (hA : ∀ j, MeasurableSet (A j)) :
    ∑ j, μ.real (A j) = ∫ z, ((Finset.univ.filter (fun j ↦ z ∈ A j)).card : ℝ) ∂μ := by
  have hcard (z : Ω) : ((Finset.univ.filter (fun j ↦ z ∈ A j)).card : ℝ) =
      ∑ j, (A j).indicator 1 z := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    by_cases h : z ∈ A j <;> simp [h]
  simp_rw [hcard]
  rw [integral_finsetSum Finset.univ (f := fun j z ↦ (A j).indicator (1 : Ω → ℝ) z)
    (fun j _ ↦ (integrable_const (1 : ℝ)).indicator (hA j))]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [integral_indicator_one (hA j)]

/-- 05.15 (15.5): the balanced same/change reference law. Half the trials change one object;
given the trial changes, its location is uniform over the M objects whatever the availability
of each; and every draw has exactly m objects available. Answering "changed" exactly when the
changed object is available, the reference answer is correct with probability 1/2+m/(2M). -/
theorem balanced_change_law (μ : Measure Ω) [IsProbabilityMeasure μ] {M m : ℕ} (hM : 0 < M)
    (change : Set Ω) (loc : Ω → Fin M) (avail : Fin M → Set Ω)
    (hchange : MeasurableSet change) (hloc : ∀ j, MeasurableSet {z | loc z = j})
    (havail : ∀ j, MeasurableSet (avail j))
    (balanced : μ.real change = 1 / 2)
    (uniform : ∀ j, μ.real (change ∩ {z | loc z = j} ∩ avail j) = μ.real (avail j) / (2 * M))
    (count : ∀ z, (Finset.univ.filter (fun j ↦ z ∈ avail j)).card = m) :
    μ.real (changeᶜ ∪ (change ∩ {z | z ∈ avail (loc z)})) = 1 / 2 + (m : ℝ) / (2 * M) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hsplit : change ∩ {z | z ∈ avail (loc z)} = ⋃ j, change ∩ {z | loc z = j} ∩ avail j := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨hc, ha⟩; exact ⟨loc z, ⟨hc, rfl⟩, ha⟩
    · rintro ⟨j, ⟨hc, hj⟩, ha⟩; subst hj; exact ⟨hc, ha⟩
  have hmeas (j : Fin M) : MeasurableSet (change ∩ {z | loc z = j} ∩ avail j) :=
    (hchange.inter (hloc j)).inter (havail j)
  have hdisj : Pairwise (Function.onFun Disjoint
      (fun j : Fin M ↦ change ∩ {z | loc z = j} ∩ avail j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr (fun z hi hj ↦ hij ?_)
    exact hi.1.2.symm.trans hj.1.2
  have hU : μ.real (change ∩ {z | z ∈ avail (loc z)}) = ∑ j, μ.real (avail j) / (2 * M) := by
    rw [hsplit, measureReal_iUnion_fintype hdisj hmeas]
    exact Finset.sum_congr rfl (fun j _ ↦ uniform j)
  have hint : ∑ j, μ.real (avail j) = m := by
    rw [sum_measureReal_eq_integral_card μ avail havail]
    simp [count]
  have hm2 : MeasurableSet (change ∩ {z | z ∈ avail (loc z)}) := by
    rw [hsplit]; exact MeasurableSet.iUnion hmeas
  have hdisj2 : Disjoint changeᶜ (change ∩ {z | z ∈ avail (loc z)}) :=
    Set.disjoint_left.mpr (fun z hc hz ↦ hc hz.1)
  rw [measureReal_union hdisj2 hm2, measureReal_compl hchange, probReal_univ, balanced,
    hU, ← Finset.sum_div, hint]
  ring

/-- For any case of noise. At the constant case this theorem is `result_05_15_clause_4`. -/
theorem result_05_15_clause_4_general (C : NoiseLearning Ω N n T Λ J 𝒩) {M : ℕ} (hM : 0 < M)
    (objects : Fin M → Fin N) (k : ℕ) (same changed : Fin N) (hsc : same ≠ changed)
    (change : Set Ω) (loc : Ω → Fin M) (p U : Ω → ℝ) {test need ρ Δ B xe : ℝ}
    (hchange : MeasurableSet change) (hloc : ∀ j, MeasurableSet {z | loc z = j})
    (havail : ∀ j, MeasurableSet {z | need ≤ C.run.refAct z (objects j) test})
    (balanced : C.run.data.μ.real change = 1 / 2)
    (uniform : ∀ j, C.run.data.μ.real (change ∩ {z | loc z = j} ∩
        {z | need ≤ C.run.refAct z (objects j) test}) =
      C.run.data.μ.real {z | need ≤ C.run.refAct z (objects j) test} / (2 * M))
    (certified : ∀ z, (Finset.univ.filter (fun j ↦ need ≤ C.run.refAct z (objects j) test)).card =
      min M (zeroFloorCount C.experiment.data.data.activity.ν ρ Δ B xe
        (need + C.run.control.error)))
    (changedRoute : ∀ z ∈ C.run.good, z ∈ change →
      need ≤ C.run.refAct z (objects (loc z)) test →
        LearningTargetWindow C.run z changed (p z) (U z))
    (sameRoute : ∀ z ∈ C.run.good, (z ∉ change ∨ C.run.refAct z (objects (loc z)) test < need) →
      LearningTargetWindow C.run z same (p z) (U z))
    (release : ∀ z ∈ C.run.good,
      p z ≤ (C.run.schedule z).release k ∧ (C.run.schedule z).release k ≤ U z) :
    |C.run.data.μ.real {z | (C.run.record k z).2 = .inl (if z ∈ change then changed else same)} -
      (1 / 2 + ((min M (zeroFloorCount C.experiment.data.data.activity.ν ρ Δ B xe
        (need + C.run.control.error)) : ℕ) : ℝ) / (2 * M))| ≤ C.run.control.failure := by
  set avail : Fin M → Set Ω := fun j ↦ {z | need ≤ C.run.refAct z (objects j) test}
  set label : Ω → Fin N := fun z ↦
    if z ∈ change ∧ need ≤ C.run.refAct z (objects (loc z)) test then changed else same
  have W : ∀ z ∈ C.run.good, LearningTargetWindow C.run z (label z) (p z) (U z) := by
    intro z hz
    by_cases h : z ∈ change ∧ need ≤ C.run.refAct z (objects (loc z)) test
    · have hl : label z = changed := ite_eq_left h
      rw [hl]; exact changedRoute z hz h.1 h.2
    · have hl : label z = same := ite_eq_right h
      rw [hl]
      refine sameRoute z hz ?_
      by_cases hc : z ∈ change
      · exact Or.inr (lt_of_not_ge (fun ha ↦ h ⟨hc, ha⟩))
      · exact Or.inl hc
  have hlaw := learningRun_label_law C.run k label
    (fun z ↦ if z ∈ change then changed else same) p U W release
  have hevent : {z | label z = if z ∈ change then changed else same} =
      changeᶜ ∪ (change ∩ {z | z ∈ avail (loc z)}) := by
    ext z
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, label, avail]
    by_cases hc : z ∈ change <;> by_cases ha : need ≤ C.run.refAct z (objects (loc z)) test <;>
      simp [hc, ha, hsc]
  have hcount : ∀ z, (Finset.univ.filter (fun j ↦ z ∈ avail j)).card =
      min M (zeroFloorCount C.experiment.data.data.activity.ν ρ Δ B xe
        (need + C.run.control.error)) := certified
  have href := balanced_change_law C.run.data.μ hM change loc avail hchange hloc havail balanced
    uniform hcount
  rw [hevent, href] at hlaw
  exact hlaw

/-- For any case of noise. At the constant case this theorem is `result_05_17_clause_4`. -/
theorem result_05_17_clause_4_general (C : NoiseLearning Ω N n T Λ J 𝒩) (w o : Fin N) (k : ℕ)
    {L j : ℕ} (hj : 1 ≤ j ∧ j ≤ L) {sp Te D h tw need b ra rb : ℝ} (hsp : 0 ≤ sp) (hTe : 0 ≤ Te)
    (hD : 0 ≤ D) (hh : 0 ≤ h) (hH : ((L : ℝ) - 1) * sp + Te + D + h ≤ C.horizon)
    (durable : Set Ω) (durableLaw : C.run.data.μ.real durable = b)
    (hstart : ∀ z ∈ C.run.good, (C.reference z).start.val (.inr (.inl w)) = 0)
    (hencode : ∀ z ∈ C.run.good, ∀ s ∈ Ioc (((j : ℝ) - 1) * sp) (((j : ℝ) - 1) * sp + Te),
      (C.reference z).target w s = tw)
    (hbefore : ∀ z ∈ C.run.good, ∀ s ∈ Ioc 0 (((j : ℝ) - 1) * sp),
      (1 - C.experiment.data.data.activity.g) * assembledInputs
        C.experiment.data.toPhysicalNoiseData.data ((C.reference z).input s)
        ((C.reference z).mode s) ((C.reference z).path.IccExtend C.horizon.coe_nonneg s) w ≤
      C.experiment.data.data.activity.g * (C.experiment.data.data.activity.σ +
        ∑ l ∈ Finset.univ.erase w, assembledInputs C.experiment.data.toPhysicalNoiseData.data
          ((C.reference z).input s) ((C.reference z).mode s)
          ((C.reference z).path.IccExtend C.horizon.coe_nonneg s) l))
    (hafter : ∀ z ∈ C.run.good, ∀ s ∈ Ioc (((j : ℝ) - 1) * sp + Te)
        (((L : ℝ) - 1) * sp + Te + D + h),
      (1 - C.experiment.data.data.activity.g) * assembledInputs
        C.experiment.data.toPhysicalNoiseData.data ((C.reference z).input s)
        ((C.reference z).mode s) ((C.reference z).path.IccExtend C.horizon.coe_nonneg s) w ≤
      C.experiment.data.data.activity.g * (C.experiment.data.data.activity.σ +
        ∑ l ∈ Finset.univ.erase w, assembledInputs C.experiment.data.toPhysicalNoiseData.data
          ((C.reference z).input s) ((C.reference z).mode s)
          ((C.reference z).path.IccExtend C.horizon.coe_nonneg s) l))
    (p U : Ω → ℝ)
    (recallRoute : ∀ z ∈ C.run.good, (z ∈ durable ∨
        need ≤ C.run.refAct z w (((L : ℝ) - 1) * sp + Te + D + h)) →
      LearningTargetWindow C.run z o (p z) (U z))
    (release : ∀ z ∈ C.run.good, (z ∈ durable ∨
        need ≤ C.run.refAct z w (((L : ℝ) - 1) * sp + Te + D + h)) →
      ra ≤ p z ∧ p z ≤ (C.run.schedule z).release k ∧ (C.run.schedule z).release k ≤ U z ∧
        U z ≤ rb)
    (noRecall : ∀ z ∈ C.run.good, z ∉ durable →
      C.run.refAct z w (((L : ℝ) - 1) * sp + Te + D + h) < need →
        LearningExclusion C.run z o ra rb) :
    |C.run.data.μ.real {z | ∃ k', z ∈ C.run.act k' o ra rb} -
      (b + (1 - b) * (if need ≤ tw * (1 - Real.exp (-C.experiment.data.data.activity.ν * Te)) *
        Real.exp (-C.experiment.data.data.activity.ν * (((L : ℝ) - j) * sp + D + h))
        then 1 else 0))| ≤ C.run.control.failure := by
  set τ : ℝ := ((L : ℝ) - 1) * sp + Te + D + h with hτ
  set A : ℝ := tw * (1 - Real.exp (-C.experiment.data.data.activity.ν * Te)) *
    Real.exp (-C.experiment.data.data.activity.ν * (((L : ℝ) - j) * sp + D + h)) with hA
  set ref : Set Ω := durable ∪ {_z | need ≤ A} with href
  have hclosed (z : Ω) (hz : z ∈ C.run.good) : C.run.refAct z w τ = A :=
    (result_05_17_clause_2_general C z w hj hsp hTe hD hh hH (hstart z hz) (hencode z hz)
      (hbefore z hz) (hafter z hz) (cutoff := need)).1
  have hlo : C.run.good ∩ ref ⊆ {z | ∃ k', z ∈ C.run.act k' o ra rb} := by
    rintro z ⟨hz, hr⟩
    have hor : z ∈ durable ∨ need ≤ C.run.refAct z w τ := by
      rcases hr with hd | ha
      · exact Or.inl hd
      · exact Or.inr (by rw [hclosed z hz]; exact ha)
    obtain ⟨hra, hp, hU, hrb⟩ := release z hz hor
    have hact := learningRun_window_at C.run z hz k o (recallRoute z hz hor).margins ⟨hp, hU⟩
    exact ⟨k, hact.1, hra.trans hact.2.1, hact.2.2.trans hrb⟩
  have hhi : C.run.good ∩ {z | ∃ k', z ∈ C.run.act k' o ra rb} ⊆ ref := by
    rintro z ⟨hz, k', hk'⟩
    by_contra hn
    have hnd : z ∉ durable := fun hd ↦ hn (Or.inl hd)
    have hna : C.run.refAct z w τ < need := by
      rw [hclosed z hz]
      exact lt_of_not_ge (fun ha ↦ hn (Or.inr ha))
    have E := noRecall z hz hnd hna
    have hb : rb ≤ C.run.horizon := E.within
    exact learningRun_no_act C.run hz o E.lower_nonneg hb E.below k' hk'
  have hs := criterion_probability_sandwich C.run.data.μ C.run.good ref ref _
    (learningRun_good_spec C.run).2.2 hlo hhi
  have hrefp : C.run.data.μ.real ref =
      b + (1 - b) * (if need ≤ A then 1 else 0) := by
    by_cases ha : need ≤ A
    · have : ref = univ := by
        rw [href]; ext z; simp [ha]
      rw [this, probReal_univ, ite_eq_left ha]; ring
    · have : ref = durable := by
        rw [href]; ext z; simp [ha]
      rw [this, durableLaw, ite_eq_right ha]; ring
  rw [hrefp] at hs
  exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- 05.25 (1): the actual transformed inputs ψ(I_j) of the constructed run G at time t: its world
input, native focus pulse, learned links, values and traces. -/
def actualInputsOf (G : PhysicalGlobalData N n T Λ) (t : ℝ) : Fin N → ℝ :=
  assembledInputs G.data (G.input t) (G.pulse t) (G.state t)

/-- 05.25 (2): the actual loss rate λ_t=M[(1-β)c_b x_b+βx_a] of the link (a,b) on the run G. -/
def actualLoss (G : PhysicalGlobalData N n T Λ) (a b : Fin N) (s : ℝ) : ℝ :=
  writerLoss G.data.β (actualGain G s) (actualPresence G b s) (mindActivity (G.state s) b)
    (mindActivity (G.state s) a)

/-- 05.25 (2): the actual forcing F_t=Mc_b[(1-β)(e_a-S_a)+βx_a] of the link (a,b) on the run G,
S_a the prediction from every other sender. -/
def actualForcing (G : PhysicalGlobalData N n T Λ) (a b : Fin N) (s : ℝ) : ℝ :=
  writerForcing G.data.β (actualGain G s) (actualPresence G b s)
    (G.data.drive (G.input s a) (G.pulse s a) (mindValue (G.state s) a))
    (∑ l ∈ Finset.univ.erase b, mindRelation (G.state s) a l * mindActivity (G.state s) l)
    (mindActivity (G.state s) a)

/-- 05.25 (5): the link's weighted innovation N_t=e^{-A_t}∫_0^te^{A_s}dξ_ab(s) on the run G, A the
accumulated actual loss and ξ_ab the link's own innovation (ξ_ab(0)=0); the integral is its
integration-by-parts value, pathwise for constant amplitudes. -/
def linkInnovation (G : PhysicalGlobalData N n T Λ) (a b : Fin N) (t : ℝ) : ℝ :=
  Real.exp (-∫ u in (0:ℝ)..t, actualLoss G a b u) *
    (Real.exp (∫ u in (0:ℝ)..t, actualLoss G a b u) * G.driver t.toNNReal (.inl (a, b)) -
      ∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, actualLoss G a b u) * actualLoss G a b s *
        G.driver s.toNNReal (.inl (a, b)))

/-- 05.25 (1): the complete-pool cutoff χ=(JL/R-U)/Y of receiver a, from the single-item
inputs and the jointly held inputs: J=ψ(I_a⁰), R=σ+Σ_{j≠a}ψ(I_j⁰), U=ψ(I_a⁺)-J-Yℓ (every other
change of a's input beyond the link's contribution Yℓ) and L=Σ_{j≠a}(ψ(I_j⁺)-ψ(I_j⁰)) (every
other pool change). -/
def coholdCutoff (σ : ℝ) (single joint : Fin N → ℝ) (a : Fin N) (Y ℓ : ℝ) : ℝ :=
  (single a * (∑ j ∈ Finset.univ.erase a, (joint j - single j)) /
      (σ + ∑ j ∈ Finset.univ.erase a, single j) - (joint a - single a - Y * ℓ)) / Y

/-- 05.25 (1): with a positive floor, nonnegative inputs, a positive second-item activity Y and
both targets positive, a link above the complete cutoff gives the jointly held receiver the
strictly larger clipped normalized target. -/
theorem cohold_target_benefit {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g) (single joint : Fin N → ℝ)
    (hs : ∀ j, 0 ≤ single j) (hj : ∀ j, 0 ≤ joint j) (a : Fin N) {Y ℓ : ℝ} (hY : 0 < Y)
    (hpos0 : 0 < single a / pool σ single - g) (hpos : 0 < joint a / pool σ joint - g)
    (hcut : coholdCutoff σ single joint a Y ℓ < ℓ) :
    normalizedTarget σ g single a < normalizedTarget σ g joint a := by
  set Jv := single a
  set R := σ + ∑ j ∈ Finset.univ.erase a, single j
  set U := joint a - single a - Y * ℓ
  set Lo := ∑ j ∈ Finset.univ.erase a, (joint j - single j)
  have hsplit (f : Fin N → ℝ) : pool σ f = σ + f a + ∑ j ∈ Finset.univ.erase a, f j := by
    unfold pool
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    ring
  have hp0 : pool σ single = Jv + R := by rw [hsplit]; ring
  have hp1 : pool σ joint = Jv + R + Y * ℓ + U + Lo := by
    rw [hsplit]
    simp only [Lo, Finset.sum_sub_distrib, U, R, Jv]
    ring
  have hR : 0 < R := add_pos_of_pos_of_nonneg hσ (Finset.sum_nonneg fun j _ ↦ hs j)
  have hP0 : 0 < pool σ single := pool_pos σ single hσ hs
  have hP1 : 0 < pool σ joint := pool_pos σ joint hσ hj
  have hJ : 0 < Jv := by
    have h1 : g < Jv / pool σ single := by linarith
    have h2 := (lt_div_iff₀ hP0).mp h1
    nlinarith
  have hpool : 0 < Jv + R + Y * ℓ + U + Lo := hp1 ▸ hP1
  have hlt := (reinstatement_threshold hJ hR hY hpool).mpr hcut
  have hja : joint a = Jv + Y * ℓ + U := by simp only [U, Jv]; ring
  unfold normalizedTarget
  rw [max_eq_left hpos.le, max_eq_left hpos0.le, hp0, hp1, hja]
  linarith

/-- For any case of noise. At the constant case this theorem is `result_05_25_clause_4`. -/
theorem result_05_25_clause_4_general (joint single : NoiseExperiment Ω N n T Λ J 𝒩) (a b : Fin N)
    {t lam F c ε : ℝ} (ht : 0 ≤ t) (hlam : 0 < lam)
    (sameFloor : single.data.data.activity.σ = joint.data.data.activity.σ)
    (sameGate : single.data.data.activity.g = joint.data.data.activity.g)
    (hcε : 0 < c + ε) (hK : c + ε < F / lam)
    (duration : passageTime lam (F / lam) 0 (c + ε) < t) (z : Ω)
    (zeroRow : 0 ≤ mindRelation ((joint.data.toPhysicalNoiseData.globalData z).state 0) a b)
    (lossBound : ∀ s ∈ Icc 0 t,
      actualLoss (joint.data.toPhysicalNoiseData.globalData z) a b s ≤ lam)
    (forcingBound : ∀ s ∈ Icc 0 t,
      F ≤ actualForcing (joint.data.toPhysicalNoiseData.globalData z) a b s)
    (innovation : -ε ≤ linkInnovation (joint.data.toPhysicalNoiseData.globalData z) a b t)
    (coholding : 0 < mindActivity ((joint.data.toPhysicalNoiseData.globalData z).state t) b)
    (cutoff : coholdCutoff joint.data.data.activity.σ
      (actualInputsOf (single.data.toPhysicalNoiseData.globalData z) t)
      (actualInputsOf (joint.data.toPhysicalNoiseData.globalData z) t) a
      (mindActivity ((joint.data.toPhysicalNoiseData.globalData z).state t) b)
      (mindRelation ((joint.data.toPhysicalNoiseData.globalData z).state t) a b) ≤ c)
    (positiveTargets :
      0 < actualInputsOf (single.data.toPhysicalNoiseData.globalData z) t a /
        pool joint.data.data.activity.σ
          (actualInputsOf (single.data.toPhysicalNoiseData.globalData z) t) -
          joint.data.data.activity.g ∧
      0 < actualInputsOf (joint.data.toPhysicalNoiseData.globalData z) t a /
        pool joint.data.data.activity.σ
          (actualInputsOf (joint.data.toPhysicalNoiseData.globalData z) t) -
          joint.data.data.activity.g) :
    F / lam * (1 - Real.exp (-lam * t)) - ε ≤
        mindRelation ((joint.data.toPhysicalNoiseData.globalData z).state t) a b ∧
      normalizedTarget single.data.data.activity.σ single.data.data.activity.g
          (actualInputsOf (single.data.toPhysicalNoiseData.globalData z) t) a <
        normalizedTarget joint.data.data.activity.σ joint.data.data.activity.g
          (actualInputsOf (joint.data.toPhysicalNoiseData.globalData z) t) a := by
  set G := joint.data.toPhysicalNoiseData.globalData z with hG
  set G0 := single.data.toPhysicalNoiseData.globalData z with hG0
  have hK0 : 0 < F / lam := hcε.trans hK
  have hF : 0 ≤ F := by
    have := mul_pos hK0 hlam
    rw [div_mul_cancel₀ _ hlam.ne'] at this
    exact this.le
  -- the duration: K(1-e^{-λt}) exceeds c+ε
  have hc := (referenceActivity_strictMono hlam hK0) duration
  rw [referenceActivity_at_passage hlam hcε hK] at hc
  simp only [referenceActivity, zero_sub] at hc
  -- (5): the link is its loss-weighted forcing plus its weighted innovation
  have hrep : mindRelation (G.state t) a b =
      Real.exp (-∫ u in (0:ℝ)..t, actualLoss G a b u) * (mindRelation (G.state 0) a b +
        ∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, actualLoss G a b u) * actualForcing G a b s) +
      linkInnovation G a b t := by
    have hid := result_05_26_clause_2_hw2_actual_general joint z a b ht
    dsimp only at hid
    rw [hid]
    unfold linkInnovation actualLoss actualForcing
    ring
  obtain ⟨hμ, hFi⟩ := actual_writer_integrable joint z a b ht
  have hv := (variation_bounds (w0 := mindRelation (G.state 0) a b) (f := F) ht hlam
    (actualLoss G a b) (actualForcing G a b) hμ hFi).1 lossBound forcingBound hF zeroRow
  have hmul : 0 ≤ mindRelation (G.state 0) a b * Real.exp (-lam * t) :=
    mul_nonneg zeroRow (Real.exp_pos _).le
  have henv : F / lam * (1 - Real.exp (-lam * t)) - ε ≤ mindRelation (G.state t) a b := by
    rw [hrep]
    linarith
  refine ⟨henv, ?_⟩
  -- (1): a link above the complete cutoff gives the strict target benefit
  have hl : c < mindRelation (G.state t) a b := by nlinarith
  rw [sameFloor, sameGate]
  exact cohold_target_benefit joint.data.data.activity.σ_pos joint.data.data.activity.g_pos _ _
    (fun j ↦ G0.data.transform.nonneg _) (fun j ↦ G.data.transform.nonneg _) a coholding
    positiveTargets.1 positiveTargets.2 (cutoff.trans_lt hl)

/-- 05.14: the event that native slot k records a measurable prepared answer is measurable. -/
theorem learningRun_answer_measurable (C : LearningRun Ω N n T Λ J 𝒩) (k : ℕ)
    (answer : Ω → Fin N) (h : Measurable answer) :
    MeasurableSet {z | (C.record k z).2 = .inl (answer z)} := by
  have he : {z | (C.record k z).2 = .inl (answer z)} =
      ⋃ i, {z | answer z = i} ∩ C.record k ⁻¹' (univ ×ˢ (Sum.inl '' {i})) := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_prod, mem_univ,
      true_and, image_singleton, mem_singleton_iff]
    constructor
    · intro hz; exact ⟨answer z, rfl, hz⟩
    · rintro ⟨i, hi, hz⟩; rw [hz, hi]
  rw [he]
  exact MeasurableSet.iUnion fun i ↦ (h (measurableSet_singleton i)).inter
    (learningRun_record_measurable C k
      (MeasurableSet.univ.prod (MeasurableSet.inl_image (measurableSet_singleton i))))

/-- 05.14, 05.16: per-slot target windows for the reference labels of m report slots, each slot
released in its window, make the expected number of slots recording their prepared answers
within m times the failure bound of the sum of the reference probabilities. -/
theorem learningRun_count_mean (C : LearningRun Ω N n T Λ J 𝒩) {m : ℕ} (slot : Fin m → ℕ)
    (truth lab : Ω → Fin m → Fin N) (p U : Ω → Fin m → ℝ)
    (htruth : ∀ q, Measurable (fun z ↦ truth z q))
    (W : ∀ z ∈ C.good, ∀ q, LearningTargetWindow C z (lab z q) (p z q) (U z q))
    (release : ∀ z ∈ C.good, ∀ q,
      p z q ≤ (C.schedule z).release (slot q) ∧ (C.schedule z).release (slot q) ≤ U z q) :
    |(∫ z, correctCount (truth z) (fun q ↦ (C.record (slot q) z).2) ∂C.data.μ) -
      ∑ q, C.data.μ.real {z | lab z q = truth z q}| ≤ m * C.control.failure := by
  set A : Fin m → Set Ω := fun q ↦ {z | (C.record (slot q) z).2 = .inl (truth z q)}
  have hA : ∀ q, MeasurableSet (A q) := fun q ↦
    learningRun_answer_measurable C (slot q) (fun z ↦ truth z q) (htruth q)
  have hint : (∫ z, correctCount (truth z) (fun q ↦ (C.record (slot q) z).2) ∂C.data.μ) =
      ∑ q, C.data.μ.real (A q) := by
    rw [sum_measureReal_eq_integral_card C.data.μ A hA]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [correctCount, A, mem_ofPred_eq]
    rw [Finset.sum_boole]
  rw [hint, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hq (q : Fin m) : |C.data.μ.real (A q) - C.data.μ.real {z | lab z q = truth z q}| ≤
      C.control.failure :=
    learningRun_label_law C (slot q) (fun z ↦ lab z q) (fun z ↦ truth z q) (fun z ↦ p z q)
      (fun z ↦ U z q) (fun z hz ↦ W z hz q) (fun z hz ↦ release z hz q)
  calc ∑ q, |C.data.μ.real (A q) - C.data.μ.real {z | lab z q = truth z q}|
      ≤ ∑ _q : Fin m, C.control.failure := Finset.sum_le_sum fun q _ ↦ hq q
    _ = m * C.control.failure := by simp

/-- A measurable event is the sum of its parts on the fibers of a finite measurable
classification. -/
theorem measureReal_eq_sum_fibers {κ : Type*} [Fintype κ] (μ : Measure Ω) [IsFiniteMeasure μ]
    (cfg : Ω → κ) (hcfg : ∀ c, MeasurableSet {z | cfg z = c}) (X : Set Ω)
    (hX : MeasurableSet X) : μ.real X = ∑ c, μ.real ({z | cfg z = c} ∩ X) := by
  have hU : X = ⋃ c, {z | cfg z = c} ∩ X := by
    ext z; simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨cfg z, rfl, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  conv_lhs => rw [hU]
  refine measureReal_iUnion_fintype ?_ (fun c ↦ (hcfg c).inter hX)
  intro c c' hcc'
  refine Set.disjoint_left.mpr fun z h h' ↦ hcc' ?_
  exact h.1.symm.trans h'.1

/-- 05.14 (14.6): for j<r, the j-th row selection is among the timely ones exactly when the
fading reference activity x0·exp(-ν(d+ℓ+jΔ)) is still at least the cutoff, for ν>0, Δ≥0 and
x0>0. -/
theorem timely_iff {r j : ℕ} (hj : j < r) {x0 a ν d ℓ Δ : ℝ} (hx0 : 0 < x0) (hν : 0 < ν)
    (hΔ : 0 ≤ Δ) :
    j < timelySelections r x0 a ν d ℓ Δ ↔ a ≤ x0 * Real.exp (-ν * (d + ℓ + (j : ℝ) * Δ)) := by
  unfold timelySelections
  set P : ℕ → Prop := fun i ↦ a ≤ x0 * Real.exp (-ν * (d + ℓ + (i : ℝ) * Δ)) with hPdef
  have hanti (i i' : ℕ) (hii : i ≤ i') (h : P i') : P i := by
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hx0.le)
    have h0 : (i : ℝ) ≤ i' := by exact_mod_cast hii
    have h1 : (i : ℝ) * Δ ≤ i' * Δ := mul_le_mul_of_nonneg_right h0 hΔ
    have h2 := mul_le_mul_of_nonneg_left h1 hν.le
    linarith
  constructor
  · intro hlt
    by_contra hn
    have hsub : (Finset.range r).filter
        (fun i : ℕ ↦ a ≤ x0 * Real.exp (-ν * (d + ℓ + (i : ℝ) * Δ))) ⊆ Finset.range j := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      by_contra hij
      exact hn (hanti j i (not_lt.mp hij) hi.2)
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega
  · intro hP
    have hsub : Finset.range (j + 1) ⊆ (Finset.range r).filter
        (fun i : ℕ ↦ a ≤ x0 * Real.exp (-ν * (d + ℓ + (i : ℝ) * Δ))) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      exact ⟨by omega, hanti i j (by omega) hP⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega

/-- 05.14 (14.6): position q of the cued row is available under protected set S0, cue row ρ0 and
selection order σ0 when it is protected, or among the first J selections. -/
def rowAvail {R r : ℕ} (J : ℕ) (c : Finset (Fin R × Fin r) × Fin R × Equiv.Perm (Fin r))
    (q : Fin r) : Prop :=
  (c.2.1, q) ∈ c.1 ∨ ((c.2.2.symm q : ℕ) < J)

/-- 05.14 (14.6): counting the available positions of the cued row position by position gives
`rowAvailable`: the protected ones plus the first J selected outside the protected set. -/
theorem rowAvail_count {R r : ℕ} (J : ℕ) (c : Finset (Fin R × Fin r) × Fin R × Equiv.Perm (Fin r))
    (c0 : ℝ) :
    ∑ q, (if rowAvail J c q then (1 : ℝ) else c0) =
      rowAvailable c.1 J c.2.1 c.2.2 + c0 * ((r : ℝ) - rowAvailable c.1 J c.2.1 c.2.2) := by
  have h1 : ∑ q, (if rowAvail J c q then (1 : ℝ) else 0) = rowAvailable c.1 J c.2.1 c.2.2 := by
    unfold rowAvailable rowAvail
    have hre : ∑ j : Fin r, (if j.val < J ∧ (c.2.1, c.2.2 j) ∉ c.1 then (1 : ℝ) else 0) =
        ∑ q : Fin r, (if (c.2.2.symm q : ℕ) < J ∧ (c.2.1, q) ∉ c.1 then (1 : ℝ) else 0) := by
      refine Fintype.sum_equiv c.2.2 _ _ (fun j ↦ ?_)
      simp
    rw [hre, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hS : (c.2.1, q) ∈ c.1 <;> by_cases hJ : (c.2.2.symm q : ℕ) < J <;> simp [hS, hJ]
  have h2 : ∑ q, (if rowAvail J c q then (1 : ℝ) else c0) =
      ∑ q, (if rowAvail J c q then (1 : ℝ) else 0) +
        c0 * ((r : ℝ) - ∑ q, (if rowAvail J c q then (1 : ℝ) else 0)) := by
    have h3 : ∑ q : Fin r, (if rowAvail J c q then (1 : ℝ) else c0) =
        ∑ q : Fin r, ((if rowAvail J c q then (1 : ℝ) else 0) +
          c0 * (1 - if rowAvail J c q then (1 : ℝ) else 0)) :=
      Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring
    rw [h3, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp
  rw [h2, h1]

/-- An event read off a finite measurable classification is measurable. -/
theorem fiber_pred_measurable {κ : Type*} [Finite κ] (cfg : Ω → κ)
    (hcfg : ∀ c, MeasurableSet {z | cfg z = c}) (P : κ → Prop) :
    MeasurableSet {z | P (cfg z)} := by
  have : {z | P (cfg z)} = ⋃ c, {z | cfg z = c} ∩ {_z | P c} := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun h ↦ ⟨cfg z, rfl, h⟩, fun ⟨c, hc, h⟩ ↦ by rw [hc]; exact h⟩
  rw [this]
  exact MeasurableSet.iUnion fun c ↦ (hcfg c).inter (MeasurableSet.const _)

/-- The probability of an event read off a finite measurable classification is the sum of the
masses of the classes where it holds. -/
theorem sum_fibers_indicator {κ : Type*} [Fintype κ] (μ : Measure Ω) [IsFiniteMeasure μ]
    (cfg : Ω → κ) (hcfg : ∀ c, MeasurableSet {z | cfg z = c}) (P : κ → Prop) [DecidablePred P] :
    ∑ c, μ.real {z | cfg z = c} * (if P c then (1 : ℝ) else 0) = μ.real {z | P (cfg z)} := by
  rw [measureReal_eq_sum_fibers μ cfg hcfg _ (fiber_pred_measurable cfg hcfg P)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : P c
  · rw [ite_eq_left hc, mul_one]
    congr 1
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h, by rw [h]; exact hc⟩, fun h ↦ h.1⟩
  · rw [ite_eq_right hc, mul_zero]
    have : {z | cfg z = c} ∩ {z | P (cfg z)} = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun h1 h2 ↦ hc (by rw [← h1]; exact h2)
    rw [this]
    simp

/-- 05.14 (14.6): the reference row law. The protected set S has k elements on every draw; the
randomized cue row is uniform and independent of S; the row order is exchangeable relative to S:
the protected pattern along the cued row's selection order, j ↦ [the j-th selected position is
protected], has a law unchanged by any permutation of the serial places (a uniform order with any
S, or a fixed order with exchangeable protected positions); at every unavailable position the
matched guess is correct with probability c0 given the configuration. Then R times the expected
number of correct reference labels, available positions correct and the rest guessed, is
N c0+(1-c0)[k+(N-k)J/r] with N=Rr. -/
theorem row_reference_law (μ : Measure Ω) [IsProbabilityMeasure μ] {R r k : ℕ} (hR : 0 < R)
    (hr : 0 < r) (J : ℕ) (hJ : J ≤ r) (S : Ω → Finset (Fin R × Fin r)) (ρ : Ω → Fin R)
    (σ : Ω → Equiv.Perm (Fin r)) (truth guess : Ω → Fin r → Fin N) {c0 : ℝ}
    (hcard : ∀ z, (S z).card = k)
    (hcfg : ∀ c, MeasurableSet {z | (S z, ρ z, σ z) = c})
    (hguess : ∀ q, MeasurableSet {z | guess z q = truth z q})
    (cue : ∀ S0 ρ0, μ.real {z | S z = S0 ∧ ρ z = ρ0} = μ.real {z | S z = S0} / R)
    (exchangeable : ∀ (π : Equiv.Perm (Fin r)) (B : Set (Fin r → Bool)),
      μ.real {z | (fun j ↦ decide ((ρ z, σ z (π j)) ∈ S z)) ∈ B} =
        μ.real {z | (fun j ↦ decide ((ρ z, σ z j) ∈ S z)) ∈ B})
    (matched : ∀ c q, ¬ rowAvail J c q →
      μ.real ({z | (S z, ρ z, σ z) = c} ∩ {z | guess z q = truth z q}) =
        c0 * μ.real {z | (S z, ρ z, σ z) = c}) :
    (R : ℝ) * ∑ q, μ.real {z | (if rowAvail J (S z, ρ z, σ z) q then truth z q else guess z q) =
      truth z q} =
      ((R : ℝ) * r) * c0 + (1 - c0) * (k + ((R : ℝ) * r - k) * (J : ℝ) / r) := by
  classical
  set cfg : Ω → Finset (Fin R × Fin r) × Fin R × Equiv.Perm (Fin r) := fun z ↦ (S z, ρ z, σ z)
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  -- each labelled event, fiber by fiber
  have hX (q : Fin r) : MeasurableSet
      {z | (if rowAvail J (cfg z) q then truth z q else guess z q) = truth z q} := by
    have he : {z | (if rowAvail J (cfg z) q then truth z q else guess z q) = truth z q} =
        ⋃ c, {z | cfg z = c} ∩ (if rowAvail J c q then univ else {z | guess z q = truth z q}) := by
      ext z
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      constructor
      · intro h
        refine ⟨cfg z, rfl, ?_⟩
        by_cases ha : rowAvail J (cfg z) q
        · simp [ha]
        · simp only [ha, ite_false] at h ⊢; exact h
      · rintro ⟨c, hc, h⟩
        rw [hc]
        by_cases ha : rowAvail J c q
        · simp [ha]
        · simp only [ha, ite_false] at h ⊢; exact h
    rw [he]
    refine MeasurableSet.iUnion fun c ↦ (hcfg c).inter ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact hguess q
  have hfib (q : Fin r) :
      μ.real {z | (if rowAvail J (cfg z) q then truth z q else guess z q) = truth z q} =
        ∑ c, μ.real {z | cfg z = c} * (if rowAvail J c q then (1 : ℝ) else c0) := by
    rw [measureReal_eq_sum_fibers μ cfg hcfg _ (hX q)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases ha : rowAvail J c q
    · have : {z | cfg z = c} ∩
          {z | (if rowAvail J (cfg z) q then truth z q else guess z q) = truth z q} =
          {z | cfg z = c} := by
        ext z
        simp only [mem_inter_iff, mem_ofPred_eq]
        constructor
        · exact fun h ↦ h.1
        · intro h; refine ⟨h, ?_⟩; rw [h]; simp [ha]
      rw [this]; simp [ha]
    · have : {z | cfg z = c} ∩
          {z | (if rowAvail J (cfg z) q then truth z q else guess z q) = truth z q} =
          {z | cfg z = c} ∩ {z | guess z q = truth z q} := by
        ext z
        simp only [mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2⟩; rw [h1] at h2; simp only [ha, ite_false] at h2; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [h1]; simp only [ha, ite_false]; exact h2
      rw [this]
      change μ.real ({z | (S z, ρ z, σ z) = c} ∩ {z | guess z q = truth z q}) =
        μ.real {z | (S z, ρ z, σ z) = c} * _
      rw [matched c q ha, ite_eq_right ha, mul_comm]
  -- the configuration sum
  have hsum : (R : ℝ) * ∑ q, μ.real
      {z | (if rowAvail J (cfg z) q then truth z q else guess z q) = truth z q} =
      ∑ c, μ.real {z | cfg z = c} * rowReferenceScore c.1 J c0 c.2.1 c.2.2 := by
    simp_rw [hfib]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.mul_sum, rowAvail_count J c c0]
    unfold rowReferenceScore
    ring
  change (R : ℝ) * ∑ q, μ.real
    {z | (if rowAvail J (cfg z) q then truth z q else guess z q) = truth z q} = _
  rw [hsum]
  -- the masses of the protected sets
  have hS : ∀ S0, MeasurableSet {z | S z = S0} := fun S0 ↦
    fiber_pred_measurable cfg hcfg (fun c ↦ c.1 = S0)
  have htot : ∑ S0, μ.real {z | S z = S0} = 1 := by
    have := measureReal_eq_sum_fibers μ S hS univ MeasurableSet.univ
    simp only [inter_univ, probReal_univ] at this
    exact this.symm
  have hzero (S0 : Finset (Fin R × Fin r)) (hS0 : S0.card ≠ k) : μ.real {z | S z = S0} = 0 := by
    have : {z | S z = S0} = ∅ := by
      ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h; exact hS0 (h ▸ hcard z)
    rw [this]; simp
  have hwt : ∑ c, μ.real {z | cfg z = c} = 1 := by
    have := measureReal_eq_sum_fibers μ cfg hcfg univ MeasurableSet.univ
    simp only [inter_univ, probReal_univ] at this
    exact this.symm
  -- the cued row holds k/R protected positions in expectation: the cue is uniform, independent
  -- of S
  set SR : Ω → Finset (Fin R × Fin r) × Fin R := fun z ↦ (S z, ρ z) with hSRdef
  have hSR : ∀ c, MeasurableSet {z | SR z = c} := fun c ↦
    fiber_pred_measurable cfg hcfg (fun c' ↦ (c'.1, c'.2.1) = c)
  have hprot (q : Fin r) : μ.real {z | (ρ z, q) ∈ S z} = ∑ S0 : Finset (Fin R × Fin r),
      μ.real {z | S z = S0} / R * ∑ ρ0 : Fin R, (if (ρ0, q) ∈ S0 then (1 : ℝ) else 0) := by
    rw [← sum_fibers_indicator μ SR hSR (fun c ↦ (c.2, q) ∈ c.1), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun S0 _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ0 _ ↦ ?_
    have : {z | SR z = (S0, ρ0)} = {z | S z = S0 ∧ ρ z = ρ0} := by
      ext z; simp [SR, Prod.ext_iff]
    rw [this, cue]
  have hcount (S0 : Finset (Fin R × Fin r)) :
      ∑ q : Fin r, ∑ ρ0 : Fin R, (if (ρ0, q) ∈ S0 then (1 : ℝ) else 0) = S0.card := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type' (fun ρ0 q ↦ if (ρ0, q) ∈ S0 then (1 : ℝ) else 0)]
    simp
  have hrowsum : ∑ q : Fin r, μ.real {z | (ρ z, q) ∈ S z} = k / R := by
    simp_rw [hprot]
    rw [Finset.sum_comm]
    have hS0 (S0 : Finset (Fin R × Fin r)) : ∑ q : Fin r, μ.real {z | S z = S0} / R *
        ∑ ρ0 : Fin R, (if (ρ0, q) ∈ S0 then (1 : ℝ) else 0) = μ.real {z | S z = S0} * k / R := by
      rw [← Finset.mul_sum, hcount S0]
      by_cases hk : S0.card = k
      · rw [hk]; ring
      · rw [hzero S0 hk]; ring
    simp_rw [hS0]
    rw [← Finset.sum_div, ← Finset.sum_mul, htot, one_mul]
  -- the row order exchangeable relative to S: every serial place is protected with one probability
  have hplace_eq (j j' : Fin r) :
      μ.real {z | (ρ z, σ z j) ∈ S z} = μ.real {z | (ρ z, σ z j') ∈ S z} := by
    have h := exchangeable (Equiv.swap j j') {b | b j' = true}
    simp only [mem_ofPred_eq, decide_eq_true_eq, Equiv.swap_apply_right] at h
    exact h
  have hplacesum : ∑ j : Fin r, μ.real {z | (ρ z, σ z j) ∈ S z} = k / R := by
    rw [← hrowsum]
    have h1 (j : Fin r) : μ.real {z | (ρ z, σ z j) ∈ S z} =
        ∑ c, μ.real {z | cfg z = c} * (if (c.2.1, c.2.2 j) ∈ c.1 then (1 : ℝ) else 0) :=
      (sum_fibers_indicator μ cfg hcfg (fun c ↦ (c.2.1, c.2.2 j) ∈ c.1)).symm
    have h2 (q : Fin r) : μ.real {z | (ρ z, q) ∈ S z} =
        ∑ c, μ.real {z | cfg z = c} * (if (c.2.1, q) ∈ c.1 then (1 : ℝ) else 0) :=
      (sum_fibers_indicator μ cfg hcfg (fun c ↦ (c.2.1, q) ∈ c.1)).symm
    simp_rw [h1, h2]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun q c ↦
      μ.real {z | cfg z = c} * (if (c.2.1, q) ∈ c.1 then (1 : ℝ) else 0))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv c.2.2 _ _ (fun j ↦ rfl)
  have hplace (j : Fin r) : μ.real {z | (ρ z, σ z j) ∈ S z} = k / (R * r) := by
    have h : ∑ j' : Fin r, μ.real {z | (ρ z, σ z j') ∈ S z} =
        r * μ.real {z | (ρ z, σ z j) ∈ S z} := by
      rw [Finset.sum_congr rfl fun j' _ ↦ hplace_eq j' j]
      simp
    rw [hplacesum, div_eq_iff hRr.ne'] at h
    rw [eq_div_iff (mul_ne_zero hRr.ne' hrr.ne')]
    linear_combination -h
  -- the expected available count of the cued row
  have hJcard : ∑ j : Fin r, (if j.val < J then (1 : ℝ) else 0) = J := by
    rw [Finset.sum_boole]
    simp only [Nat.cast_inj]
    rw [@Fin.card_filter_val_lt r J, min_eq_right hJ]
  have hfree (j : Fin r) : μ.real {z | j.val < J ∧ (ρ z, σ z j) ∉ S z} =
      (if j.val < J then (1 : ℝ) else 0) * (1 - k / (R * r)) := by
    by_cases hjJ : j.val < J
    · have hm : MeasurableSet {z | (ρ z, σ z j) ∈ S z} :=
        fiber_pred_measurable cfg hcfg (fun c ↦ (c.2.1, c.2.2 j) ∈ c.1)
      have : {z | j.val < J ∧ (ρ z, σ z j) ∉ S z} = {z | (ρ z, σ z j) ∈ S z}ᶜ := by
        ext z; simp [hjJ]
      rw [this, probReal_compl_eq_one_sub hm, hplace j, ite_eq_left hjJ, one_mul]
    · have : {z | j.val < J ∧ (ρ z, σ z j) ∉ S z} = ∅ := by
        ext z; simp [hjJ]
      rw [this, ite_eq_right hjJ]
      simp
  have havail : ∑ c, μ.real {z | cfg z = c} * rowAvailable c.1 J c.2.1 c.2.2 =
      k / R + J * (1 - k / (R * r)) := by
    have hsplit (c : Finset (Fin R × Fin r) × Fin R × Equiv.Perm (Fin r)) :
        μ.real {z | cfg z = c} * rowAvailable c.1 J c.2.1 c.2.2 =
          (∑ q : Fin r, μ.real {z | cfg z = c} * (if (c.2.1, q) ∈ c.1 then (1 : ℝ) else 0)) +
          ∑ j : Fin r, μ.real {z | cfg z = c} *
            (if j.val < J ∧ (c.2.1, c.2.2 j) ∉ c.1 then (1 : ℝ) else 0) := by
      unfold rowAvailable
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (f := fun c j ↦
      μ.real {z | cfg z = c} * (if j.val < J ∧ (c.2.1, c.2.2 j) ∉ c.1 then (1 : ℝ) else 0))]
    simp_rw [sum_fibers_indicator μ cfg hcfg]
    change ∑ q : Fin r, μ.real {z | (ρ z, q) ∈ S z} +
      ∑ j : Fin r, μ.real {z | j.val < J ∧ (ρ z, σ z j) ∉ S z} = _
    rw [hrowsum]
    simp_rw [hfree]
    rw [← Finset.sum_mul, hJcard]
  -- the reference mean
  have hscore (c : Finset (Fin R × Fin r) × Fin R × Equiv.Perm (Fin r)) :
      μ.real {z | cfg z = c} * rowReferenceScore c.1 J c0 c.2.1 c.2.2 =
        (R : ℝ) * (c0 * r) * μ.real {z | cfg z = c} +
          (R : ℝ) * (1 - c0) * (μ.real {z | cfg z = c} * rowAvailable c.1 J c.2.1 c.2.2) := by
    unfold rowReferenceScore
    ring
  simp_rw [hscore]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hwt, havail]
  field_simp

/-- 05.14 (14.6), whole report: the protected set S has k of the M positions on every draw, and
at every unprotected position the matched guess is correct with probability c0 given S. Then
the expected number of correct reference labels, protected positions correct and the rest
guessed, is M c0+(1-c0)k. -/
theorem whole_reference_law (μ : Measure Ω) [IsProbabilityMeasure μ] {M k : ℕ}
    (S : Ω → Finset (Fin M)) (truth guess : Ω → Fin M → Fin N) {c0 : ℝ}
    (hcard : ∀ z, (S z).card = k) (hS : ∀ S0, MeasurableSet {z | S z = S0})
    (hguess : ∀ q, MeasurableSet {z | guess z q = truth z q})
    (matched : ∀ S0 q, q ∉ S0 →
      μ.real ({z | S z = S0} ∩ {z | guess z q = truth z q}) = c0 * μ.real {z | S z = S0}) :
    ∑ q, μ.real {z | (if q ∈ S z then truth z q else guess z q) = truth z q} =
      (M : ℝ) * c0 + (1 - c0) * k := by
  have hX (q : Fin M) : MeasurableSet
      {z | (if q ∈ S z then truth z q else guess z q) = truth z q} := by
    have he : {z | (if q ∈ S z then truth z q else guess z q) = truth z q} =
        ⋃ S0, {z | S z = S0} ∩ (if q ∈ S0 then univ else {z | guess z q = truth z q}) := by
      ext z
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      constructor
      · intro h
        refine ⟨S z, rfl, ?_⟩
        by_cases hq : q ∈ S z
        · simp [hq]
        · simp only [hq, ite_false] at h ⊢; exact h
      · rintro ⟨S0, hS0, h⟩
        rw [hS0]
        by_cases hq : q ∈ S0
        · simp [hq]
        · simp only [hq, ite_false] at h ⊢; exact h
    rw [he]
    refine MeasurableSet.iUnion fun S0 ↦ (hS S0).inter ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact hguess q
  have hfib (q : Fin M) :
      μ.real {z | (if q ∈ S z then truth z q else guess z q) = truth z q} =
        ∑ S0, μ.real {z | S z = S0} * (if q ∈ S0 then (1 : ℝ) else c0) := by
    rw [measureReal_eq_sum_fibers μ S hS _ (hX q)]
    refine Finset.sum_congr rfl fun S0 _ ↦ ?_
    by_cases hq : q ∈ S0
    · have : {z | S z = S0} ∩ {z | (if q ∈ S z then truth z q else guess z q) = truth z q} =
          {z | S z = S0} := by
        ext z
        simp only [mem_inter_iff, mem_ofPred_eq]
        constructor
        · exact fun h ↦ h.1
        · intro h; refine ⟨h, ?_⟩; rw [h]; simp [hq]
      rw [this, ite_eq_left hq, mul_one]
    · have : {z | S z = S0} ∩ {z | (if q ∈ S z then truth z q else guess z q) = truth z q} =
          {z | S z = S0} ∩ {z | guess z q = truth z q} := by
        ext z
        simp only [mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2⟩; rw [h1] at h2; simp only [hq, ite_false] at h2; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [h1]; simp only [hq, ite_false]; exact h2
      rw [this, matched S0 q hq, ite_eq_right hq, mul_comm]
  simp_rw [hfib]
  rw [Finset.sum_comm]
  have hrow (S0 : Finset (Fin M)) : ∑ q, μ.real {z | S z = S0} * (if q ∈ S0 then (1 : ℝ) else c0) =
      μ.real {z | S z = S0} * (S0.card + c0 * ((M : ℝ) - S0.card)) := by
    rw [← Finset.mul_sum]
    congr 1
    have h3 : ∑ q : Fin M, (if q ∈ S0 then (1 : ℝ) else c0) =
        ∑ q : Fin M, ((if q ∈ S0 then (1 : ℝ) else 0) + c0 * (1 - if q ∈ S0 then (1 : ℝ) else 0)) :=
      Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring
    rw [h3, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_boole]
    simp
  simp_rw [hrow]
  have hzero (S0 : Finset (Fin M)) (hS0 : S0.card ≠ k) : μ.real {z | S z = S0} = 0 := by
    have : {z | S z = S0} = ∅ := by
      ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h; exact hS0 (h ▸ hcard z)
    rw [this]; simp
  have htot : ∑ S0, μ.real {z | S z = S0} = 1 := by
    have := measureReal_eq_sum_fibers μ S hS univ MeasurableSet.univ
    simp only [inter_univ, probReal_univ] at this
    exact this.symm
  have hrw : ∀ S0 : Finset (Fin M), μ.real {z | S z = S0} * (S0.card + c0 * ((M : ℝ) - S0.card)) =
      μ.real {z | S z = S0} * ((M : ℝ) * c0 + (1 - c0) * k) := by
    intro S0
    by_cases hS0 : S0.card = k
    · rw [hS0]; ring
    · rw [hzero S0 hS0]; simp
  simp_rw [hrw]
  rw [← Finset.sum_mul, htot, one_mul]

/-- 05.14 (14.6): a content whose reference target is zero on (0,t] after a start x0 has
reference activity x0·exp(-νt) at t. -/
theorem learningRun_fading (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N) {x0 t : ℝ}
    (ht : 0 ≤ t) (hH : t ≤ C.horizon) (hstart : C.refAct z i 0 = x0)
    (hzero : ∀ s ∈ Ioc 0 t, (C.reference z).target i s = 0) :
    C.refAct z i t = x0 * Real.exp (-C.data.toPhysicalNoiseData.data.activity.ν * t) := by
  have h := learningReference_activity_const (C.reference z) i le_rfl ht hH hzero
  unfold LearningRun.refAct LearningRun.refCoordinate at hstart ⊢
  rw [h, hstart]
  simp only [referenceActivity, sub_zero, zero_add]

/-- For any case of noise. At the constant case this theorem is `result_05_14_clause_3`. -/
theorem result_05_14_clause_3_general (C : NoiseLearning Ω N n T Λ J 𝒩) {R r k : ℕ}
    (hR : 0 < R) (hr : 0 < r) (S : Ω → Finset (Fin R × Fin r)) (ρ : Ω → Fin R)
    (σ : Ω → Equiv.Perm (Fin r)) (content truth guess : Ω → Fin r → Fin N) (slot : Fin r → ℕ)
    (p U : Ω → Fin r → ℝ) {x0 a d ℓ Δ c0 : ℝ} (hx0 : 0 < x0) (ha : 0 < a) (hΔ : 0 < Δ)
    (hd : 0 ≤ d) (hℓ : 0 ≤ ℓ) (hH : d + ℓ + ((r : ℝ) - 1) * Δ ≤ C.horizon)
    (hcard : ∀ z, (S z).card = k)
    (hcfg : ∀ c, MeasurableSet {z | (S z, ρ z, σ z) = c})
    (cue : ∀ S0 ρ0, C.run.data.μ.real {z | S z = S0 ∧ ρ z = ρ0} =
      C.run.data.μ.real {z | S z = S0} / R)
    (exchangeable : ∀ (π : Equiv.Perm (Fin r)) (B : Set (Fin r → Bool)),
      C.run.data.μ.real {z | (fun j ↦ decide ((ρ z, σ z (π j)) ∈ S z)) ∈ B} =
        C.run.data.μ.real {z | (fun j ↦ decide ((ρ z, σ z j) ∈ S z)) ∈ B})
    (htruth : ∀ q, Measurable (fun z ↦ truth z q))
    (hguess : ∀ q, MeasurableSet {z | guess z q = truth z q})
    (matched : ∀ c q,
      ¬ rowAvail (timelySelections r x0 a C.experiment.data.data.activity.ν d ℓ Δ) c q →
        C.run.data.μ.real ({z | (S z, ρ z, σ z) = c} ∩ {z | guess z q = truth z q}) =
          c0 * C.run.data.μ.real {z | (S z, ρ z, σ z) = c})
    (protectedAvailable : ∀ z ∈ C.run.good, ∀ q, (ρ z, q) ∈ S z →
      a ≤ C.run.refAct z (content z q) (d + ℓ + (((σ z).symm q : ℕ) : ℝ) * Δ))
    (fadingStart : ∀ z ∈ C.run.good, ∀ q, (ρ z, q) ∉ S z → C.run.refAct z (content z q) 0 = x0)
    (fadingTarget : ∀ z ∈ C.run.good, ∀ q, (ρ z, q) ∉ S z →
      ∀ s ∈ Ioc 0 (d + ℓ + (((σ z).symm q : ℕ) : ℝ) * Δ),
        (C.reference z).target (content z q) s = 0)
    (reportRoute : ∀ z ∈ C.run.good, ∀ q,
      a ≤ C.run.refAct z (content z q) (d + ℓ + (((σ z).symm q : ℕ) : ℝ) * Δ) →
        LearningTargetWindow C.run z (truth z q) (p z q) (U z q))
    (guessRoute : ∀ z ∈ C.run.good, ∀ q,
      C.run.refAct z (content z q) (d + ℓ + (((σ z).symm q : ℕ) : ℝ) * Δ) < a →
        LearningTargetWindow C.run z (guess z q) (p z q) (U z q))
    (release : ∀ z ∈ C.run.good, ∀ q,
      p z q ≤ (C.run.schedule z).release (slot q) ∧ (C.run.schedule z).release (slot q) ≤ U z q) :
    ((timelySelections r x0 a C.experiment.data.data.activity.ν d ℓ Δ : ℕ) : ℤ) =
      min (r : ℤ) (max 0 (1 + ⌊(Real.log (x0 / a) / C.experiment.data.data.activity.ν - d - ℓ) /
        Δ⌋)) ∧
    |(∫ z, rowRead ((R : ℝ) * r) truth z (fun q ↦ (C.run.record (slot q) z).2) ∂C.run.data.μ) -
      (((R : ℝ) * r) * c0 + (1 - c0) * (k + ((R : ℝ) * r - k) *
        (timelySelections r x0 a C.experiment.data.data.activity.ν d ℓ Δ : ℝ) / r))| ≤
      ((R : ℝ) * r) * C.run.control.failure := by
  set ν := C.experiment.data.data.activity.ν with hνdef
  have hν : 0 < ν := C.experiment.data.data.activity.ν_pos
  set Jd := timelySelections r x0 a ν d ℓ Δ with hJd
  have hJr : Jd ≤ r := by
    rw [hJd]; unfold timelySelections
    exact (Finset.card_filter_le _ _).trans (Finset.card_range r).le
  have hclosed := (result_05_14_clause_2_general C.experiment hR hr ∅ hx0 ha hΔ (d := d) (ℓ := ℓ)
    (c0 := c0)).1
  refine ⟨hclosed, ?_⟩
  set cfg : Ω → Finset (Fin R × Fin r) × Fin R × Equiv.Perm (Fin r) := fun z ↦ (S z, ρ z, σ z)
  -- the reference availability at selection is the configuration's
  have havail (z : Ω) (hz : z ∈ C.run.good) (q : Fin r) :
      a ≤ C.run.refAct z (content z q) (d + ℓ + (((σ z).symm q : ℕ) : ℝ) * Δ) ↔
        rowAvail Jd (cfg z) q := by
    set j : ℕ := ((σ z).symm q : ℕ)
    have hjr : j < r := ((σ z).symm q).isLt
    have hj0 : (0 : ℝ) ≤ (j : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg _) hΔ.le
    have hjH : d + ℓ + (j : ℝ) * Δ ≤ C.horizon := by
      have : (j : ℝ) ≤ (r : ℝ) - 1 := by
        have : (j : ℝ) + 1 ≤ r := by exact_mod_cast hjr
        linarith
      have := mul_le_mul_of_nonneg_right this hΔ.le
      linarith
    by_cases hS : (ρ z, q) ∈ S z
    · exact ⟨fun _ ↦ Or.inl hS, fun _ ↦ protectedAvailable z hz q hS⟩
    · have hfade := learningRun_fading C.run z (content z q) (by linarith) hjH
        (fadingStart z hz q hS) (fadingTarget z hz q hS)
      have hν' : C.run.data.toPhysicalNoiseData.data.activity.ν = ν := rfl
      rw [hfade, hν', ← timely_iff hjr hx0 hν hΔ.le]
      exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hS⟩
  set lab : Ω → Fin r → Fin N := fun z q ↦ if rowAvail Jd (cfg z) q then truth z q else guess z q
  have W : ∀ z ∈ C.run.good, ∀ q, LearningTargetWindow C.run z (lab z q) (p z q) (U z q) := by
    intro z hz q
    by_cases h : rowAvail Jd (cfg z) q
    · have hl : lab z q = truth z q := ite_eq_left h
      rw [hl]; exact reportRoute z hz q ((havail z hz q).mpr h)
    · have hl : lab z q = guess z q := ite_eq_right h
      rw [hl]; exact guessRoute z hz q (lt_of_not_ge fun h' ↦ h ((havail z hz q).mp h'))
  have hmean := learningRun_count_mean C.run slot truth lab p U htruth W release
  have href := row_reference_law C.run.data.μ hR hr Jd hJr S ρ σ truth guess hcard hcfg hguess
    cue exchangeable matched
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have hread : (∫ z, rowRead ((R : ℝ) * r) truth z (fun q ↦ (C.run.record (slot q) z).2)
      ∂C.run.data.μ) = (R : ℝ) * ∫ z, correctCount (truth z) (fun q ↦ (C.run.record (slot q) z).2)
        ∂C.run.data.μ := by
    unfold rowRead
    rw [← integral_const_mul]
    congr 1; ext z; field_simp
  rw [hread, ← href, ← mul_sub, abs_mul, abs_of_pos hRr]
  calc (R : ℝ) * |(∫ z, correctCount (truth z) (fun q ↦ (C.run.record (slot q) z).2)
        ∂C.run.data.μ) - ∑ q, C.run.data.μ.real {z | lab z q = truth z q}|
      ≤ (R : ℝ) * (r * C.run.control.failure) := mul_le_mul_of_nonneg_left hmean hRr.le
    _ = ((R : ℝ) * r) * C.run.control.failure := by ring

/-- 05.14 (14.6), whole report: whole report selects the k protected positions first, its first
other selection is at kΔ, and the fading deadline L=ν⁻¹log(x0/a) falls before kΔ. With
target windows keyed to each position's reference availability at its selection (the correct
symbol when available, the matched guess when not), the expected number of correct native
reports is within M times the failure bound of M c0+(1-c0)k. -/
theorem whole_report_mean (C : NoiseLearning Ω N n T Λ J 𝒩) {M k : ℕ} (S : Ω → Finset (Fin M))
    (content truth guess : Ω → Fin M → Fin N) (slot : Fin M → ℕ) (p U sel : Ω → Fin M → ℝ)
    {x0 a Δ c0 : ℝ} (hx0 : 0 < x0) (ha : 0 < a) (hΔ : 0 ≤ Δ)
    (regime : Real.log (x0 / a) / C.experiment.data.data.activity.ν < k * Δ)
    (hcard : ∀ z, (S z).card = k) (hS : ∀ S0, MeasurableSet {z | S z = S0})
    (htruth : ∀ q, Measurable (fun z ↦ truth z q))
    (hguess : ∀ q, MeasurableSet {z | guess z q = truth z q})
    (matched : ∀ S0 q, q ∉ S0 → C.run.data.μ.real ({z | S z = S0} ∩ {z | guess z q = truth z q}) =
      c0 * C.run.data.μ.real {z | S z = S0})
    (protectedAvailable : ∀ z ∈ C.run.good, ∀ q ∈ S z, a ≤ C.run.refAct z (content z q) (sel z q))
    (lateSelection : ∀ z ∈ C.run.good, ∀ q ∉ S z, k * Δ ≤ sel z q ∧ sel z q ≤ C.horizon)
    (fadingStart : ∀ z ∈ C.run.good, ∀ q ∉ S z, C.run.refAct z (content z q) 0 = x0)
    (fadingTarget : ∀ z ∈ C.run.good, ∀ q ∉ S z, ∀ s ∈ Ioc 0 (sel z q),
      (C.reference z).target (content z q) s = 0)
    (reportRoute : ∀ z ∈ C.run.good, ∀ q, a ≤ C.run.refAct z (content z q) (sel z q) →
      LearningTargetWindow C.run z (truth z q) (p z q) (U z q))
    (guessRoute : ∀ z ∈ C.run.good, ∀ q, C.run.refAct z (content z q) (sel z q) < a →
      LearningTargetWindow C.run z (guess z q) (p z q) (U z q))
    (release : ∀ z ∈ C.run.good, ∀ q,
      p z q ≤ (C.run.schedule z).release (slot q) ∧ (C.run.schedule z).release (slot q) ≤ U z q) :
    |(∫ z, correctCount (truth z) (fun q ↦ (C.run.record (slot q) z).2) ∂C.run.data.μ) -
      ((M : ℝ) * c0 + (1 - c0) * k)| ≤ (M : ℝ) * C.run.control.failure := by
  set ν := C.experiment.data.data.activity.ν with hνdef
  have hν : 0 < ν := C.experiment.data.data.activity.ν_pos
  have havail (z : Ω) (hz : z ∈ C.run.good) (q : Fin M) :
      a ≤ C.run.refAct z (content z q) (sel z q) ↔ q ∈ S z := by
    by_cases hq : q ∈ S z
    · exact ⟨fun _ ↦ hq, fun _ ↦ protectedAvailable z hz q hq⟩
    · obtain ⟨hlate, hH⟩ := lateSelection z hz q hq
      have hk0 : (0 : ℝ) ≤ k * Δ := mul_nonneg (Nat.cast_nonneg _) hΔ
      have hfade := learningRun_fading C.run z (content z q) (hk0.trans hlate) hH
        (fadingStart z hz q hq) (fadingTarget z hz q hq)
      have hν' : C.run.data.toPhysicalNoiseData.data.activity.ν = ν := rfl
      rw [hfade, hν', fading_available_iff hx0 ha hν]
      exact ⟨fun h ↦ absurd (lt_of_lt_of_le regime hlate) (not_lt.mpr h), fun h ↦ absurd h hq⟩
  set lab : Ω → Fin M → Fin N := fun z q ↦ if q ∈ S z then truth z q else guess z q
  have W : ∀ z ∈ C.run.good, ∀ q, LearningTargetWindow C.run z (lab z q) (p z q) (U z q) := by
    intro z hz q
    by_cases h : q ∈ S z
    · have hl : lab z q = truth z q := ite_eq_left h
      rw [hl]; exact reportRoute z hz q ((havail z hz q).mpr h)
    · have hl : lab z q = guess z q := ite_eq_right h
      rw [hl]; exact guessRoute z hz q (lt_of_not_ge fun h' ↦ h ((havail z hz q).mp h'))
  have hmean := learningRun_count_mean C.run slot truth lab p U htruth W release
  have href := whole_reference_law C.run.data.μ S truth guess hcard hS hguess matched
  rw [← href]
  exact hmean

/-- For any case of noise. At the constant case this theorem is `result_05_14_clause_5`. -/
theorem result_05_14_clause_5_general (C W : NoiseLearning Ω N n T Λ J 𝒩) {R r k : ℕ}
    (hR : 0 < R) (hr : 0 < r) (S : Ω → Finset (Fin R × Fin r)) (ρ : Ω → Fin R)
    (σ : Ω → Equiv.Perm (Fin r)) (content truth guess : Ω → Fin r → Fin N) (slot : Fin r → ℕ)
    (p U : Ω → Fin r → ℝ) {x0 a d ℓ Δ c0 : ℝ} (hx0 : 0 < x0) (ha : 0 < a) (hΔ : 0 < Δ)
    (hd : 0 ≤ d) (hℓ : 0 ≤ ℓ) (hH : d + ℓ + ((r : ℝ) - 1) * Δ ≤ C.horizon)
    (hcard : ∀ z, (S z).card = k)
    (hcfg : ∀ c, MeasurableSet {z | (S z, ρ z, σ z) = c})
    (cue : ∀ S0 ρ0, C.run.data.μ.real {z | S z = S0 ∧ ρ z = ρ0} =
      C.run.data.μ.real {z | S z = S0} / R)
    (exchangeable : ∀ (π : Equiv.Perm (Fin r)) (B : Set (Fin r → Bool)),
      C.run.data.μ.real {z | (fun j ↦ decide ((ρ z, σ z (π j)) ∈ S z)) ∈ B} =
        C.run.data.μ.real {z | (fun j ↦ decide ((ρ z, σ z j) ∈ S z)) ∈ B})
    (htruth : ∀ q, Measurable (fun z ↦ truth z q))
    (hguess : ∀ q, MeasurableSet {z | guess z q = truth z q})
    (matched : ∀ c q,
      ¬ rowAvail (timelySelections r x0 a C.experiment.data.data.activity.ν d ℓ Δ) c q →
        C.run.data.μ.real ({z | (S z, ρ z, σ z) = c} ∩ {z | guess z q = truth z q}) =
          c0 * C.run.data.μ.real {z | (S z, ρ z, σ z) = c})
    (protectedAvailable : ∀ z ∈ C.run.good, ∀ q, (ρ z, q) ∈ S z →
      a ≤ C.run.refAct z (content z q) (d + ℓ + (((σ z).symm q : ℕ) : ℝ) * Δ))
    (fadingStart : ∀ z ∈ C.run.good, ∀ q, (ρ z, q) ∉ S z → C.run.refAct z (content z q) 0 = x0)
    (fadingTarget : ∀ z ∈ C.run.good, ∀ q, (ρ z, q) ∉ S z →
      ∀ s ∈ Ioc 0 (d + ℓ + (((σ z).symm q : ℕ) : ℝ) * Δ),
        (C.reference z).target (content z q) s = 0)
    (reportRoute : ∀ z ∈ C.run.good, ∀ q,
      a ≤ C.run.refAct z (content z q) (d + ℓ + (((σ z).symm q : ℕ) : ℝ) * Δ) →
        LearningTargetWindow C.run z (truth z q) (p z q) (U z q))
    (guessRoute : ∀ z ∈ C.run.good, ∀ q,
      C.run.refAct z (content z q) (d + ℓ + (((σ z).symm q : ℕ) : ℝ) * Δ) < a →
        LearningTargetWindow C.run z (guess z q) (p z q) (U z q))
    (release : ∀ z ∈ C.run.good, ∀ q,
      p z q ≤ (C.run.schedule z).release (slot q) ∧ (C.run.schedule z).release (slot q) ≤ U z q)
    (SW : Ω → Finset (Fin (R * r))) (contentW truthW guessW : Ω → Fin (R * r) → Fin N)
    (slotW : Fin (R * r) → ℕ) (pW UW selW : Ω → Fin (R * r) → ℝ)
    (sameMind : W.experiment.data.data.activity.ν = C.experiment.data.data.activity.ν)
    (regime : Real.log (x0 / a) / C.experiment.data.data.activity.ν < k * Δ)
    (hcardW : ∀ z, (SW z).card = k) (hSW : ∀ S0, MeasurableSet {z | SW z = S0})
    (htruthW : ∀ q, Measurable (fun z ↦ truthW z q))
    (hguessW : ∀ q, MeasurableSet {z | guessW z q = truthW z q})
    (matchedW : ∀ S0 q, q ∉ S0 →
      W.run.data.μ.real ({z | SW z = S0} ∩ {z | guessW z q = truthW z q}) =
        c0 * W.run.data.μ.real {z | SW z = S0})
    (protectedAvailableW : ∀ z ∈ W.run.good, ∀ q ∈ SW z,
      a ≤ W.run.refAct z (contentW z q) (selW z q))
    (lateSelectionW : ∀ z ∈ W.run.good, ∀ q ∉ SW z, k * Δ ≤ selW z q ∧ selW z q ≤ W.horizon)
    (fadingStartW : ∀ z ∈ W.run.good, ∀ q ∉ SW z, W.run.refAct z (contentW z q) 0 = x0)
    (fadingTargetW : ∀ z ∈ W.run.good, ∀ q ∉ SW z, ∀ s ∈ Ioc 0 (selW z q),
      (W.reference z).target (contentW z q) s = 0)
    (reportRouteW : ∀ z ∈ W.run.good, ∀ q, a ≤ W.run.refAct z (contentW z q) (selW z q) →
      LearningTargetWindow W.run z (truthW z q) (pW z q) (UW z q))
    (guessRouteW : ∀ z ∈ W.run.good, ∀ q, W.run.refAct z (contentW z q) (selW z q) < a →
      LearningTargetWindow W.run z (guessW z q) (pW z q) (UW z q))
    (releaseW : ∀ z ∈ W.run.good, ∀ q,
      pW z q ≤ (W.run.schedule z).release (slotW q) ∧
        (W.run.schedule z).release (slotW q) ≤ UW z q)
    (gap : ((R : ℝ) * r) * (C.run.control.failure + W.run.control.failure) <
      (1 - c0) * ((R : ℝ) * r - k) *
        (timelySelections r x0 a C.experiment.data.data.activity.ν d ℓ Δ : ℝ) / r) :
    (∫ z, correctCount (truthW z) (fun q ↦ (W.run.record (slotW q) z).2) ∂W.run.data.μ) <
      ∫ z, rowRead ((R : ℝ) * r) truth z (fun q ↦ (C.run.record (slot q) z).2) ∂C.run.data.μ := by
  have hrow := (result_05_14_clause_3_general C hR hr S ρ σ content truth guess slot p U hx0 ha hΔ
    hd hℓ hH hcard hcfg cue exchangeable htruth hguess matched protectedAvailable fadingStart
    fadingTarget reportRoute guessRoute release).2
  have hwhole := whole_report_mean W SW contentW truthW guessW slotW pW UW selW hx0 ha hΔ.le
    (by rw [sameMind]; exact regime) hcardW hSW htruthW hguessW matchedW protectedAvailableW
    lateSelectionW fadingStartW fadingTargetW reportRouteW guessRouteW releaseW
  have hM : ((R * r : ℕ) : ℝ) = (R : ℝ) * r := by push_cast; ring
  rw [hM] at hwhole
  have h1 := (abs_le.mp hrow).1
  have h2 := (abs_le.mp hwhole).2
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have hexp : ((R : ℝ) * r) * c0 + (1 - c0) * (k + ((R : ℝ) * r - k) *
      (timelySelections r x0 a C.experiment.data.data.activity.ν d ℓ Δ : ℝ) / r) -
      (((R : ℝ) * r) * c0 + (1 - c0) * k) = (1 - c0) * ((R : ℝ) * r - k) *
        (timelySelections r x0 a C.experiment.data.data.activity.ν d ℓ Δ : ℝ) / r := by ring
  linarith

/-- 05.18 (18.6): the comparison curve y(u)=A+(E0-A)exp(-ν(1-L)(u-t0)), A=δ/(1-L), solves
y(u)=exp(-ν(u-t0))E0+ν∫_{t0}^u exp(-ν(u-s))(Ly(s)+δ)ds: the scalar equation with rate ν whose
target is L times itself plus δ, started at E0. -/
theorem settle_curve_identity {ν L δ E0 t0 u : ℝ} (hL1 : L < 1) :
    δ / (1 - L) + (E0 - δ / (1 - L)) * Real.exp (-(ν * (1 - L)) * (u - t0)) =
      Real.exp (-ν * (u - t0)) * E0 + ν * ∫ s in t0..u, Real.exp (-ν * (u - s)) *
        (L * (δ / (1 - L) + (E0 - δ / (1 - L)) * Real.exp (-(ν * (1 - L)) * (s - t0))) + δ) := by
  set A := δ / (1 - L) with hA
  set B := E0 - A with hB
  set κ := ν * (1 - L) with hκ
  have h1L : (1 - L) ≠ 0 := by linarith
  have hLA : L * A + δ = A := by rw [hA]; field_simp; ring
  set G : ℝ → ℝ := fun s ↦ A * Real.exp (-ν * (u - s)) +
    B * (Real.exp (-ν * (u - s)) * Real.exp (-κ * (s - t0))) with hG
  have hd (x : ℝ) : HasDerivAt G (ν * (Real.exp (-ν * (u - x)) *
      (L * (A + B * Real.exp (-κ * (x - t0))) + δ))) x := by
    have he1 : HasDerivAt (fun s ↦ Real.exp (-ν * (u - s))) (ν * Real.exp (-ν * (u - x))) x := by
      have h := (((hasDerivAt_const x u).sub (hasDerivAt_id x)).const_mul (-ν)).exp
      simpa [mul_comm] using h
    have he2 : HasDerivAt (fun s ↦ Real.exp (-κ * (s - t0))) (-κ * Real.exp (-κ * (x - t0))) x := by
      have h := (((hasDerivAt_id x).sub (hasDerivAt_const x t0)).const_mul (-κ)).exp
      simpa [mul_comm] using h
    have hG' := (he1.const_mul A).add ((he1.mul he2).const_mul B)
    convert hG' using 1
    rw [show L * (A + B * Real.exp (-κ * (x - t0))) + δ =
      (L * A + δ) + L * B * Real.exp (-κ * (x - t0)) by ring, hLA, hκ]
    ring
  have hcont : Continuous (fun x ↦ ν * (Real.exp (-ν * (u - x)) *
      (L * (A + B * Real.exp (-κ * (x - t0))) + δ))) := by fun_prop
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) (hcont.intervalIntegrable _ _)]
  simp only [hG, sub_self, mul_zero, Real.exp_zero, mul_one]
  rw [hB]
  have : -κ * (u - t0) = -(ν * (1 - L)) * (u - t0) := by rw [hκ]
  rw [this]
  ring

/-- 05.18 (18.6), the settling estimate: finitely many paths x_i on [t0,t1], each its start
decayed at rate ν plus ν∫exp(-ν(u-s))T_i(s)ds, whose targets lie within L·B+δ of a point x* in
every coordinate whenever all paths lie within B of it (0≤L<1, δ≥0), and which start within E0
of it, stay within A+(E0-A)exp(-ν(1-L)(u-t0)), A=δ/(1-L), of x* throughout. -/
theorem settle_bound {ι : Type*} [Finite ι] (x T : ι → ℝ → ℝ) (xs : ι → ℝ)
    {ν L δ E0 t0 t1 : ℝ} (hν : 0 < ν) (hL0 : 0 ≤ L) (hL1 : L < 1)
    (hcont : ∀ i, ContinuousOn (x i) (Icc t0 t1))
    (hTint : ∀ i, IntervalIntegrable (T i) volume t0 t1)
    (hrep : ∀ i, ∀ u ∈ Icc t0 t1, x i u = Real.exp (-ν * (u - t0)) * x i t0 +
      ν * ∫ s in t0..u, Real.exp (-ν * (u - s)) * T i s)
    (hstart : ∀ i, |x i t0 - xs i| ≤ E0)
    (hcontr : ∀ s ∈ Icc t0 t1, ∀ B, (∀ j, |x j s - xs j| ≤ B) → ∀ i, |T i s - xs i| ≤ L * B + δ) :
    ∀ u ∈ Icc t0 t1, ∀ i, |x i u - xs i| ≤
      δ / (1 - L) + (E0 - δ / (1 - L)) * Real.exp (-(ν * (1 - L)) * (u - t0)) := by
  intro u hu i
  have := Fintype.ofFinite ι
  set y : ℝ → ℝ := fun s ↦ δ / (1 - L) + (E0 - δ / (1 - L)) * Real.exp (-(ν * (1 - L)) * (s - t0))
    with hy
  have hyc : Continuous y := by fun_prop
  have hne : (Icc t0 t1).Nonempty := ⟨u, hu⟩
  have hgc (j : ι) : ContinuousOn (fun s ↦ |x j s - xs j| - y s) (Icc t0 t1) :=
    (((hcont j).sub continuousOn_const).abs).sub hyc.continuousOn
  choose v hv hvmax using fun j ↦ isCompact_Icc.exists_isMaxOn hne (hgc j)
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ
    (fun j ↦ |x j (v j) - xs j| - y (v j)) ⟨i, Finset.mem_univ i⟩
  set m := |x i0 (v i0) - xs i0| - y (v i0) with hm
  have hall (j : ι) (s : ℝ) (hs : s ∈ Icc t0 t1) : |x j s - xs j| - y s ≤ m :=
    (hvmax j hs).trans (hi0 j (Finset.mem_univ j))
  suffices hm0 : m ≤ 0 by
    have := hall i u hu
    change |x i u - xs i| ≤ y u
    linarith
  by_contra hpos
  push Not at hpos
  set w := v i0
  have hw := hv i0
  -- the bound at the maximizer
  have hTb (s : ℝ) (hs : s ∈ Icc t0 w) : |T i0 s - xs i0| ≤ L * (y s + m) + δ :=
    hcontr s ⟨hs.1, hs.2.trans hw.2⟩ (y s + m)
      (fun j ↦ by linarith [hall j s ⟨hs.1, hs.2.trans hw.2⟩]) i0
  have hsub : uIcc t0 w ⊆ uIcc t0 t1 := by
    rw [uIcc_of_le hw.1, uIcc_of_le (hw.1.trans hw.2)]
    exact Icc_subset_Icc le_rfl hw.2
  have hTw : IntervalIntegrable (T i0) volume t0 w := (hTint i0).mono_set hsub
  have hk : Continuous (fun s ↦ Real.exp (-ν * (w - s))) := by fun_prop
  have hkT : IntervalIntegrable (fun s ↦ Real.exp (-ν * (w - s)) * T i0 s) volume t0 w :=
    hTw.continuousOn_mul hk.continuousOn
  have hkc : IntervalIntegrable (fun s ↦ Real.exp (-ν * (w - s)) * xs i0) volume t0 w :=
    (hk.mul continuous_const).intervalIntegrable _ _
  have hdev : x i0 w - xs i0 = Real.exp (-ν * (w - t0)) * (x i0 t0 - xs i0) +
      ν * ∫ s in t0..w, Real.exp (-ν * (w - s)) * (T i0 s - xs i0) := by
    rw [hrep i0 w hw]
    have hsplit : (∫ s in t0..w, Real.exp (-ν * (w - s)) * (T i0 s - xs i0)) =
        (∫ s in t0..w, Real.exp (-ν * (w - s)) * T i0 s) -
          (∫ s in t0..w, Real.exp (-ν * (w - s))) * xs i0 := by
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub hkT hkc]
      congr 1; ext s; ring
    have hdec := exp_decay_integral ν t0 w
    rw [hsplit]
    linear_combination (xs i0) * hdec
  have hbound : |x i0 w - xs i0| ≤ y w + L * m := by
    rw [hdev]
    have hkTa : IntervalIntegrable (fun s ↦ |Real.exp (-ν * (w - s)) * (T i0 s - xs i0)|)
        volume t0 w := (hkT.sub hkc).abs.congr (fun s _ ↦ by simp only [mul_sub])
    have hcmp : IntervalIntegrable (fun s ↦ Real.exp (-ν * (w - s)) *
        (L * y s + δ + L * m)) volume t0 w := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hint1 : |∫ s in t0..w, Real.exp (-ν * (w - s)) * (T i0 s - xs i0)| ≤
        ∫ s in t0..w, Real.exp (-ν * (w - s)) * (L * y s + δ + L * m) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hw.1).trans ?_
      refine intervalIntegral.integral_mono_on hw.1 hkTa hcmp (fun s hs ↦ ?_)
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      linarith [hTb s hs]
    have hsplit2 : (∫ s in t0..w, Real.exp (-ν * (w - s)) * (L * y s + δ + L * m)) =
        (∫ s in t0..w, Real.exp (-ν * (w - s)) * (L * y s + δ)) +
          (∫ s in t0..w, Real.exp (-ν * (w - s))) * (L * m) := by
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      congr 1; ext s; ring
    have hcurve : y w = Real.exp (-ν * (w - t0)) * E0 +
        ν * ∫ s in t0..w, Real.exp (-ν * (w - s)) * (L * y s + δ) :=
      settle_curve_identity (ν := ν) (δ := δ) (E0 := E0) (t0 := t0) (u := w) hL1
    have hdec := exp_decay_integral ν t0 w
    have he0 : 0 < Real.exp (-ν * (w - t0)) := Real.exp_pos _
    have he1 : Real.exp (-ν * (w - t0)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hw.1])
    have hstart' := hstart i0
    calc |Real.exp (-ν * (w - t0)) * (x i0 t0 - xs i0) +
          ν * ∫ s in t0..w, Real.exp (-ν * (w - s)) * (T i0 s - xs i0)|
        ≤ Real.exp (-ν * (w - t0)) * E0 +
            ν * ∫ s in t0..w, Real.exp (-ν * (w - s)) * (L * y s + δ + L * m) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_pos he0]
            exact mul_le_mul_of_nonneg_left hstart' he0.le
          · rw [abs_mul, abs_of_pos hν]
            exact mul_le_mul_of_nonneg_left hint1 hν.le
      _ = y w + L * m * (1 - Real.exp (-ν * (w - t0))) := by
          rw [hsplit2]
          linear_combination (-1 : ℝ) * hcurve + (L * m) * hdec
      _ ≤ y w + L * m := by nlinarith [mul_nonneg hL0 hpos.le]
  have hlt : L * m < m := by nlinarith
  have : |x i0 w - xs i0| - y w = m := rfl
  linarith

/-- 05.18 (18.6) on the continuing reference of draw z: if on [t0,t1]⊆[0,H] every target lies
within L·B+δ of x* whenever all activities lie within B of it (0≤L<1), and the activities start
within E0 of x*, they stay within A+(E0-A)exp(-ν(1-L)(u-t0)), A=δ/(1-L). -/
theorem learningRun_settle (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (xs : Fin N → ℝ)
    {L δ E0 t0 t1 : ℝ} (h0 : 0 ≤ t0) (ht : t0 ≤ t1) (hH : t1 ≤ C.horizon) (hL0 : 0 ≤ L)
    (hL1 : L < 1) (hstart : ∀ i, |C.refAct z i t0 - xs i| ≤ E0)
    (hcontr : ∀ s ∈ Icc t0 t1, ∀ B, (∀ j, |C.refAct z j s - xs j| ≤ B) →
      ∀ i, |(C.reference z).target i s - xs i| ≤ L * B + δ) :
    ∀ u ∈ Icc t0 t1, ∀ i, |C.refAct z i u - xs i| ≤ δ / (1 - L) + (E0 - δ / (1 - L)) *
      Real.exp (-(C.data.toPhysicalNoiseData.data.activity.ν * (1 - L)) * (u - t0)) := by
  have hHn := C.horizon.coe_nonneg
  refine settle_bound (fun i u ↦ C.refAct z i u) (fun i s ↦ (C.reference z).target i s) xs
    C.data.toPhysicalNoiseData.data.activity.ν_pos hL0 hL1 (fun i ↦ ?_) (fun i ↦ ?_)
    (fun i u hu ↦ ?_) hstart hcontr
  · exact (((continuous_apply _).comp ((C.reference z).path.IccExtend hHn).continuous)).continuousOn
  · exact (learningReference_target_integrable (C.reference z) i).mono_set (by
      rw [uIcc_of_le ht, uIcc_of_le hHn]; exact Icc_subset_Icc h0 hH)
  · exact learningReference_activity_shift (C.reference z) i h0 hu.1 (hu.2.trans hH)

/-- For any case of noise. At the constant case this theorem is `result_05_18_clause_4`. -/
theorem result_05_18_clause_4_general (C : NoiseLearning Ω N n T Λ J 𝒩) (k : ℕ)
    (tested : Finset (Fin N)) (matching nonmatching : Fin N) (hmn : matching ≠ nonmatching)
    (nonmatch : Set Ω) (probe : Ω → Fin N) (input need xs : Fin N → ℝ) (p U : Ω → ℝ)
    {P L δ E0 t0 tp : ℝ}
    (root : ∀ i ∈ tested, xs i = input i / P - C.experiment.data.data.activity.g)
    (h0 : 0 ≤ t0) (htp : t0 ≤ tp) (hH : tp ≤ C.horizon) (hL0 : 0 ≤ L) (hL1 : L < 1)
    (startNear : ∀ z ∈ C.run.good, ∀ i, |C.run.refAct z i t0 - xs i| ≤ E0)
    (contraction : ∀ z ∈ C.run.good, ∀ s ∈ Icc t0 tp, ∀ B,
      (∀ j, |C.run.refAct z j s - xs j| ≤ B) →
        ∀ i, |(C.reference z).target i s - xs i| ≤ L * B + δ)
    (margins : ∀ i ∈ tested, δ / (1 - L) + (E0 - δ / (1 - L)) *
      Real.exp (-(C.experiment.data.data.activity.ν * (1 - L)) * (tp - t0)) < |xs i - need i|)
    (hnonmatch : MeasurableSet nonmatch) (hprobe : ∀ i, MeasurableSet {z | probe z = i})
    (probeTested : ∀ z, probe z ∈ tested)
    (balanced : C.run.data.μ.real nonmatch = 1 / 2)
    (uniformProbe : ∀ i ∈ tested,
      C.run.data.μ.real (nonmatch ∩ {z | probe z = i}) = 1 / (2 * tested.card))
    (changedRoute : ∀ z ∈ C.run.good, z ∈ nonmatch →
      need (probe z) ≤ C.run.refAct z (probe z) tp →
        LearningTargetWindow C.run z nonmatching (p z) (U z))
    (sameRoute : ∀ z ∈ C.run.good, (z ∉ nonmatch ∨ C.run.refAct z (probe z) tp < need (probe z)) →
      LearningTargetWindow C.run z matching (p z) (U z))
    (release : ∀ z ∈ C.run.good,
      p z ≤ (C.run.schedule z).release k ∧ (C.run.schedule z).release k ≤ U z) :
    |C.run.data.μ.real {z | (C.run.record k z).2 =
        .inl (if z ∈ nonmatch then nonmatching else matching)} -
      (1 / 2 + ((tested.filter (fun i ↦ need i ≤ input i / P -
        C.experiment.data.data.activity.g)).card : ℝ) / (2 * tested.card))| ≤
      C.run.control.failure := by
  set g := C.experiment.data.data.activity.g
  set avail : Fin N → Prop := fun i ↦ need i ≤ xs i
  -- on the corridor event the probed item's reference availability is the root's
  have hclass (z : Ω) (hz : z ∈ C.run.good) :
      need (probe z) ≤ C.run.refAct z (probe z) tp ↔ avail (probe z) := by
    have hset := learningRun_settle C.run z xs h0 htp hH hL0 hL1 (startNear z hz)
      (contraction z hz) tp ⟨htp, le_rfl⟩ (probe z)
    have hm := margins (probe z) (probeTested z)
    have hν : C.run.data.toPhysicalNoiseData.data.activity.ν =
      C.experiment.data.data.activity.ν := rfl
    rw [hν] at hset
    have hab := abs_le.mp hset
    simp only [avail]
    constructor
    · intro hn
      by_contra hlt
      push Not at hlt
      rw [abs_of_neg (by linarith : xs (probe z) - need (probe z) < 0)] at hm
      linarith
    · intro hn
      rw [abs_of_nonneg (by linarith : 0 ≤ xs (probe z) - need (probe z))] at hm
      linarith
  set lab : Ω → Fin N := fun z ↦ if z ∈ nonmatch ∧ avail (probe z) then nonmatching else matching
  have W : ∀ z ∈ C.run.good, LearningTargetWindow C.run z (lab z) (p z) (U z) := by
    intro z hz
    by_cases h : z ∈ nonmatch ∧ avail (probe z)
    · have hl : lab z = nonmatching := ite_eq_left h
      rw [hl]; exact changedRoute z hz h.1 ((hclass z hz).mpr h.2)
    · have hl : lab z = matching := ite_eq_right h
      rw [hl]
      refine sameRoute z hz ?_
      by_cases hn : z ∈ nonmatch
      · exact Or.inr (lt_of_not_ge fun h' ↦ h ⟨hn, (hclass z hz).mp h'⟩)
      · exact Or.inl hn
  have hlaw := learningRun_label_law C.run k lab
    (fun z ↦ if z ∈ nonmatch then nonmatching else matching) p U W release
  -- the reference law (18.7)
  have hevent : {z | lab z = if z ∈ nonmatch then nonmatching else matching} =
      nonmatchᶜ ∪ ⋃ i ∈ tested.filter avail, nonmatch ∩ {z | probe z = i} := by
    ext z
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_iUnion, mem_inter_iff,
      Finset.mem_filter, lab, exists_prop]
    by_cases hn : z ∈ nonmatch <;> by_cases ha : avail (probe z) <;>
      simp [hn, ha, hmn, probeTested z]
  have hdisj : Disjoint nonmatchᶜ (⋃ i ∈ tested.filter avail, nonmatch ∩ {z | probe z = i}) :=
    Set.disjoint_left.mpr fun z hz hu ↦ by
      simp only [mem_iUnion, mem_inter_iff] at hu
      obtain ⟨_, _, h, _⟩ := hu
      exact hz h
  have hmeasU : MeasurableSet (⋃ i ∈ tested.filter avail, nonmatch ∩ {z | probe z = i}) :=
    Finset.measurableSet_biUnion _ fun i _ ↦ hnonmatch.inter (hprobe i)
  have hU : C.run.data.μ.real (⋃ i ∈ tested.filter avail, nonmatch ∩ {z | probe z = i}) =
      ∑ i ∈ tested.filter avail, C.run.data.μ.real (nonmatch ∩ {z | probe z = i}) := by
    refine measureReal_biUnion_finset (fun i _ j _ hij ↦ ?_) (fun i _ ↦ hnonmatch.inter (hprobe i))
    exact Set.disjoint_left.mpr fun z hi hj ↦ hij (hi.2.symm.trans hj.2)
  have hfilter : tested.filter avail =
      tested.filter (fun i ↦ need i ≤ input i / P - g) := by
    refine Finset.filter_congr fun i hi ↦ ?_
    simp only [avail, root i hi]
  have hsum : ∑ i ∈ tested.filter avail, C.run.data.μ.real (nonmatch ∩ {z | probe z = i}) =
      ((tested.filter (fun i ↦ need i ≤ input i / P - g)).card : ℝ) / (2 * tested.card) := by
    rw [Finset.sum_congr rfl fun i hi ↦ uniformProbe i (Finset.mem_filter.mp hi).1,
      Finset.sum_const, nsmul_eq_mul, hfilter]
    ring
  rw [hevent, measureReal_union hdisj hmeasU (measure_ne_top _ _) (measure_ne_top _ _),
    measureReal_compl hnonmatch, probReal_univ, balanced, hU, hsum] at hlaw
  convert hlaw using 2
  ring

/-- 05.23 (23.1) on the continuing reference of draw z: the paired link difference
w=W_ac-W_bc, whose full systematic coefficient difference stays within r of -γw on [0,D]
(γ>0) from a start within e of w0, lies within e·exp(-γD)+(r/γ)(1-exp(-γD)) of w0·exp(-γD).
Both complete II drifts are kept; only their difference is compared. -/
theorem learningRun_pair_decay (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (a b c : Fin N)
    {γ w0 e r D : ℝ} (hγ : 0 < γ) (hD : 0 ≤ D) (hH : D ≤ C.horizon)
    (hinit : |C.refCoordinate z (.inl (a, c)) 0 - C.refCoordinate z (.inl (b, c)) 0 - w0| ≤ e)
    (hcoef : ∀ s ∈ Icc 0 D, |C.refDrift z s (.inl (a, c)) - C.refDrift z s (.inl (b, c)) +
      γ * (C.refCoordinate z (.inl (a, c)) s - C.refCoordinate z (.inl (b, c)) s)| ≤ r) :
    |C.refCoordinate z (.inl (a, c)) D - C.refCoordinate z (.inl (b, c)) D -
      w0 * Real.exp (-γ * D)| ≤ e * Real.exp (-γ * D) + r / γ * (1 - Real.exp (-γ * D)) := by
  set w : ℝ → ℝ := fun s ↦ C.refCoordinate z (.inl (a, c)) s - C.refCoordinate z (.inl (b, c)) s
    with hwdef
  set ρ : ℝ → ℝ := fun s ↦ C.refDrift z s (.inl (a, c)) - C.refDrift z s (.inl (b, c)) + γ * w s
    with hρdef
  have hcoord (x : CoordinateIndex (Fin N) n T Λ) : Continuous (fun s ↦ C.refCoordinate z x s) :=
    (continuous_apply x).comp ((C.reference z).path.IccExtend C.horizon.coe_nonneg).continuous
  have hwc : Continuous w := (hcoord _).sub (hcoord _)
  have hdrift (x : CoordinateIndex (Fin N) n T Λ) :
      IntervalIntegrable (fun s ↦ C.refDrift z s x) volume 0 D := by
    let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj x
    have hall : IntervalIntegrable (fun s ↦ C.refDrift z s x) volume 0 C.horizon :=
      ⟨proj.integrable_comp (C.reference z).integrable.1,
        proj.integrable_comp (C.reference z).integrable.2⟩
    exact hall.mono_set (by
      rw [uIcc_of_le hD, uIcc_of_le C.horizon.coe_nonneg]; exact Icc_subset_Icc le_rfl hH)
  have hρ : IntervalIntegrable ρ volume 0 D :=
    ((hdrift _).sub (hdrift _)).add ((hwc.intervalIntegrable _ _).const_mul γ)
  have hw : ∀ s ∈ Icc 0 D, w s = w 0 + (∫ u in (0:ℝ)..s, (ρ u - (fun _ ↦ γ) u * w u)) +
      (fun _ ↦ (0 : ℝ)) s := by
    intro s hs
    have h1 := learningRun_relation_change C z a c le_rfl hs.1 (hs.2.trans hH)
    have h2 := learningRun_relation_change C z b c le_rfl hs.1 (hs.2.trans hH)
    have hsub : IntervalIntegrable (fun s ↦ C.refDrift z s (.inl (a, c))) volume 0 s :=
      (hdrift _).mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hD]; exact Icc_subset_Icc le_rfl hs.2)
    have hsub2 : IntervalIntegrable (fun s ↦ C.refDrift z s (.inl (b, c))) volume 0 s :=
      (hdrift _).mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hD]; exact Icc_subset_Icc le_rfl hs.2)
    have hint : (∫ u in (0:ℝ)..s, (ρ u - (fun _ ↦ γ) u * w u)) =
        (∫ u in (0:ℝ)..s, C.refDrift z u (.inl (a, c))) -
          ∫ u in (0:ℝ)..s, C.refDrift z u (.inl (b, c)) := by
      rw [← intervalIntegral.integral_sub hsub hsub2]
      congr 1; ext u; simp only [hρdef]; ring
    rw [hint]
    simp only [hwdef]
    linarith
  have hlv := linear_variation hD w (fun _ ↦ 0) (fun _ ↦ γ) ρ intervalIntegrable_const hρ hwc
    continuous_const hw
  simp only [mul_zero, sub_zero, intervalIntegral.integral_zero, add_zero,
    intervalIntegral.integral_const, smul_eq_mul] at hlv
  have hexpD : Real.exp (-(D * γ)) = Real.exp (-γ * D) := by ring_nf
  rw [hexpD] at hlv
  have hkern : (∫ s in (0:ℝ)..D, Real.exp (s * γ) * ρ s) =
      ∫ s in (0:ℝ)..D, Real.exp (γ * s) * ρ s := by
    congr 1; ext s; ring_nf
  rw [hkern] at hlv
  change |w D - w0 * Real.exp (-γ * D)| ≤ _
  have hdiff : w D - w0 * Real.exp (-γ * D) =
      Real.exp (-γ * D) * (w 0 - w0) + Real.exp (-γ * D) *
        ∫ s in (0:ℝ)..D, Real.exp (γ * s) * ρ s := by
    rw [hlv]; ring
  have hek : Continuous (fun s ↦ Real.exp (γ * s)) := by fun_prop
  have hint2 : |∫ s in (0:ℝ)..D, Real.exp (γ * s) * ρ s| ≤
      ∫ s in (0:ℝ)..D, Real.exp (γ * s) * r := by
    refine (intervalIntegral.abs_integral_le_integral_abs hD).trans ?_
    refine intervalIntegral.integral_mono_on hD (hρ.continuousOn_mul hek.continuousOn).abs
      ((hek.mul continuous_const).intervalIntegrable _ _) (fun s hs ↦ ?_)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hcoef s hs) (Real.exp_pos _).le
  have hrate : ∫ s in (0:ℝ)..D, Real.exp (γ * s) * r = r / γ * (Real.exp (γ * D) - 1) := by
    rw [intervalIntegral.integral_mul_const, ← exp_rate_integral γ D]
    field_simp
  have hE : Real.exp (-γ * D) * Real.exp (γ * D) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have he0 := Real.exp_pos (-γ * D)
  rw [hdiff]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos he0, abs_mul, abs_of_pos he0]
  have h1 := mul_le_mul_of_nonneg_left hinit he0.le
  have h2 := mul_le_mul_of_nonneg_left (hint2.trans_eq hrate) he0.le
  have : Real.exp (-γ * D) * (r / γ * (Real.exp (γ * D) - 1)) =
      r / γ * (1 - Real.exp (-γ * D)) := by
    calc Real.exp (-γ * D) * (r / γ * (Real.exp (γ * D) - 1))
        = r / γ * (Real.exp (-γ * D) * Real.exp (γ * D) - Real.exp (-γ * D)) := by ring
      _ = r / γ * (1 - Real.exp (-γ * D)) := by rw [hE]
  linarith

/-- 05.23 (23.3): two contents on the continuing reference of draw z with a common start xb at p,
both targets on (p,t] differing by at least G, keep their activities at t at least
G(1-exp(-ν(t-p))) apart. -/
theorem learningRun_gap_growth (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i r : Fin N)
    {p t G : ℝ} (hp : 0 ≤ p) (hpt : p ≤ t) (hH : t ≤ C.horizon)
    (hstart : C.refAct z i p = C.refAct z r p)
    (hgap : ∀ s ∈ Ioc p t, G ≤ (C.reference z).target i s - (C.reference z).target r s) :
    G * (1 - Real.exp (-C.data.toPhysicalNoiseData.data.activity.ν * (t - p))) ≤
      C.refAct z i t - C.refAct z r t := by
  set ν := C.data.toPhysicalNoiseData.data.activity.ν
  have hHn := C.horizon.coe_nonneg
  have hi := learningReference_activity_shift (C.reference z) i hp hpt hH
  have hr := learningReference_activity_shift (C.reference z) r hp hpt hH
  have hsub : uIcc p t ⊆ uIcc 0 C.horizon := by
    rw [uIcc_of_le hpt, uIcc_of_le hHn]; exact Icc_subset_Icc hp hH
  have hk : Continuous (fun s ↦ Real.exp (-ν * (t - s))) := by fun_prop
  have hTi : IntervalIntegrable (fun s ↦ Real.exp (-ν * (t - s)) * (C.reference z).target i s)
      volume p t :=
    ((learningReference_target_integrable (C.reference z) i).mono_set hsub).continuousOn_mul
      hk.continuousOn
  have hTr : IntervalIntegrable (fun s ↦ Real.exp (-ν * (t - s)) * (C.reference z).target r s)
      volume p t :=
    ((learningReference_target_integrable (C.reference z) r).mono_set hsub).continuousOn_mul
      hk.continuousOn
  have hmono : ∫ s in p..t, Real.exp (-ν * (t - s)) * G ≤
      ∫ s in p..t, (Real.exp (-ν * (t - s)) * (C.reference z).target i s -
        Real.exp (-ν * (t - s)) * (C.reference z).target r s) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hpt
      ((hk.mul continuous_const).intervalIntegrable _ _) (hTi.sub hTr) (fun s hs ↦ ?_)
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hgap s ⟨hs.1, hs.2.le⟩) (Real.exp_pos _).le
  rw [intervalIntegral.integral_sub hTi hTr, intervalIntegral.integral_mul_const] at hmono
  have hdec := exp_decay_integral ν p t
  have hν : 0 < ν := C.data.toPhysicalNoiseData.data.activity.ν_pos
  unfold LearningRun.refAct LearningRun.refCoordinate at hstart ⊢
  rw [hi, hr, hstart]
  have h1 := mul_le_mul_of_nonneg_left hmono hν.le
  have h2 : G * (1 - Real.exp (-ν * (t - p))) =
      ν * ((∫ s in p..t, Real.exp (-ν * (t - s))) * G) := by rw [← hdec]; ring
  rw [h2]
  linarith

/-- 05.23: the computed native score error of a learning run is nonnegative. -/
theorem learningRun_error_nonneg (C : LearningRun Ω N n T Λ J 𝒩) : 0 ≤ C.error := by
  unfold LearningRun.error LearningCorridorControl.scoreError LearningCorridorControl.error
    learningCorridorError
  have h0 := C.control.hd0
  have h1 := C.control.hdw
  have h2 := C.control.hΔu
  have h3 := C.control.hΔq
  positivity

/-- 05.23 (23.3): over [0,s0] a held curve lies below the larger of its start and its value at
s0, whichever side of its target it starts. -/
theorem referenceActivity_le_ends {ν c x τ s0 : ℝ} (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hτs : τ ≤ s0) :
    referenceActivity ν c x τ ≤ max x (referenceActivity ν c x s0) := by
  unfold referenceActivity
  have h1 : Real.exp (-ν * s0) ≤ Real.exp (-ν * τ) := Real.exp_le_exp.mpr (by nlinarith)
  have h2 : Real.exp (-ν * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rcases le_total x c with h | h
  · exact le_max_of_le_right (by nlinarith)
  · exact le_max_of_le_left (by nlinarith)

/-- 05.23 (23.3), the report race. On the corridor event, outputs i and r are read by their
activity (O=x) through [p,p+s1] and start at a common xb at p; i's target stays at least bm and
exceeds r's by at least G on (p,p+s1]. The early bound (a held curve toward 1-g from xb stays
below the bar minus the score error E up to s0), the late bound (i's held curve toward bm reaches
the bar plus E by s1) and the race margin (1-exp(-νs0))G>2E hold, and every other output stays
below the bar minus E. With the slot released anywhere in [p,p+s1], V records i: before s0 no
rival qualifies, and after it r trails i by more than 2E, so i has the larger actual score
whenever r qualifies. -/
theorem learningRun_race (C : LearningRun Ω N n T Λ J 𝒩) {z : Ω} (hz : z ∈ C.good) (k : ℕ)
    (i r : Fin N) {p s0 s1 xb bm G : ℝ} (hp : 0 ≤ p) (hs0 : 0 ≤ s0) (hs01 : s0 ≤ s1)
    (hH : p + s1 ≤ C.horizon) (hout : C.data.reads.outputs i = true)
    (hread : ∀ t ∈ Icc p (p + s1), C.score z i t = C.refAct z i t ∧ C.score z r t = C.refAct z r t)
    (hstart : C.refAct z i p = xb ∧ C.refAct z r p = xb)
    (hfloor : ∀ s ∈ Ioc p (p + s1), bm ≤ (C.reference z).target i s)
    (hgap : ∀ s ∈ Ioc p (p + s1), G ≤ (C.reference z).target i s - (C.reference z).target r s)
    (hearly : xb < C.data.reads.actionBar - C.error ∧
      referenceActivity C.data.toPhysicalNoiseData.data.activity.ν
        (1 - C.data.toPhysicalNoiseData.data.activity.g) xb s0 < C.data.reads.actionBar - C.error)
    (hlate : C.data.reads.actionBar + C.error ≤
      referenceActivity C.data.toPhysicalNoiseData.data.activity.ν bm xb s1)
    (hrace : 2 * C.error < (1 - Real.exp (-C.data.toPhysicalNoiseData.data.activity.ν * s0)) * G)
    (hothers : ∀ o, o ≠ i → o ≠ r → C.data.reads.outputs o = true →
      ∀ t ∈ Icc p (p + s1), C.score z o t < C.data.reads.actionBar - C.error)
    (hrel : p ≤ (C.schedule z).release k ∧ (C.schedule z).release k ≤ p + s1) :
    (C.record k z).2 = .inl i := by
  set ν := C.data.toPhysicalNoiseData.data.activity.ν with hνdef
  set g := C.data.toPhysicalNoiseData.data.activity.g with hgdef
  have hν : 0 < ν := C.data.toPhysicalNoiseData.data.activity.ν_pos
  have hs1 : 0 ≤ s1 := hs0.trans hs01
  have hU : p + s1 ∈ Icc 0 (C.horizon : ℝ) := ⟨by linarith, hH⟩
  have hdist (j : Fin N) (t : ℝ) (ht : t ∈ Icc 0 (C.horizon : ℝ)) :
      |learningScoreActual C.data.toPhysicalNoiseData C.data.reads.output z j t - C.score z j t| ≤
        C.error :=
    learning_score_distance C.control _ C.output_regular z hz j t ht
  have hE0 : 0 ≤ C.error := (abs_nonneg _).trans (hdist i 0 ⟨le_rfl, C.horizon.coe_nonneg⟩)
  have hiU : C.data.reads.actionBar + C.error ≤ C.refAct z i (p + s1) := by
    have h := learningRun_refAct_lower C z i hp (by linarith) hH (z0 := xb) (c := bm)
      hstart.1.ge hfloor
    rw [show p + s1 - p = s1 by ring] at h
    linarith
  have hqU : 0 ≤ C.data.reads.guards false
      ((C.data.toPhysicalNoiseData.globalData z).realPath (p + s1)) i := by
    simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk, Bool.false_eq_true, ite_false,
      hout, ite_true]
    change 0 ≤ learningScoreActual C.data.toPhysicalNoiseData C.data.reads.output z i (p + s1) - _
    have h1 := (abs_le.mp (hdist i (p + s1) hU)).1
    have h2 := (hread (p + s1) ⟨by linarith, le_rfl⟩).1
    rw [h2] at h1
    linarith
  set srch := (C.schedule z).search k
  obtain ⟨t, j, he, htU⟩ := native_qualified_by srch ⟨hrel.2, hH⟩ i hqU
  have hat := srch.attained t j he
  have htp : p ≤ t := hrel.1.trans hat.1
  have ht : t ∈ Icc p (p + s1) := ⟨htp, htU⟩
  have ht0 : t ∈ Icc 0 (C.horizon : ℝ) := ⟨hp.trans htp, hat.2.1⟩
  have hjout : C.data.reads.outputs j = true := by
    by_contra hn
    have hf : C.data.reads.outputs j = false := Bool.eq_false_iff.mpr hn
    have hq := hat.2.2
    change 0 ≤ C.data.reads.guards false _ j at hq
    simp [PhysicalNativeReads.guards, hf] at hq
    norm_num at hq
  have hjq : C.data.reads.actionBar ≤
      learningScoreActual C.data.toPhysicalNoiseData C.data.reads.output z j t := by
    have hq := hat.2.2
    change 0 ≤ C.data.reads.guards false _ j at hq
    simpa [PhysicalNativeReads.guards, hjout, learningScoreActual] using hq
  have hji : j = i := by
    by_contra hne
    by_cases hjr : j = r
    · subst hjr
      by_cases hearlyT : t - p < s0
      · have hT (s : ℝ) (_ : s ∈ Ioc p t) : (C.reference z).target j s ≤ 1 - g :=
          (normalizedTarget_bounds _ _ _ j C.data.toPhysicalNoiseData.data.activity.σ_pos
            C.data.toPhysicalNoiseData.data.activity.g_pos
            C.data.toPhysicalNoiseData.data.activity.g_lt_one
            (fun _ ↦ C.data.toPhysicalNoiseData.data.transform.nonneg _)).2.le
        have hup := learningRun_refAct_upper C z j hp htp hat.2.1 (z0 := xb) (c := 1 - g)
          hstart.2.le hT
        have hends := referenceActivity_le_ends (c := 1 - g) (x := xb) hν.le
          (sub_nonneg.mpr htp) hearlyT.le
        have h1 := (abs_le.mp (hdist j t ht0)).2
        rw [(hread t ht).2] at h1
        have hmx : max xb (referenceActivity ν (1 - g) xb s0) <
            C.data.reads.actionBar - C.error := max_lt hearly.1 hearly.2
        linarith
      · push Not at hearlyT
        have hgg := learningRun_gap_growth C z i j hp htp hat.2.1
          (hstart.1.trans hstart.2.symm) (fun s hs ↦ hgap s ⟨hs.1, hs.2.trans htU⟩)
        have hexp : Real.exp (-ν * (t - p)) ≤ Real.exp (-ν * s0) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hG : 0 < G := by
          by_contra hG; push Not at hG
          have : (1 - Real.exp (-ν * s0)) * G ≤ 0 := by
            have : 0 ≤ 1 - Real.exp (-ν * s0) :=
              sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
            nlinarith
          linarith
        have hlead : 2 * C.error < C.refAct z i t - C.refAct z j t := by nlinarith
        have h1 := (abs_le.mp (hdist i t ht0)).1
        have h2 := (abs_le.mp (hdist j t ht0)).2
        rw [(hread t ht).1] at h1
        rw [(hread t ht).2] at h2
        have hqi : 0 ≤ C.data.reads.guards false
            ((C.data.toPhysicalNoiseData.globalData z).realPath t) i := by
          simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk, Bool.false_eq_true,
            ite_false, hout, ite_true]
          change 0 ≤ learningScoreActual C.data.toPhysicalNoiseData C.data.reads.output z i t - _
          linarith
        have hmax := srch.maximal t j he i hqi
        change learningScoreActual C.data.toPhysicalNoiseData C.data.reads.output z i t ≤
          learningScoreActual C.data.toPhysicalNoiseData C.data.reads.output z j t at hmax
        linarith
    · have h1 := hothers j hne hjr hjout t ht
      have h2 := (abs_le.mp (hdist j t ht0)).2
      linarith
  rw [learningRun_record_eq]
  change (srch.event.elim (emptyActionSlot (Fin N)) (fun p ↦ (p.1, Sum.inl p.2))).2 = _
  rw [he, ← hji]
  rfl

/-- 05.23 (23.3), some answer by s1. On the corridor event, output i is read by its activity
(O=x) through [p,p+s1], starts at xb at p and keeps its target at least bm on (p,p+s1]; the late
bound (i's held curve toward bm reaches the bar plus E by s1) holds, and every output other than
i and r stays below the bar minus E. With the slot released in [p,p+s1], slot k acts in
[p,p+s1], at i or at r. -/
theorem learningRun_pair_act (C : LearningRun Ω N n T Λ J 𝒩) {z : Ω} (hz : z ∈ C.good) (k : ℕ)
    (i r : Fin N) {p s1 xb bm : ℝ} (hp : 0 ≤ p) (hs1 : 0 ≤ s1) (hH : p + s1 ≤ C.horizon)
    (hout : C.data.reads.outputs i = true)
    (hread : ∀ t ∈ Icc p (p + s1), C.score z i t = C.refAct z i t)
    (hstart : C.refAct z i p = xb) (hfloor : ∀ s ∈ Ioc p (p + s1), bm ≤ (C.reference z).target i s)
    (hlate : C.data.reads.actionBar + C.error ≤
      referenceActivity C.data.toPhysicalNoiseData.data.activity.ν bm xb s1)
    (hothers : ∀ o, o ≠ i → o ≠ r → C.data.reads.outputs o = true →
      ∀ t ∈ Icc p (p + s1), C.score z o t < C.data.reads.actionBar - C.error)
    (hrel : p ≤ (C.schedule z).release k ∧ (C.schedule z).release k ≤ p + s1) :
    ∃ t j, ((C.schedule z).search k).event = some (t, j) ∧ (j = i ∨ j = r) ∧
      t ∈ Icc p (p + s1) := by
  have hU : p + s1 ∈ Icc 0 (C.horizon : ℝ) := ⟨by linarith, hH⟩
  have hdist (j : Fin N) (t : ℝ) (ht : t ∈ Icc 0 (C.horizon : ℝ)) :
      |learningScoreActual C.data.toPhysicalNoiseData C.data.reads.output z j t - C.score z j t| ≤
        C.error :=
    learning_score_distance C.control _ C.output_regular z hz j t ht
  have hiU : C.data.reads.actionBar + C.error ≤ C.refAct z i (p + s1) := by
    have h := learningRun_refAct_lower C z i hp (by linarith) hH (z0 := xb) (c := bm)
      hstart.ge hfloor
    rw [show p + s1 - p = s1 by ring] at h
    linarith
  have hqU : 0 ≤ C.data.reads.guards false
      ((C.data.toPhysicalNoiseData.globalData z).realPath (p + s1)) i := by
    simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk, Bool.false_eq_true, ite_false,
      hout, ite_true]
    change 0 ≤ learningScoreActual C.data.toPhysicalNoiseData C.data.reads.output z i (p + s1) - _
    have h1 := (abs_le.mp (hdist i (p + s1) hU)).1
    have h2 := hread (p + s1) ⟨by linarith, le_rfl⟩
    rw [h2] at h1
    linarith
  set srch := (C.schedule z).search k
  obtain ⟨t, j, he, htU⟩ := native_qualified_by srch ⟨hrel.2, hH⟩ i hqU
  have hat := srch.attained t j he
  have htp : p ≤ t := hrel.1.trans hat.1
  have ht : t ∈ Icc p (p + s1) := ⟨htp, htU⟩
  have ht0 : t ∈ Icc 0 (C.horizon : ℝ) := ⟨hp.trans htp, hat.2.1⟩
  refine ⟨t, j, he, ?_, ht⟩
  have hjout : C.data.reads.outputs j = true := by
    by_contra hn
    have hf : C.data.reads.outputs j = false := Bool.eq_false_iff.mpr hn
    have hq := hat.2.2
    change 0 ≤ C.data.reads.guards false _ j at hq
    simp [PhysicalNativeReads.guards, hf] at hq
    norm_num at hq
  have hjq : C.data.reads.actionBar ≤
      learningScoreActual C.data.toPhysicalNoiseData C.data.reads.output z j t := by
    have hq := hat.2.2
    change 0 ≤ C.data.reads.guards false _ j at hq
    simpa [PhysicalNativeReads.guards, hjout, learningScoreActual] using hq
  by_contra hn
  push Not at hn
  have h1 := hothers j hn.1 hn.2 hjout t ht
  have h2 := (abs_le.mp (hdist j t ht0)).2
  linarith

/-- For any case of noise. At the constant case this theorem is `result_05_23_clause_2`. -/
theorem result_05_23_clause_2_general (C : NoiseLearning Ω N n T Λ J 𝒩) {d : ℕ}
    (cue orig repl : Fin d → Fin N) (order : Ω → Equiv.Perm (Fin d)) (K : Fin d → Ω → ℝ)
    (p : Ω → Fin d → ℝ) (F : ℝ → ℝ) (code : (ℕ → Fin N ⊕ Unit) → ℝ)
    {w0 γ D ew rw κ η s0 s1 xb bm LK BC : ℝ}
    (hγ : 0 < γ) (hD : 0 ≤ D) (hDH : D ≤ C.horizon) (hκ : 0 < κ) (hs0 : 0 < s0)
    (hs01 : s0 ≤ s1) (hew : 0 ≤ ew) (hrw : 0 ≤ rw) (hη : 0 ≤ η)
    (hne : ∀ j, orig j ≠ repl j)
    (hout : ∀ j, C.run.data.reads.outputs (orig j) = true ∧
      C.run.data.reads.outputs (repl j) = true)
    (initial : ∀ z ∈ C.run.good, ∀ j, |C.run.refCoordinate z (.inl (orig j, cue j)) 0 -
      C.run.refCoordinate z (.inl (repl j, cue j)) 0 - w0| ≤ ew)
    (coefficients : ∀ z ∈ C.run.good, ∀ j, ∀ s ∈ Icc 0 D,
      |C.run.refDrift z s (.inl (orig j, cue j)) - C.run.refDrift z s (.inl (repl j, cue j)) +
        γ * (C.run.refCoordinate z (.inl (orig j, cue j)) s -
          C.run.refCoordinate z (.inl (repl j, cue j)) s)| ≤ rw)
    (phase : ∀ z ∈ C.run.good, ∀ j, 0 ≤ p z j ∧ p z j + s1 ≤ C.horizon)
    (reads : ∀ z ∈ C.run.good, ∀ j, ∀ t ∈ Icc (p z j) (p z j + s1),
      C.run.score z (orig j) t = C.run.refAct z (orig j) t ∧
        C.run.score z (repl j) t = C.run.refAct z (repl j) t)
    (commonStart : ∀ z ∈ C.run.good, ∀ j,
      C.run.refAct z (orig j) (p z j) = xb ∧ C.run.refAct z (repl j) (p z j) = xb)
    (support : ∀ z ∈ C.run.good, ∀ j, ∀ s ∈ Ioc (p z j) (p z j + s1),
      |(C.reference z).target (orig j) s - (C.reference z).target (repl j) s -
        κ * (C.run.refCoordinate z (.inl (orig j, cue j)) D -
          C.run.refCoordinate z (.inl (repl j, cue j)) D - K j z)| ≤ η)
    (floor : ∀ z ∈ C.run.good, ∀ j, ∀ s ∈ Ioc (p z j) (p z j + s1),
      bm ≤ (C.reference z).target (orig j) s ∧ bm ≤ (C.reference z).target (repl j) s)
    (early : xb < C.run.data.reads.actionBar - C.run.error ∧
      referenceActivity C.experiment.data.data.activity.ν
        (1 - C.experiment.data.data.activity.g) xb s0 < C.run.data.reads.actionBar - C.run.error)
    (late : C.run.data.reads.actionBar + C.run.error ≤
      referenceActivity C.experiment.data.data.activity.ν bm xb s1)
    (others : ∀ z ∈ C.run.good, ∀ j, ∀ o, o ≠ orig j → o ≠ repl j →
      C.run.data.reads.outputs o = true → ∀ t ∈ Icc (p z j) (p z j + s1),
        C.run.score z o t < C.run.data.reads.actionBar - C.run.error)
    (release : ∀ z ∈ C.run.good, ∀ j, p z j ≤ (C.run.schedule z).release ((order z).symm j) ∧
      (C.run.schedule z).release ((order z).symm j) ≤ p z j + s1)
    (hcode : Measurable code) (hBC : (d : ℝ) ≤ BC) (bounded : ∀ v, 0 ≤ code v ∧ code v ≤ BC)
    (coding : ∀ (π : Equiv.Perm (Fin d)) (v : ℕ → Fin N ⊕ Unit),
      (∀ k : Fin d, v k = .inl (orig (π k)) ∨ v k = .inl (repl (π k))) →
        code v = ((Finset.univ.filter fun k : Fin d ↦ v k = .inl (orig (π k))).card : ℝ))
    (hK : ∀ j, Measurable (K j))
    (law : ∀ j, C.run.data.μ.real {z | K j z ≤ w0 * Real.exp (-γ * D)} =
      F (w0 * Real.exp (-γ * D)))
    (density : ∀ j, ∀ u v, u ≤ v → C.run.data.μ.real {z | K j z ∈ Icc u v} ≤ LK * (v - u)) :
    |(∫ z, code (fun k ↦ (C.run.record k z).2) ∂C.run.data.μ) - d * F (w0 * Real.exp (-γ * D))| ≤
      2 * d * LK * ((ew * Real.exp (-γ * D) + rw / γ * (1 - Real.exp (-γ * D))) +
        (η + 2 * C.run.error /
          (1 - Real.exp (-C.experiment.data.data.activity.ν * s0))) / κ) +
      BC * C.run.control.failure := by
  classical
  set ν := C.experiment.data.data.activity.ν with hνdef
  have hν : 0 < ν := C.experiment.data.data.activity.ν_pos
  set c := w0 * Real.exp (-γ * D) with hc
  set Ew := ew * Real.exp (-γ * D) + rw / γ * (1 - Real.exp (-γ * D)) with hEw
  set e0 := 1 - Real.exp (-ν * s0) with he0
  have he0pos : 0 < e0 := by
    rw [he0, sub_pos]
    have h := Real.exp_lt_exp.mpr (show -ν * s0 < 0 by nlinarith)
    rwa [Real.exp_zero] at h
  set Δ := Ew + (η + 2 * C.run.error / e0) / κ with hΔ
  set ε := C.run.control.failure
  set G := C.run.good
  set lab : Ω → ℕ → Fin N ⊕ Unit := fun z k ↦ (C.run.record k z).2 with hlab
  -- (23.1) on the reference
  have hpair (z : Ω) (hz : z ∈ G) (j : Fin d) :
      |C.run.refCoordinate z (.inl (orig j, cue j)) D -
        C.run.refCoordinate z (.inl (repl j, cue j)) D - c| ≤ Ew :=
    learningRun_pair_decay C.run z (orig j) (repl j) (cue j) hγ hD hDH (initial z hz j)
      (coefficients z hz j)
  -- the race on each side of the band, at the detail's slot in the participant's order
  have horig (z : Ω) (hz : z ∈ G) (j : Fin d) (hlow : K j z < c - Δ) :
      lab z ((order z).symm j) = .inl (orig j) := by
    obtain ⟨hp0, hpH⟩ := phase z hz j
    have hw := (abs_le.mp (hpair z hz j)).1
    have hG : 2 * C.run.error < e0 * (κ * (C.run.refCoordinate z (.inl (orig j, cue j)) D -
        C.run.refCoordinate z (.inl (repl j, cue j)) D - K j z) - η) := by
      have h1 : 2 * C.run.error / e0 < κ * (C.run.refCoordinate z (.inl (orig j, cue j)) D -
          C.run.refCoordinate z (.inl (repl j, cue j)) D - K j z) - η := by
        have : κ * (Δ - Ew) = η + 2 * C.run.error / e0 := by
          rw [hΔ]; field_simp; ring
        nlinarith
      rwa [div_lt_iff₀' he0pos] at h1
    exact learningRun_race C.run hz ((order z).symm j) (orig j) (repl j) hp0 hs0.le hs01 hpH
      (hout j).1
      (G := κ * (C.run.refCoordinate z (.inl (orig j, cue j)) D -
        C.run.refCoordinate z (.inl (repl j, cue j)) D - K j z) - η)
      (reads z hz j) (commonStart z hz j) (fun s hs ↦ (floor z hz j s hs).1)
      (fun s hs ↦ by
        have h := (abs_le.mp (support z hz j s hs)).1
        exact (by linarith : κ * (C.run.refCoordinate z (.inl (orig j, cue j)) D -
          C.run.refCoordinate z (.inl (repl j, cue j)) D - K j z) - η ≤
            (C.reference z).target (orig j) s - (C.reference z).target (repl j) s)) early late hG
      (others z hz j) (release z hz j)
  have hrepl (z : Ω) (hz : z ∈ G) (j : Fin d) (hhigh : c + Δ < K j z) :
      lab z ((order z).symm j) = .inl (repl j) := by
    obtain ⟨hp0, hpH⟩ := phase z hz j
    have hw := (abs_le.mp (hpair z hz j)).2
    have hG : 2 * C.run.error < e0 * (κ * (K j z - (C.run.refCoordinate z (.inl (orig j, cue j)) D -
        C.run.refCoordinate z (.inl (repl j, cue j)) D)) - η) := by
      have h1 : 2 * C.run.error / e0 < κ * (K j z - (C.run.refCoordinate z
          (.inl (orig j, cue j)) D - C.run.refCoordinate z (.inl (repl j, cue j)) D)) - η := by
        have : κ * (Δ - Ew) = η + 2 * C.run.error / e0 := by
          rw [hΔ]; field_simp; ring
        nlinarith
      rwa [div_lt_iff₀' he0pos] at h1
    exact learningRun_race C.run hz ((order z).symm j) (repl j) (orig j) hp0 hs0.le hs01 hpH
      (hout j).2
      (G := κ * (K j z - (C.run.refCoordinate z (.inl (orig j, cue j)) D -
        C.run.refCoordinate z (.inl (repl j, cue j)) D)) - η)
      (fun t ht ↦ ⟨(reads z hz j t ht).2, (reads z hz j t ht).1⟩)
      ⟨(commonStart z hz j).2, (commonStart z hz j).1⟩ (fun s hs ↦ (floor z hz j s hs).2)
      (fun s hs ↦ by
        have h := (abs_le.mp (support z hz j s hs)).2
        exact (by linarith : κ * (K j z - (C.run.refCoordinate z (.inl (orig j, cue j)) D -
          C.run.refCoordinate z (.inl (repl j, cue j)) D)) - η ≤
            (C.reference z).target (repl j) s - (C.reference z).target (orig j) s)) early late hG
      (fun o h1 h2 ↦ others z hz j o h2 h1) (release z hz j)
  -- every detail's slot acts, at its original or its replacement
  have hact (z : Ω) (hz : z ∈ G) (j : Fin d) : ∃ t i,
      ((C.run.schedule z).search ((order z).symm j)).event = some (t, i) ∧
        (i = orig j ∨ i = repl j) ∧ t ∈ Icc (p z j) (p z j + s1) := by
    obtain ⟨hp0, hpH⟩ := phase z hz j
    exact learningRun_pair_act C.run hz ((order z).symm j) (orig j) (repl j) hp0
      (hs0.le.trans hs01) hpH (hout j).1 (fun t ht ↦ (reads z hz j t ht).1) (commonStart z hz j).1
      (fun s hs ↦ (floor z hz j s hs).1) late (others z hz j) (release z hz j)
  -- on the corridor event the session's record is the clean answer: the code counts originals
  have hclean (z : Ω) (hz : z ∈ G) :
      code (lab z) = ∑ j : Fin d, (if lab z ((order z).symm j) = .inl (orig j) then 1 else 0) := by
    have hfirst (k : Fin d) : lab z k = .inl (orig (order z k)) ∨
        lab z k = .inl (repl (order z k)) := by
      obtain ⟨t, i, he, hi, -⟩ := hact z hz (order z k)
      rw [Equiv.symm_apply_apply] at he
      have hl : lab z k = .inl i := by
        simp only [hlab]; rw [learningRun_record_eq, he]; rfl
      rcases hi with hi | hi <;> rw [hl, hi] <;> simp
    rw [coding (order z) (lab z) hfirst, Finset.card_filter]
    push_cast
    exact Fintype.sum_equiv (order z) _ _ (fun k ↦ by simp)
  -- measurability and integrability
  have hlabm : Measurable (fun z ↦ code (lab z)) :=
    hcode.comp (measurable_pi_iff.mpr fun k ↦ measurable_snd.comp
      (learningRun_record_measurable C.run k))
  have hcodei : Integrable (fun z ↦ code (lab z)) C.run.data.μ :=
    Integrable.of_bound hlabm.aestronglyMeasurable BC
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (bounded _).1]; exact (bounded _).2)
  have hGm : MeasurableSet G := (learningRun_good_spec C.run).1
  have hGc : C.run.data.μ.real Gᶜ ≤ ε := (learningRun_good_spec C.run).2.2
  have hε : 0 ≤ ε := measureReal_nonneg.trans hGc
  have hA (j : Fin d) : MeasurableSet {z | K j z < c - Δ} :=
    measurableSet_lt (hK j) measurable_const
  have hB (j : Fin d) : MeasurableSet {z | K j z ≤ c + Δ} :=
    measurableSet_le (hK j) measurable_const
  have hE0 : 0 ≤ C.run.error := learningRun_error_nonneg C.run
  have hEw0 : 0 ≤ Ew := by
    have h1 : 0 ≤ 1 - Real.exp (-γ * D) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    have := Real.exp_pos (-γ * D)
    positivity
  have hΔ0 : 0 ≤ Δ := by
    have : 0 ≤ 2 * C.run.error / e0 := div_nonneg (by linarith) he0pos.le
    have : 0 ≤ (η + 2 * C.run.error / e0) / κ := div_nonneg (by linarith) hκ.le
    linarith
  have hLKΔ : 0 ≤ (d : ℝ) * (LK * Δ) := by
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · simp [h0]
    · have hLK : 0 ≤ LK := by
        have := (measureReal_nonneg).trans (density ⟨0, hpos⟩ 0 1 zero_le_one)
        linarith
      exact mul_nonneg (Nat.cast_nonneg d) (mul_nonneg hLK hΔ0)
  -- each detail's band: F(c)-L_KΔ ≤ P(K<c-Δ) and P(K≤c+Δ) ≤ F(c)+L_KΔ
  have hlowA (j : Fin d) : F c - LK * Δ ≤ C.run.data.μ.real {z | K j z < c - Δ} := by
    have hlo : C.run.data.μ.real {z | K j z ≤ c} ≤
        C.run.data.μ.real {z | K j z < c - Δ} + C.run.data.μ.real {z | K j z ∈ Icc (c - Δ) c} := by
      refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
      intro z hz
      by_cases h : K j z < c - Δ
      · exact Or.inl h
      · exact Or.inr ⟨not_lt.mp h, hz⟩
    have hd1 := density j (c - Δ) c (by linarith)
    rw [law j] at hlo
    rw [show c - (c - Δ) = Δ by ring] at hd1
    linarith
  have hhighB (j : Fin d) : C.run.data.μ.real {z | K j z ≤ c + Δ} ≤ F c + LK * Δ := by
    have hhi : C.run.data.μ.real {z | K j z ≤ c + Δ} ≤
        C.run.data.μ.real {z | K j z ≤ c} + C.run.data.μ.real {z | K j z ∈ Icc c (c + Δ)} := by
      refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
      intro z hz
      by_cases h : K j z ≤ c
      · exact Or.inl h
      · exact Or.inr ⟨(not_le.mp h).le, hz⟩
    have hd2 := density j c (c + Δ) (by linarith)
    rw [law j] at hhi
    rw [show c + Δ - c = Δ by ring] at hd2
    linarith
  -- the lower estimate: the code counts at least the details below the band, on the event
  have hlower : (∑ j : Fin d, (F c - LK * Δ - ε)) ≤ ∫ z, code (lab z) ∂C.run.data.μ := by
    have hint : ∫ z, ∑ j : Fin d, ({z | K j z < c - Δ} ∩ G).indicator 1 z ∂C.run.data.μ =
        ∑ j : Fin d, C.run.data.μ.real ({z | K j z < c - Δ} ∩ G) := by
      rw [integral_finsetSum _ (fun j _ ↦ (integrable_const 1).indicator ((hA j).inter hGm))]
      exact Finset.sum_congr rfl fun j _ ↦ integral_indicator_one ((hA j).inter hGm)
    have hmono : ∫ z, ∑ j : Fin d, ({z | K j z < c - Δ} ∩ G).indicator 1 z ∂C.run.data.μ ≤
        ∫ z, code (lab z) ∂C.run.data.μ := by
      refine integral_mono (integrable_finsetSum _
        (fun j _ ↦ (integrable_const 1).indicator ((hA j).inter hGm))) hcodei (fun z ↦ ?_)
      by_cases hz : z ∈ G
      · rw [hclean z hz]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hj : K j z < c - Δ
        · rw [indicator_of_mem (show z ∈ {z | K j z < c - Δ} ∩ G from ⟨hj, hz⟩),
            horig z hz j hj, ite_eq_left rfl]
          simp
        · rw [indicator_of_notMem (fun h ↦ hj h.1)]; split_ifs <;> norm_num
      · rw [Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (fun h ↦ hz h.2) _]
        exact (bounded _).1
    rw [hint] at hmono
    refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) hmono
    have hcov : C.run.data.μ.real {z | K j z < c - Δ} ≤
        C.run.data.μ.real ({z | K j z < c - Δ} ∩ G) + C.run.data.μ.real Gᶜ := by
      refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
      intro z hz
      by_cases hg : z ∈ G
      · exact Or.inl ⟨hz, hg⟩
      · exact Or.inr hg
    linarith [hlowA j]
  -- the upper estimate: on the event at most the details up to the band, off it at most B_C
  have hupper : ∫ z, code (lab z) ∂C.run.data.μ ≤ (∑ j : Fin d, (F c + LK * Δ)) + BC * ε := by
    have hI1 : Integrable (fun z ↦ ∑ j : Fin d, {z | K j z ≤ c + Δ}.indicator (1 : Ω → ℝ) z)
        C.run.data.μ :=
      integrable_finsetSum _ (fun j _ ↦ (integrable_const 1).indicator (hB j))
    have hI2 : Integrable (fun z ↦ BC * Gᶜ.indicator (1 : Ω → ℝ) z) C.run.data.μ :=
      ((integrable_const 1).indicator hGm.compl).const_mul BC
    have hint : ∫ z, ((∑ j : Fin d, {z | K j z ≤ c + Δ}.indicator 1 z) +
        BC * Gᶜ.indicator 1 z) ∂C.run.data.μ =
        (∑ j : Fin d, C.run.data.μ.real {z | K j z ≤ c + Δ}) + BC * C.run.data.μ.real Gᶜ := by
      rw [integral_add hI1 hI2,
        integral_finsetSum _ (fun j _ ↦ (integrable_const 1).indicator (hB j)),
        integral_const_mul, integral_indicator_one hGm.compl]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ integral_indicator_one (hB j)
    have hmono : ∫ z, code (lab z) ∂C.run.data.μ ≤
        ∫ z, ((∑ j : Fin d, {z | K j z ≤ c + Δ}.indicator 1 z) +
          BC * Gᶜ.indicator 1 z) ∂C.run.data.μ := by
      refine integral_mono hcodei (hI1.add hI2) (fun z ↦ ?_)
      by_cases hz : z ∈ G
      · rw [hclean z hz, indicator_of_notMem (show z ∉ Gᶜ from fun h ↦ h hz), mul_zero, add_zero]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hj : K j z ≤ c + Δ
        · rw [indicator_of_mem (show z ∈ {z | K j z ≤ c + Δ} from hj)]
          split_ifs <;> norm_num
        · rw [indicator_of_notMem (show z ∉ {z | K j z ≤ c + Δ} from hj)]
          have hr := hrepl z hz j (lt_of_not_ge hj)
          have hno : lab z ((order z).symm j) ≠ .inl (orig j) := by
            rw [hr]; exact fun h ↦ hne j (Sum.inl_injective h).symm
          simp [hno]
      · rw [indicator_of_mem (show z ∈ Gᶜ from hz)]
        have : 0 ≤ ∑ j : Fin d, {z | K j z ≤ c + Δ}.indicator (1 : Ω → ℝ) z :=
          Finset.sum_nonneg fun j _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
        have := (bounded (lab z)).2
        simp only [Pi.one_apply, mul_one]
        linarith
    rw [hint] at hmono
    refine hmono.trans ?_
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hhighB j
    have h2 := mul_le_mul_of_nonneg_left hGc ((Nat.cast_nonneg d).trans hBC)
    linarith
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlower hupper
  have hdε : (d : ℝ) * ε ≤ BC * ε := mul_le_mul_of_nonneg_right hBC hε
  change |(∫ z, code (lab z) ∂C.run.data.μ) - d * F c| ≤ 2 * d * LK * Δ + BC * ε
  rw [abs_le]
  constructor <;> nlinarith

/-- 05.15 (15.1)–(15.5), set-size ordering, for any case of noise: two runs for a small and a
large set, each with clause 4's own conditions at the same resource parameters ρ, Δ, B, xe and
comparison level need. If the reference decrement exceeds the two failure allowances, the actual
probability of a correct native same/change report is strictly higher for the small set; the
formula 1/2 + min(n,K)/(2n) itself never increases with the set size. At the constant case this
theorem is `result_05_15_clause_5_full`. -/
theorem result_05_15_clause_5_full_general (CS CL : NoiseLearning Ω N n T Λ J 𝒩) {MS ML : ℕ}
    (hMS : 0 < MS) (hML : 0 < ML) {need ρ Δ B xe : ℝ}
    (objS : Fin MS → Fin N) (kS : ℕ) (sameS changedS : Fin N) (hscS : sameS ≠ changedS)
    (changeS : Set Ω) (locS : Ω → Fin MS) (pS US : Ω → ℝ) (testS : ℝ)
    (hchangeS : MeasurableSet changeS) (hlocS : ∀ j, MeasurableSet {z | locS z = j})
    (havailS : ∀ j, MeasurableSet {z | need ≤ CS.run.refAct z (objS j) testS})
    (balancedS : CS.run.data.μ.real changeS = 1 / 2)
    (uniformS : ∀ j, CS.run.data.μ.real (changeS ∩ {z | locS z = j} ∩
        {z | need ≤ CS.run.refAct z (objS j) testS}) =
      CS.run.data.μ.real {z | need ≤ CS.run.refAct z (objS j) testS} / (2 * MS))
    (certifiedS : ∀ z, (Finset.univ.filter (fun j ↦ need ≤ CS.run.refAct z (objS j)
        testS)).card = min MS (zeroFloorCount CS.experiment.data.data.activity.ν ρ Δ B xe
        (need + CS.run.control.error)))
    (changedRouteS : ∀ z ∈ CS.run.good, z ∈ changeS →
      need ≤ CS.run.refAct z (objS (locS z)) testS →
        LearningTargetWindow CS.run z changedS (pS z) (US z))
    (sameRouteS : ∀ z ∈ CS.run.good,
      (z ∉ changeS ∨ CS.run.refAct z (objS (locS z)) testS < need) →
      LearningTargetWindow CS.run z sameS (pS z) (US z))
    (releaseS : ∀ z ∈ CS.run.good,
      pS z ≤ (CS.run.schedule z).release kS ∧ (CS.run.schedule z).release kS ≤ US z)
    (objL : Fin ML → Fin N) (kL : ℕ) (sameL changedL : Fin N) (hscL : sameL ≠ changedL)
    (changeL : Set Ω) (locL : Ω → Fin ML) (pL UL : Ω → ℝ) (testL : ℝ)
    (hchangeL : MeasurableSet changeL) (hlocL : ∀ j, MeasurableSet {z | locL z = j})
    (havailL : ∀ j, MeasurableSet {z | need ≤ CL.run.refAct z (objL j) testL})
    (balancedL : CL.run.data.μ.real changeL = 1 / 2)
    (uniformL : ∀ j, CL.run.data.μ.real (changeL ∩ {z | locL z = j} ∩
        {z | need ≤ CL.run.refAct z (objL j) testL}) =
      CL.run.data.μ.real {z | need ≤ CL.run.refAct z (objL j) testL} / (2 * ML))
    (certifiedL : ∀ z, (Finset.univ.filter (fun j ↦ need ≤ CL.run.refAct z (objL j)
        testL)).card = min ML (zeroFloorCount CL.experiment.data.data.activity.ν ρ Δ B xe
        (need + CL.run.control.error)))
    (changedRouteL : ∀ z ∈ CL.run.good, z ∈ changeL →
      need ≤ CL.run.refAct z (objL (locL z)) testL →
        LearningTargetWindow CL.run z changedL (pL z) (UL z))
    (sameRouteL : ∀ z ∈ CL.run.good,
      (z ∉ changeL ∨ CL.run.refAct z (objL (locL z)) testL < need) →
      LearningTargetWindow CL.run z sameL (pL z) (UL z))
    (releaseL : ∀ z ∈ CL.run.good,
      pL z ≤ (CL.run.schedule z).release kL ∧ (CL.run.schedule z).release kL ≤ UL z)
    (hdecrement : CS.run.control.failure + CL.run.control.failure <
      (1 / 2 + ((min MS (zeroFloorCount CS.experiment.data.data.activity.ν ρ Δ B xe
        (need + CS.run.control.error)) : ℕ) : ℝ) / (2 * MS)) -
      (1 / 2 + ((min ML (zeroFloorCount CL.experiment.data.data.activity.ν ρ Δ B xe
        (need + CL.run.control.error)) : ℕ) : ℝ) / (2 * ML))) :
    (∀ K a b : ℕ, 0 < a → a ≤ b →
      1/2 + (min b K : ℝ)/(2*b) ≤ 1/2 + (min a K : ℝ)/(2*a) ∧
      (0 < K → K < b → a < b → 1/2 + (min b K : ℝ)/(2*b) < 1/2 + (min a K : ℝ)/(2*a))) ∧
    CL.run.data.μ.real {z | (CL.run.record kL z).2 =
        .inl (if z ∈ changeL then changedL else sameL)} <
      CS.run.data.μ.real {z | (CS.run.record kS z).2 =
        .inl (if z ∈ changeS then changedS else sameS)} := by
  refine ⟨fun K a b ha hab ↦ changeAccuracy_order K a b ha hab, ?_⟩
  have hs := result_05_15_clause_4_general CS hMS objS kS sameS changedS hscS changeS locS pS US
    hchangeS hlocS havailS balancedS uniformS certifiedS changedRouteS sameRouteS releaseS
  have hl := result_05_15_clause_4_general CL hML objL kL sameL changedL hscL changeL locL pL UL
    hchangeL hlocL havailL balancedL uniformL certifiedL changedRouteL sameRouteL releaseL
  have h1 := (abs_le.mp hs).1
  have h2 := (abs_le.mp hl).2
  linarith

/-- 05.18 (18.6)–(18.8), strict loss, for any case of noise: two runs at the smaller and larger
overlap (pools PL, PH), each with clause 4's own conditions for the same tested set, item inputs
and comparison levels. If the reference probe loss exceeds the two failure allowances, the actual
probability of a correct native probe response is strictly lower at the larger overlap. At the
constant case this theorem is `result_05_18_clause_5_full`. -/
theorem result_05_18_clause_5_full_general (CL CH : NoiseLearning Ω N n T Λ J 𝒩)
    (tested : Finset (Fin N)) (input need : Fin N → ℝ)
    (kL : ℕ) (matchingL nonmatchingL : Fin N) (hmnL : matchingL ≠ nonmatchingL)
    (nonmatchL : Set Ω) (probeL : Ω → Fin N) (xsL : Fin N → ℝ) (pL UL : Ω → ℝ)
    {PL LL δL E0L t0L tpL : ℝ}
    (rootL : ∀ i ∈ tested, xsL i = input i / PL - CL.experiment.data.data.activity.g)
    (h0L : 0 ≤ t0L) (htpL : t0L ≤ tpL) (hHL : tpL ≤ CL.horizon) (hL0L : 0 ≤ LL)
    (hL1L : LL < 1)
    (startNearL : ∀ z ∈ CL.run.good, ∀ i, |CL.run.refAct z i t0L - xsL i| ≤ E0L)
    (contractionL : ∀ z ∈ CL.run.good, ∀ s ∈ Icc t0L tpL, ∀ B,
      (∀ j, |CL.run.refAct z j s - xsL j| ≤ B) →
        ∀ i, |(CL.reference z).target i s - xsL i| ≤ LL * B + δL)
    (marginsL : ∀ i ∈ tested, δL / (1 - LL) + (E0L - δL / (1 - LL)) *
      Real.exp (-(CL.experiment.data.data.activity.ν * (1 - LL)) * (tpL - t0L)) <
        |xsL i - need i|)
    (hnonmatchL : MeasurableSet nonmatchL) (hprobeL : ∀ i, MeasurableSet {z | probeL z = i})
    (probeTestedL : ∀ z, probeL z ∈ tested)
    (balancedL : CL.run.data.μ.real nonmatchL = 1 / 2)
    (uniformProbeL : ∀ i ∈ tested,
      CL.run.data.μ.real (nonmatchL ∩ {z | probeL z = i}) = 1 / (2 * tested.card))
    (changedRouteL : ∀ z ∈ CL.run.good, z ∈ nonmatchL →
      need (probeL z) ≤ CL.run.refAct z (probeL z) tpL →
        LearningTargetWindow CL.run z nonmatchingL (pL z) (UL z))
    (sameRouteL : ∀ z ∈ CL.run.good,
      (z ∉ nonmatchL ∨ CL.run.refAct z (probeL z) tpL < need (probeL z)) →
      LearningTargetWindow CL.run z matchingL (pL z) (UL z))
    (releaseL : ∀ z ∈ CL.run.good,
      pL z ≤ (CL.run.schedule z).release kL ∧ (CL.run.schedule z).release kL ≤ UL z)
    (kH : ℕ) (matchingH nonmatchingH : Fin N) (hmnH : matchingH ≠ nonmatchingH)
    (nonmatchH : Set Ω) (probeH : Ω → Fin N) (xsH : Fin N → ℝ) (pH UH : Ω → ℝ)
    {PH LH δH E0H t0H tpH : ℝ}
    (rootH : ∀ i ∈ tested, xsH i = input i / PH - CH.experiment.data.data.activity.g)
    (h0H : 0 ≤ t0H) (htpH : t0H ≤ tpH) (hHH : tpH ≤ CH.horizon) (hL0H : 0 ≤ LH)
    (hL1H : LH < 1)
    (startNearH : ∀ z ∈ CH.run.good, ∀ i, |CH.run.refAct z i t0H - xsH i| ≤ E0H)
    (contractionH : ∀ z ∈ CH.run.good, ∀ s ∈ Icc t0H tpH, ∀ B,
      (∀ j, |CH.run.refAct z j s - xsH j| ≤ B) →
        ∀ i, |(CH.reference z).target i s - xsH i| ≤ LH * B + δH)
    (marginsH : ∀ i ∈ tested, δH / (1 - LH) + (E0H - δH / (1 - LH)) *
      Real.exp (-(CH.experiment.data.data.activity.ν * (1 - LH)) * (tpH - t0H)) <
        |xsH i - need i|)
    (hnonmatchH : MeasurableSet nonmatchH) (hprobeH : ∀ i, MeasurableSet {z | probeH z = i})
    (probeTestedH : ∀ z, probeH z ∈ tested)
    (balancedH : CH.run.data.μ.real nonmatchH = 1 / 2)
    (uniformProbeH : ∀ i ∈ tested,
      CH.run.data.μ.real (nonmatchH ∩ {z | probeH z = i}) = 1 / (2 * tested.card))
    (changedRouteH : ∀ z ∈ CH.run.good, z ∈ nonmatchH →
      need (probeH z) ≤ CH.run.refAct z (probeH z) tpH →
        LearningTargetWindow CH.run z nonmatchingH (pH z) (UH z))
    (sameRouteH : ∀ z ∈ CH.run.good,
      (z ∉ nonmatchH ∨ CH.run.refAct z (probeH z) tpH < need (probeH z)) →
      LearningTargetWindow CH.run z matchingH (pH z) (UH z))
    (releaseH : ∀ z ∈ CH.run.good,
      pH z ≤ (CH.run.schedule z).release kH ∧ (CH.run.schedule z).release kH ≤ UH z)
    (hloss : CL.run.control.failure + CH.run.control.failure <
      (1 / 2 + ((tested.filter (fun i ↦ need i ≤ input i / PL -
        CL.experiment.data.data.activity.g)).card : ℝ) / (2 * tested.card)) -
      (1 / 2 + ((tested.filter (fun i ↦ need i ≤ input i / PH -
        CH.experiment.data.data.activity.g)).card : ℝ) / (2 * tested.card))) :
    CH.run.data.μ.real {z | (CH.run.record kH z).2 =
        .inl (if z ∈ nonmatchH then nonmatchingH else matchingH)} <
      CL.run.data.μ.real {z | (CL.run.record kL z).2 =
        .inl (if z ∈ nonmatchL then nonmatchingL else matchingL)} := by
  have hl := result_05_18_clause_4_general CL kL tested matchingL nonmatchingL hmnL nonmatchL probeL
    input need xsL pL UL rootL h0L htpL hHL hL0L hL1L startNearL contractionL marginsL hnonmatchL
    hprobeL probeTestedL balancedL uniformProbeL changedRouteL sameRouteL releaseL
  have hh := result_05_18_clause_4_general CH kH tested matchingH nonmatchingH hmnH nonmatchH probeH
    input need xsH pH UH rootH h0H htpH hHH hL0H hL1H startNearH contractionH marginsH hnonmatchH
    hprobeH probeTestedH balancedH uniformProbeH changedRouteH sameRouteH releaseH
  have h1 := (abs_le.mp hl).1
  have h2 := (abs_le.mp hh).2
  linarith

/-- 05.17 (17.1)–(17.5), recency, delay and durable preservation, for any case of noise: two runs
at a shorter and a longer filled delay DE ≤ DL of one mind (the same rate), each with clause 4's
own conditions for the same word, list and encoding. The reference recall b+(1-b)F(D) never rises
with the delay and falls by exactly 1-b when the delay crosses the availability cutoff; each
actual recall probability is within its failure allowance of it; at a crossing with 1-b above both
allowances the actual recall strictly falls; with no transient availability left the late recall
stays within its allowance of the durable baseline b. At the constant case this theorem is
`result_05_17_clause_1_full`. -/
theorem result_05_17_clause_1_full_general (CE CL : NoiseLearning Ω N n T Λ J 𝒩) {DE DL : ℝ}
    (w o : Fin N) {L j : ℕ} (hj : 1 ≤ j ∧ j ≤ L) {sp Te h tw need b ra rb : ℝ} (hsp : 0 ≤ sp)
    (hTe : 0 ≤ Te) (hh : 0 ≤ h) (hDEL : DE ≤ DL)
    (sameMind : CL.experiment.data.data.activity.ν = CE.experiment.data.data.activity.ν)
    (kE : ℕ) (hDE : 0 ≤ DE)
    (hHE : ((L : ℝ) - 1) * sp + Te + DE + h ≤ CE.horizon)
    (durableE : Set Ω) (durableLawE : CE.run.data.μ.real durableE = b)
    (hstartE : ∀ z ∈ CE.run.good, (CE.reference z).start.val (.inr (.inl w)) = 0)
    (hencodeE : ∀ z ∈ CE.run.good, ∀ s ∈ Ioc (((j : ℝ) - 1) * sp) (((j : ℝ) - 1) * sp + Te),
      (CE.reference z).target w s = tw)
    (hbeforeE : ∀ z ∈ CE.run.good, ∀ s ∈ Ioc 0 (((j : ℝ) - 1) * sp),
      (1 - CE.experiment.data.data.activity.g) * assembledInputs
        CE.experiment.data.toPhysicalNoiseData.data ((CE.reference z).input s)
        ((CE.reference z).mode s) ((CE.reference z).path.IccExtend CE.horizon.coe_nonneg s) w ≤
      CE.experiment.data.data.activity.g * (CE.experiment.data.data.activity.σ +
        ∑ l ∈ Finset.univ.erase w, assembledInputs CE.experiment.data.toPhysicalNoiseData.data
          ((CE.reference z).input s) ((CE.reference z).mode s)
          ((CE.reference z).path.IccExtend CE.horizon.coe_nonneg s) l))
    (hafterE : ∀ z ∈ CE.run.good, ∀ s ∈ Ioc (((j : ℝ) - 1) * sp + Te)
        (((L : ℝ) - 1) * sp + Te + DE + h),
      (1 - CE.experiment.data.data.activity.g) * assembledInputs
        CE.experiment.data.toPhysicalNoiseData.data ((CE.reference z).input s)
        ((CE.reference z).mode s) ((CE.reference z).path.IccExtend CE.horizon.coe_nonneg s) w ≤
      CE.experiment.data.data.activity.g * (CE.experiment.data.data.activity.σ +
        ∑ l ∈ Finset.univ.erase w, assembledInputs CE.experiment.data.toPhysicalNoiseData.data
          ((CE.reference z).input s) ((CE.reference z).mode s)
          ((CE.reference z).path.IccExtend CE.horizon.coe_nonneg s) l))
    (pE UE : Ω → ℝ)
    (recallRouteE : ∀ z ∈ CE.run.good, (z ∈ durableE ∨
        need ≤ CE.run.refAct z w (((L : ℝ) - 1) * sp + Te + DE + h)) →
      LearningTargetWindow CE.run z o (pE z) (UE z))
    (releaseE : ∀ z ∈ CE.run.good, (z ∈ durableE ∨
        need ≤ CE.run.refAct z w (((L : ℝ) - 1) * sp + Te + DE + h)) →
      ra ≤ pE z ∧ pE z ≤ (CE.run.schedule z).release kE ∧
        (CE.run.schedule z).release kE ≤ UE z ∧ UE z ≤ rb)
    (noRecallE : ∀ z ∈ CE.run.good, z ∉ durableE →
      CE.run.refAct z w (((L : ℝ) - 1) * sp + Te + DE + h) < need →
        LearningExclusion CE.run z o ra rb)
    (kL : ℕ) (hDL : 0 ≤ DL)
    (hHL : ((L : ℝ) - 1) * sp + Te + DL + h ≤ CL.horizon)
    (durableL : Set Ω) (durableLawL : CL.run.data.μ.real durableL = b)
    (hstartL : ∀ z ∈ CL.run.good, (CL.reference z).start.val (.inr (.inl w)) = 0)
    (hencodeL : ∀ z ∈ CL.run.good, ∀ s ∈ Ioc (((j : ℝ) - 1) * sp) (((j : ℝ) - 1) * sp + Te),
      (CL.reference z).target w s = tw)
    (hbeforeL : ∀ z ∈ CL.run.good, ∀ s ∈ Ioc 0 (((j : ℝ) - 1) * sp),
      (1 - CL.experiment.data.data.activity.g) * assembledInputs
        CL.experiment.data.toPhysicalNoiseData.data ((CL.reference z).input s)
        ((CL.reference z).mode s) ((CL.reference z).path.IccExtend CL.horizon.coe_nonneg s) w ≤
      CL.experiment.data.data.activity.g * (CL.experiment.data.data.activity.σ +
        ∑ l ∈ Finset.univ.erase w, assembledInputs CL.experiment.data.toPhysicalNoiseData.data
          ((CL.reference z).input s) ((CL.reference z).mode s)
          ((CL.reference z).path.IccExtend CL.horizon.coe_nonneg s) l))
    (hafterL : ∀ z ∈ CL.run.good, ∀ s ∈ Ioc (((j : ℝ) - 1) * sp + Te)
        (((L : ℝ) - 1) * sp + Te + DL + h),
      (1 - CL.experiment.data.data.activity.g) * assembledInputs
        CL.experiment.data.toPhysicalNoiseData.data ((CL.reference z).input s)
        ((CL.reference z).mode s) ((CL.reference z).path.IccExtend CL.horizon.coe_nonneg s) w ≤
      CL.experiment.data.data.activity.g * (CL.experiment.data.data.activity.σ +
        ∑ l ∈ Finset.univ.erase w, assembledInputs CL.experiment.data.toPhysicalNoiseData.data
          ((CL.reference z).input s) ((CL.reference z).mode s)
          ((CL.reference z).path.IccExtend CL.horizon.coe_nonneg s) l))
    (pL UL : Ω → ℝ)
    (recallRouteL : ∀ z ∈ CL.run.good, (z ∈ durableL ∨
        need ≤ CL.run.refAct z w (((L : ℝ) - 1) * sp + Te + DL + h)) →
      LearningTargetWindow CL.run z o (pL z) (UL z))
    (releaseL : ∀ z ∈ CL.run.good, (z ∈ durableL ∨
        need ≤ CL.run.refAct z w (((L : ℝ) - 1) * sp + Te + DL + h)) →
      ra ≤ pL z ∧ pL z ≤ (CL.run.schedule z).release kL ∧
        (CL.run.schedule z).release kL ≤ UL z ∧ UL z ≤ rb)
    (noRecallL : ∀ z ∈ CL.run.good, z ∉ durableL →
      CL.run.refAct z w (((L : ℝ) - 1) * sp + Te + DL + h) < need →
        LearningExclusion CL.run z o ra rb)
 :
    let ν := CE.experiment.data.data.activity.ν
    let F := fun D : ℝ ↦ if need ≤ tw * (1 - Real.exp (-ν * Te)) *
      Real.exp (-ν * (((L : ℝ) - j) * sp + D + h)) then (1 : ℝ) else 0
    let recE := CE.run.data.μ.real {z | ∃ k', z ∈ CE.run.act k' o ra rb}
    let recL := CL.run.data.μ.real {z | ∃ k', z ∈ CL.run.act k' o ra rb}
    (0 ≤ tw * (1 - Real.exp (-ν * Te)) → F DL ≤ F DE ∧ b + (1 - b) * F DL ≤ b + (1 - b) * F DE) ∧
    (F DE = 1 → F DL = 0 → (b + (1 - b) * F DE) - (b + (1 - b) * F DL) = 1 - b) ∧
    |recE - (b + (1 - b) * F DE)| ≤ CE.run.control.failure ∧
    |recL - (b + (1 - b) * F DL)| ≤ CL.run.control.failure ∧
    (F DE = 1 → F DL = 0 → CE.run.control.failure + CL.run.control.failure < 1 - b → recL < recE) ∧
    (F DL = 0 → |recL - b| ≤ CL.run.control.failure) := by
  intro ν F recE recL
  have hE := result_05_17_clause_4_general CE w o kE hj hsp hTe hDE hh hHE durableE durableLawE
    hstartE hencodeE hbeforeE hafterE pE UE recallRouteE releaseE noRecallE
  have hL := result_05_17_clause_4_general CL w o kL hj hsp hTe hDL hh hHL durableL durableLawL
    hstartL hencodeL hbeforeL hafterL pL UL recallRouteL releaseL noRecallL
  rw [sameMind] at hL
  have hν : 0 < ν := CE.experiment.data.data.activity.ν_pos
  refine ⟨?_, ?_, hE, hL, ?_, ?_⟩
  · intro hA
    have hFle : F DL ≤ F DE := by
      simp only [F]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso
        apply h2
        refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hA)
        exact Real.exp_le_exp.mpr (by nlinarith)
      · norm_num
      · exact le_rfl
    have hb : b ≤ 1 := by rw [← durableLawE]; exact measureReal_le_one
    exact ⟨hFle, by nlinarith⟩
  · intro h1 h2
    rw [h1, h2]
    ring
  · intro h1 h2 hbud
    have a1 := (abs_le.mp (show |recE - (b + (1 - b) * F DE)| ≤ CE.run.control.failure from hE)).1
    have a2 := (abs_le.mp (show |recL - (b + (1 - b) * F DL)| ≤ CL.run.control.failure from hL)).2
    rw [h1] at a1
    rw [h2] at a2
    linarith
  · intro h2
    have := (show |recL - (b + (1 - b) * F DL)| ≤ CL.run.control.failure from hL)
    rw [h2, mul_zero, add_zero] at this
    exact this

/-- 05.23 (23.6)–(23.7): on the corridor event, native slots each released inside the target
window of a reference label record exactly those labels. -/
theorem learningRun_slots_record (C : LearningRun Ω N n T Λ J 𝒩) {m : ℕ} (slot : Fin m → ℕ)
    (lab : Ω → Fin m → Fin N) (p U : Ω → Fin m → ℝ)
    (route : ∀ z ∈ C.good, ∀ j, LearningTargetWindow C z (lab z j) (p z j) (U z j))
    (release : ∀ z ∈ C.good, ∀ j,
      p z j ≤ (C.schedule z).release (slot j) ∧ (C.schedule z).release (slot j) ≤ U z j) :
    ∀ z ∈ C.good, (fun j ↦ (C.record (slot j) z).2) = fun j ↦ .inl (lab z j) := fun z hz ↦
  funext fun j ↦ (learningRun_window_at C z hz (slot j) (lab z j) (route z hz j).margins
    (release z hz j)).1

/-- 05.23 (23.6)–(23.8), unchanged high rating, for any case of noise: the shocking memory's two
rating answers are native acts at slots released inside the target windows of reference labels
whose rating is the high category average bH on every draw of the corridor event; the actual
expected rating of the native record is then within 6·eps of bH. At the constant case this
theorem is `result_05_23_clause_5_full`. -/
theorem result_05_23_clause_5_full_general (C : NoiseLearning Ω N n T Λ J 𝒩) (slot : Fin 2 → ℕ)
    (lab : Ω → Fin 2 → Fin N) (p U : Ω → Fin 2 → ℝ) (rating : Ω → (Fin 2 → Fin N ⊕ Unit) → ℝ)
    {bH : ℝ} (ratingScale : ∀ z v, rating z v ∈ Icc 1 7) (hbH : bH ∈ Icc (1 : ℝ) 7)
    (actualUI : Integrable (fun z ↦ rating z (fun j ↦ (C.run.record (slot j) z).2)) C.run.data.μ)
    (route : ∀ z ∈ C.run.good, ∀ j, LearningTargetWindow C.run z (lab z j) (p z j) (U z j))
    (release : ∀ z ∈ C.run.good, ∀ j,
      p z j ≤ (C.run.schedule z).release (slot j) ∧ (C.run.schedule z).release (slot j) ≤ U z j)
    (unchangedHigh : ∀ z ∈ C.run.good, rating z (fun j ↦ .inl (lab z j)) = bH) :
    |(∫ z, rating z (fun j ↦ (C.run.record (slot j) z).2) ∂C.run.data.μ) - bH| ≤
      6 * C.run.control.failure := by
  have hspec := learningRun_good_spec C.run
  have hrec := learningRun_slots_record C.run slot lab p U route release
  have hon (z : Ω) (hz : z ∈ C.run.good) :
      rating z (fun j ↦ (C.run.record (slot j) z).2) = bH := by
    rw [hrec z hz]; exact unchangedHigh z hz
  have hint1 := actualUI.sub (integrable_const bH)
  have hint2 := (integrable_const bH).sub actualUI
  have l1 := bounded_read_gap C.run.data.μ C.run.good hspec.1 _ hint1 (gap := 0) le_rfl
    (by norm_num : (0 : ℝ) ≤ 6) hspec.2.2 (fun z hz ↦ by simp [hon z hz]) (fun z _ ↦ by
      have := (ratingScale z (fun j ↦ (C.run.record (slot j) z).2)).1
      simp only [Pi.sub_apply]
      linarith [hbH.2])
  have l2 := bounded_read_gap C.run.data.μ C.run.good hspec.1 _ hint2 (gap := 0) le_rfl
    (by norm_num : (0 : ℝ) ≤ 6) hspec.2.2 (fun z hz ↦ by simp [hon z hz]) (fun z _ ↦ by
      have := (ratingScale z (fun j ↦ (C.run.record (slot j) z).2)).2
      simp only [Pi.sub_apply]
      linarith [hbH.1])
  simp only [Pi.sub_apply] at l1 l2
  rw [integral_sub actualUI (integrable_const bH)] at l1
  rw [integral_sub (integrable_const bH) actualUI] at l2
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at l1 l2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- 05.23 (23.6)–(23.8), the belief gap, for any case of noise: the shocking (high) and everyday
(low) memories' rating answers are native acts at slots released inside the target windows of
reference labels whose ratings differ by at least bH-bL>0 on every draw of the corridor event;
the actual expected rating gap is then at least (bH-bL)(1-eps)-6eps, strictly positive when
eps<(bH-bL)/(6+bH-bL). At the constant case this theorem is `result_05_23_clause_4_full`. -/
theorem result_05_23_clause_4_full_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    (slotH slotL : Fin 2 → ℕ) (labH labL : Ω → Fin 2 → Fin N) (pH UH pL UL : Ω → Fin 2 → ℝ)
    (rating : Ω → (Fin 2 → Fin N ⊕ Unit) → ℝ) {bH bL : ℝ} (hgap : bL < bH)
    (ratingScale : ∀ z v, rating z v ∈ Icc 1 7)
    (highUI : Integrable (fun z ↦ rating z (fun j ↦ (C.run.record (slotH j) z).2)) C.run.data.μ)
    (lowUI : Integrable (fun z ↦ rating z (fun j ↦ (C.run.record (slotL j) z).2)) C.run.data.μ)
    (hprob : C.run.control.failure < (bH - bL) / (6 + (bH - bL)))
    (routeH : ∀ z ∈ C.run.good, ∀ j, LearningTargetWindow C.run z (labH z j) (pH z j) (UH z j))
    (releaseH : ∀ z ∈ C.run.good, ∀ j,
      pH z j ≤ (C.run.schedule z).release (slotH j) ∧ (C.run.schedule z).release (slotH j) ≤ UH z j)
    (routeL : ∀ z ∈ C.run.good, ∀ j, LearningTargetWindow C.run z (labL z j) (pL z j) (UL z j))
    (releaseL : ∀ z ∈ C.run.good, ∀ j,
      pL z j ≤ (C.run.schedule z).release (slotL j) ∧ (C.run.schedule z).release (slotL j) ≤ UL z j)
    (separation : ∀ z ∈ C.run.good,
      bH - bL ≤ rating z (fun j ↦ .inl (labH z j)) - rating z (fun j ↦ .inl (labL z j))) :
    (bH - bL) * (1 - C.run.control.failure) - 6 * C.run.control.failure ≤
      (∫ z, rating z (fun j ↦ (C.run.record (slotH j) z).2) ∂C.run.data.μ) -
        (∫ z, rating z (fun j ↦ (C.run.record (slotL j) z).2) ∂C.run.data.μ) ∧
    0 < (bH - bL) * (1 - C.run.control.failure) - 6 * C.run.control.failure := by
  have hspec := learningRun_good_spec C.run
  have hrecH := learningRun_slots_record C.run slotH labH pH UH routeH releaseH
  have hrecL := learningRun_slots_record C.run slotL labL pL UL routeL releaseL
  have hint := highUI.sub lowUI
  have l := bounded_read_gap C.run.data.μ C.run.good hspec.1 _ hint (gap := bH - bL)
    (sub_nonneg.mpr hgap.le) (by norm_num : (0 : ℝ) ≤ 6) hspec.2.2
    (fun z hz ↦ by simp only [Pi.sub_apply]; rw [hrecH z hz, hrecL z hz]; exact separation z hz)
    (fun z _ ↦ by
      have h1 := (ratingScale z (fun j ↦ (C.run.record (slotH j) z).2)).1
      have h2 := (ratingScale z (fun j ↦ (C.run.record (slotL j) z).2)).2
      simp only [Pi.sub_apply]
      linarith)
  simp only [Pi.sub_apply] at l
  rw [integral_sub highUI lowUI] at l
  refine ⟨l, ?_⟩
  have hpos : 0 < 6 + (bH - bL) := by linarith
  have h := (lt_div_iff₀ hpos).mp hprob
  nlinarith

/-- 05.16 (16.3): a read of the native record bounded in [0,B] that equals the reference's read on
the corridor event has expectation within B·eps of the reference's. -/
theorem learningRun_read_mean (C : LearningRun Ω N n T Λ J 𝒩) (fa fr : Ω → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (ha : ∀ z, fa z ∈ Icc 0 B) (hr : ∀ z, fr z ∈ Icc 0 B)
    (hai : Integrable fa C.data.μ) (hri : Integrable fr C.data.μ)
    (hon : ∀ z ∈ C.good, fa z = fr z) :
    |(∫ z, fa z ∂C.data.μ) - ∫ z, fr z ∂C.data.μ| ≤ B * C.control.failure := by
  have hspec := learningRun_good_spec C
  have l1 := bounded_read_gap C.data.μ C.good hspec.1 _ (hai.sub hri) (gap := 0) le_rfl hB
    hspec.2.2 (fun z hz ↦ by simp [hon z hz]) (fun z _ ↦ by
      simp only [Pi.sub_apply]; linarith [(ha z).1, (hr z).2])
  have l2 := bounded_read_gap C.data.μ C.good hspec.1 _ (hri.sub hai) (gap := 0) le_rfl hB
    hspec.2.2 (fun z hz ↦ by simp [hon z hz]) (fun z _ ↦ by
      simp only [Pi.sub_apply]; linarith [(ha z).2, (hr z).1])
  simp only [Pi.sub_apply] at l1 l2
  rw [integral_sub hai hri] at l1
  rw [integral_sub hri hai] at l2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- 05.16 (16.1)–(16.3), actual placements and their error, for any case of noise: master and
novice runs whose placements are native acts at slots released inside the target windows of the
reference's placement labels, with injective piece codes. On every realization the scored count
is the number of distinct pieces placed; each actual expected count is within p·eps of the
reference's; and the actual master-minus-novice difference is at least the reference difference
less p(eps_M+eps_N). At the constant case this theorem is `result_05_16_clause_6_full`. -/
theorem result_05_16_clause_6_full_general (CM CN : NoiseLearning Ω N n T Λ J 𝒩) {mM mN p : ℕ}
    (pieceM pieceN : Fin p → Fin N) (codingM : Function.Injective pieceM)
    (codingN : Function.Injective pieceN)
    (slotM : Fin mM → ℕ) (labM : Ω → Fin mM → Fin N) (pM UM : Ω → Fin mM → ℝ)
    (routeM : ∀ z ∈ CM.run.good, ∀ j,
      LearningTargetWindow CM.run z (labM z j) (pM z j) (UM z j))
    (releaseM : ∀ z ∈ CM.run.good, ∀ j,
      pM z j ≤ (CM.run.schedule z).release (slotM j) ∧
        (CM.run.schedule z).release (slotM j) ≤ UM z j)
    (actualUIM : Integrable (fun z ↦ placedCount pieceM
      (fun j ↦ (CM.run.record (slotM j) z).2)) CM.run.data.μ)
    (referenceUIM : Integrable (fun z ↦ placedCount pieceM
      (fun j ↦ (Sum.inl (labM z j) : Fin N ⊕ Unit))) CM.run.data.μ)
    (slotN : Fin mN → ℕ) (labN : Ω → Fin mN → Fin N) (pN UN : Ω → Fin mN → ℝ)
    (routeN : ∀ z ∈ CN.run.good, ∀ j,
      LearningTargetWindow CN.run z (labN z j) (pN z j) (UN z j))
    (releaseN : ∀ z ∈ CN.run.good, ∀ j,
      pN z j ≤ (CN.run.schedule z).release (slotN j) ∧
        (CN.run.schedule z).release (slotN j) ≤ UN z j)
    (actualUIN : Integrable (fun z ↦ placedCount pieceN
      (fun j ↦ (CN.run.record (slotN j) z).2)) CN.run.data.μ)
    (referenceUIN : Integrable (fun z ↦ placedCount pieceN
      (fun j ↦ (Sum.inl (labN z j) : Fin N ⊕ Unit))) CN.run.data.μ)
 :
    (∀ z, placedCount pieceM (fun j ↦ (CM.run.record (slotM j) z).2) =
      (((Finset.univ.filter (fun q ↦ reported (fun j ↦ (CM.run.record (slotM j) z).2)
        (pieceM q))).image pieceM).card : ℝ)) ∧
    (∀ z, placedCount pieceN (fun j ↦ (CN.run.record (slotN j) z).2) =
      (((Finset.univ.filter (fun q ↦ reported (fun j ↦ (CN.run.record (slotN j) z).2)
        (pieceN q))).image pieceN).card : ℝ)) ∧
    |(∫ z, placedCount pieceM (fun j ↦ (CM.run.record (slotM j) z).2) ∂CM.run.data.μ) -
      (∫ z, placedCount pieceM (fun j ↦ (Sum.inl (labM z j) : Fin N ⊕ Unit)) ∂CM.run.data.μ)| ≤
      (p : ℝ) * CM.run.control.failure ∧
    (∫ z, placedCount pieceM (fun j ↦ (Sum.inl (labM z j) : Fin N ⊕ Unit)) ∂CM.run.data.μ) -
        (∫ z, placedCount pieceN (fun j ↦ (Sum.inl (labN z j) : Fin N ⊕ Unit)) ∂CN.run.data.μ) -
        (p : ℝ) * (CM.run.control.failure + CN.run.control.failure) ≤
      (∫ z, placedCount pieceM (fun j ↦ (CM.run.record (slotM j) z).2) ∂CM.run.data.μ) -
        (∫ z, placedCount pieceN (fun j ↦ (CN.run.record (slotN j) z).2) ∂CN.run.data.μ) := by
  have hrecM := learningRun_slots_record CM.run slotM labM pM UM routeM releaseM
  have hrecN := learningRun_slots_record CN.run slotN labN pN UN routeN releaseN
  have hM := learningRun_read_mean CM.run _ _ (Nat.cast_nonneg p)
    (fun z ↦ placedCount_bounds pieceM _) (fun z ↦ placedCount_bounds pieceM _) actualUIM
    referenceUIM (fun z hz ↦ by rw [hrecM z hz])
  have hN := learningRun_read_mean CN.run _ _ (Nat.cast_nonneg p)
    (fun z ↦ placedCount_bounds pieceN _) (fun z ↦ placedCount_bounds pieceN _) actualUIN
    referenceUIN (fun z hz ↦ by rw [hrecN z hz])
  refine ⟨fun z ↦ ?_, fun z ↦ ?_, hM, ?_⟩
  · rw [Finset.card_image_of_injective _ codingM]
    simp [placedCount]
  · rw [Finset.card_image_of_injective _ codingN]
    simp [placedCount]
  · have h1 := (abs_le.mp hM).1
    have h2 := (abs_le.mp hN).2
    linarith

/-- 05.16 (16.2): THE DECODED UNION. If every placement label is a piece of the retained
configurations' union (the recall policy places only retained configurations' pieces), no piece
is placed twice (the sensed record of a completed placement excludes it), and there are at least as
many placement slots as pieces in the union, the reference count of distinct placed pieces is the
size of the union, Q = |⋃_{c retained} F_c|. -/
theorem placedCount_union {m p K : ℕ} (piece : Fin p → Fin N) (hinj : Function.Injective piece)
    (retained : Finset (Fin K)) (F : Fin K → Finset (Fin p)) (lab : Fin m → Fin N)
    (policy : ∀ j, lab j ∈ (retained.biUnion F).image piece) (fresh : Function.Injective lab)
    (complete : (retained.biUnion F).card ≤ m) :
    placedCount piece (fun j ↦ (Sum.inl (lab j) : Fin N ⊕ Unit)) = (retained.biUnion F).card := by
  classical
  set U := retained.biUnion F
  have hsub : Finset.univ.image lab ⊆ U.image piece := by
    intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
    exact policy j
  have hcard : (U.image piece).card ≤ (Finset.univ.image lab).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ fresh,
      Finset.card_univ, Fintype.card_fin]
    exact complete
  have heq : Finset.univ.image lab = U.image piece := Finset.eq_of_subset_of_card_le hsub hcard
  have hrep (q : Fin p) :
      reported (fun j ↦ (Sum.inl (lab j) : Fin N ⊕ Unit)) (piece q) ↔ q ∈ U := by
    constructor
    · rintro ⟨j, hj⟩
      have hj' : lab j = piece q := Sum.inl_injective hj
      have : piece q ∈ U.image piece := by
        rw [← heq, ← hj']; exact Finset.mem_image_of_mem _ (by simp)
      obtain ⟨q', hq', hqq⟩ := Finset.mem_image.mp this
      rwa [← hinj hqq]
    · intro hq
      have : piece q ∈ Finset.univ.image lab := by rw [heq]; exact Finset.mem_image_of_mem _ hq
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp this
      exact ⟨j, by simp only [hj]⟩
  unfold placedCount
  simp_rw [hrep]
  rw [Finset.sum_boole]
  simp

/-- 05.16 (16.1)–(16.3) with the decoded union, for any case of noise. At the constant case this
theorem is `result_05_16_clause_6_union`. -/
theorem result_05_16_clause_6_union_general (CM CN : NoiseLearning Ω N n T Λ J 𝒩)
    {mM mN p K : ℕ} (pieceM pieceN : Fin p → Fin N) (codingM : Function.Injective pieceM)
    (codingN : Function.Injective pieceN)
    (retainedM retainedN : Finset (Fin K)) (FM FN : Fin K → Finset (Fin p))
    (slotM : Fin mM → ℕ) (labM : Ω → Fin mM → Fin N) (pM UM : Ω → Fin mM → ℝ)
    (policyM : ∀ z j, labM z j ∈ (retainedM.biUnion FM).image pieceM)
    (freshM : ∀ z, Function.Injective (labM z))
    (completeM : (retainedM.biUnion FM).card ≤ mM)
    (routeM : ∀ z ∈ CM.run.good, ∀ j,
      LearningTargetWindow CM.run z (labM z j) (pM z j) (UM z j))
    (releaseM : ∀ z ∈ CM.run.good, ∀ j,
      pM z j ≤ (CM.run.schedule z).release (slotM j) ∧
        (CM.run.schedule z).release (slotM j) ≤ UM z j)
    (actualUIM : Integrable (fun z ↦ placedCount pieceM
      (fun j ↦ (CM.run.record (slotM j) z).2)) CM.run.data.μ)
    (slotN : Fin mN → ℕ) (labN : Ω → Fin mN → Fin N) (pN UN : Ω → Fin mN → ℝ)
    (policyN : ∀ z j, labN z j ∈ (retainedN.biUnion FN).image pieceN)
    (freshN : ∀ z, Function.Injective (labN z))
    (completeN : (retainedN.biUnion FN).card ≤ mN)
    (routeN : ∀ z ∈ CN.run.good, ∀ j,
      LearningTargetWindow CN.run z (labN z j) (pN z j) (UN z j))
    (releaseN : ∀ z ∈ CN.run.good, ∀ j,
      pN z j ≤ (CN.run.schedule z).release (slotN j) ∧
        (CN.run.schedule z).release (slotN j) ≤ UN z j)
    (actualUIN : Integrable (fun z ↦ placedCount pieceN
      (fun j ↦ (CN.run.record (slotN j) z).2)) CN.run.data.μ) :
    let QM : ℝ := (retainedM.biUnion FM).card
    let QN : ℝ := (retainedN.biUnion FN).card
    (∀ z, placedCount pieceM (fun j ↦ (Sum.inl (labM z j) : Fin N ⊕ Unit)) = QM) ∧
    (∀ z, placedCount pieceN (fun j ↦ (Sum.inl (labN z j) : Fin N ⊕ Unit)) = QN) ∧
    ((∀ c ∈ retainedM, ∀ c' ∈ retainedM, c ≠ c' → Disjoint (FM c) (FM c')) →
      QM = ∑ c ∈ retainedM, ((FM c).card : ℝ)) ∧
    (∀ z, placedCount pieceM (fun j ↦ (CM.run.record (slotM j) z).2) =
      (((Finset.univ.filter (fun q ↦ reported (fun j ↦ (CM.run.record (slotM j) z).2)
        (pieceM q))).image pieceM).card : ℝ)) ∧
    (∀ z, placedCount pieceN (fun j ↦ (CN.run.record (slotN j) z).2) =
      (((Finset.univ.filter (fun q ↦ reported (fun j ↦ (CN.run.record (slotN j) z).2)
        (pieceN q))).image pieceN).card : ℝ)) ∧
    |(∫ z, placedCount pieceM (fun j ↦ (CM.run.record (slotM j) z).2) ∂CM.run.data.μ) - QM| ≤
      (p : ℝ) * CM.run.control.failure ∧
    |(∫ z, placedCount pieceN (fun j ↦ (CN.run.record (slotN j) z).2) ∂CN.run.data.μ) - QN| ≤
      (p : ℝ) * CN.run.control.failure ∧
    QM - QN - (p : ℝ) * (CM.run.control.failure + CN.run.control.failure) ≤
      (∫ z, placedCount pieceM (fun j ↦ (CM.run.record (slotM j) z).2) ∂CM.run.data.μ) -
        (∫ z, placedCount pieceN (fun j ↦ (CN.run.record (slotN j) z).2) ∂CN.run.data.μ) := by
  intro QM QN
  have hQM (z : Ω) : placedCount pieceM (fun j ↦ (Sum.inl (labM z j) : Fin N ⊕ Unit)) = QM :=
    placedCount_union pieceM codingM retainedM FM (labM z) (policyM z) (freshM z) completeM
  have hQN (z : Ω) : placedCount pieceN (fun j ↦ (Sum.inl (labN z j) : Fin N ⊕ Unit)) = QN :=
    placedCount_union pieceN codingN retainedN FN (labN z) (policyN z) (freshN z) completeN
  have hfunM : (fun z ↦ placedCount pieceM (fun j ↦ (Sum.inl (labM z j) : Fin N ⊕ Unit))) =
      fun _ ↦ QM := funext hQM
  have hfunN : (fun z ↦ placedCount pieceN (fun j ↦ (Sum.inl (labN z j) : Fin N ⊕ Unit))) =
      fun _ ↦ QN := funext hQN
  have hrefM : Integrable (fun z ↦ placedCount pieceM
      (fun j ↦ (Sum.inl (labM z j) : Fin N ⊕ Unit))) CM.run.data.μ := by
    rw [hfunM]; exact integrable_const _
  have hrefN : Integrable (fun z ↦ placedCount pieceN
      (fun j ↦ (Sum.inl (labN z j) : Fin N ⊕ Unit))) CN.run.data.μ := by
    rw [hfunN]; exact integrable_const _
  have hfull := result_05_16_clause_6_full_general CM CN pieceM pieceN codingM codingN slotM labM
    pM UM routeM releaseM actualUIM hrefM slotN labN pN UN routeN releaseN actualUIN hrefN
  have hintM : (∫ z, placedCount pieceM (fun j ↦ (Sum.inl (labM z j) : Fin N ⊕ Unit))
      ∂CM.run.data.μ) = QM := by
    rw [hfunM]; simp
  have hintN : (∫ z, placedCount pieceN (fun j ↦ (Sum.inl (labN z j) : Fin N ⊕ Unit))
      ∂CN.run.data.μ) = QN := by
    rw [hfunN]; simp
  have hrecN := learningRun_slots_record CN.run slotN labN pN UN routeN releaseN
  have hN := learningRun_read_mean CN.run _ _ (Nat.cast_nonneg p)
    (fun z ↦ placedCount_bounds pieceN _) (fun z ↦ placedCount_bounds pieceN _) actualUIN
    hrefN (fun z hz ↦ by rw [hrecN z hz])
  rw [hintN] at hN
  obtain ⟨h1, h2, h3, h4⟩ := hfull
  rw [hintM] at h3 h4
  rw [hintN] at h4
  refine ⟨hQM, hQN, fun hdisj ↦ ?_, h1, h2, h3, hN, h4⟩
  change ((retainedM.biUnion FM).card : ℝ) = _
  rw [Finset.card_biUnion hdisj]
  push_cast
  rfl

/-- 05.23 (23.1)–(23.5), the common decreasing curve, for any case of noise: two runs at assigned
delays DA ≤ DB, each with clause 2's own conditions for the same d, curve F (a nondecreasing
distribution function), initial advantage w0 ≥ 0 and rewriting rate γ. The curve d·F(w0e^(-γD))
never rises with the delay; each actual expected coded count is within its error E of it; and when
the curve's fall exceeds EA+EB the actual count strictly falls. At the constant case this theorem is
`result_05_23_clause_1_full`. -/
theorem result_05_23_clause_1_full_general (CA CB : NoiseLearning Ω N n T Λ J 𝒩) {d : ℕ}
    (F : ℝ → ℝ) {w0 γ DA DB : ℝ} (hγ : 0 < γ) (hw0 : 0 ≤ w0) (hF : Monotone F)
    (hdelay : DA ≤ DB)
    (cueA origA replA : Fin d → Fin N) (orderA : Ω → Equiv.Perm (Fin d)) (KA : Fin d → Ω → ℝ)
    (pA : Ω → Fin d → ℝ) (codeA : (ℕ → Fin N ⊕ Unit) → ℝ)
    {ewA rwA κA ηA s0A s1A xbA bmA LKA BCA : ℝ}
    (hDA : 0 ≤ DA) (hDHA : DA ≤ CA.horizon) (hκA : 0 < κA) (hs0A : 0 < s0A)
    (hs01A : s0A ≤ s1A) (hewA : 0 ≤ ewA) (hrwA : 0 ≤ rwA) (hηA : 0 ≤ ηA)
    (hneA : ∀ j, origA j ≠ replA j)
    (houtA : ∀ j, CA.run.data.reads.outputs (origA j) = true ∧
      CA.run.data.reads.outputs (replA j) = true)
    (initialA : ∀ z ∈ CA.run.good, ∀ j, |CA.run.refCoordinate z (.inl (origA j, cueA j)) 0 -
      CA.run.refCoordinate z (.inl (replA j, cueA j)) 0 - w0| ≤ ewA)
    (coefficientsA : ∀ z ∈ CA.run.good, ∀ j, ∀ s ∈ Icc 0 DA,
      |CA.run.refDrift z s (.inl (origA j, cueA j)) - CA.run.refDrift z s (.inl (replA j, cueA j)) +
        γ * (CA.run.refCoordinate z (.inl (origA j, cueA j)) s -
          CA.run.refCoordinate z (.inl (replA j, cueA j)) s)| ≤ rwA)
    (phaseA : ∀ z ∈ CA.run.good, ∀ j, 0 ≤ pA z j ∧ pA z j + s1A ≤ CA.horizon)
    (readsA : ∀ z ∈ CA.run.good, ∀ j, ∀ t ∈ Icc (pA z j) (pA z j + s1A),
      CA.run.score z (origA j) t = CA.run.refAct z (origA j) t ∧
        CA.run.score z (replA j) t = CA.run.refAct z (replA j) t)
    (commonStartA : ∀ z ∈ CA.run.good, ∀ j,
      CA.run.refAct z (origA j) (pA z j) = xbA ∧ CA.run.refAct z (replA j) (pA z j) = xbA)
    (supportA : ∀ z ∈ CA.run.good, ∀ j, ∀ s ∈ Ioc (pA z j) (pA z j + s1A),
      |(CA.reference z).target (origA j) s - (CA.reference z).target (replA j) s -
        κA * (CA.run.refCoordinate z (.inl (origA j, cueA j)) DA -
          CA.run.refCoordinate z (.inl (replA j, cueA j)) DA - KA j z)| ≤ ηA)
    (floorA : ∀ z ∈ CA.run.good, ∀ j, ∀ s ∈ Ioc (pA z j) (pA z j + s1A),
      bmA ≤ (CA.reference z).target (origA j) s ∧ bmA ≤ (CA.reference z).target (replA j) s)
    (earlyA : xbA < CA.run.data.reads.actionBar - CA.run.error ∧
      referenceActivity CA.experiment.data.data.activity.ν
        (1 - CA.experiment.data.data.activity.g) xbA s0A < CA.run.data.reads.actionBar -
          CA.run.error)
    (lateA : CA.run.data.reads.actionBar + CA.run.error ≤
      referenceActivity CA.experiment.data.data.activity.ν bmA xbA s1A)
    (othersA : ∀ z ∈ CA.run.good, ∀ j, ∀ o, o ≠ origA j → o ≠ replA j →
      CA.run.data.reads.outputs o = true → ∀ t ∈ Icc (pA z j) (pA z j + s1A),
        CA.run.score z o t < CA.run.data.reads.actionBar - CA.run.error)
    (releaseA : ∀ z ∈ CA.run.good, ∀ j, pA z j ≤ (CA.run.schedule z).release ((orderA z).symm j) ∧
      (CA.run.schedule z).release ((orderA z).symm j) ≤ pA z j + s1A)
    (hcodeA : Measurable codeA) (hBCA : (d : ℝ) ≤ BCA) (boundedA : ∀ v, 0 ≤ codeA v ∧ codeA v ≤ BCA)
    (codingA : ∀ (π : Equiv.Perm (Fin d)) (v : ℕ → Fin N ⊕ Unit),
      (∀ k : Fin d, v k = .inl (origA (π k)) ∨ v k = .inl (replA (π k))) →
        codeA v = ((Finset.univ.filter fun k : Fin d ↦ v k = .inl (origA (π k))).card : ℝ))
    (hKA : ∀ j, Measurable (KA j))
    (lawA : ∀ j, CA.run.data.μ.real {z | KA j z ≤ w0 * Real.exp (-γ * DA)} =
      F (w0 * Real.exp (-γ * DA)))
    (densityA : ∀ j, ∀ u v, u ≤ v → CA.run.data.μ.real {z | KA j z ∈ Icc u v} ≤ LKA * (v - u))
    (cueB origB replB : Fin d → Fin N) (orderB : Ω → Equiv.Perm (Fin d)) (KB : Fin d → Ω → ℝ)
    (pB : Ω → Fin d → ℝ) (codeB : (ℕ → Fin N ⊕ Unit) → ℝ)
    {ewB rwB κB ηB s0B s1B xbB bmB LKB BCB : ℝ}
    (hDB : 0 ≤ DB) (hDHB : DB ≤ CB.horizon) (hκB : 0 < κB) (hs0B : 0 < s0B)
    (hs01B : s0B ≤ s1B) (hewB : 0 ≤ ewB) (hrwB : 0 ≤ rwB) (hηB : 0 ≤ ηB)
    (hneB : ∀ j, origB j ≠ replB j)
    (houtB : ∀ j, CB.run.data.reads.outputs (origB j) = true ∧
      CB.run.data.reads.outputs (replB j) = true)
    (initialB : ∀ z ∈ CB.run.good, ∀ j, |CB.run.refCoordinate z (.inl (origB j, cueB j)) 0 -
      CB.run.refCoordinate z (.inl (replB j, cueB j)) 0 - w0| ≤ ewB)
    (coefficientsB : ∀ z ∈ CB.run.good, ∀ j, ∀ s ∈ Icc 0 DB,
      |CB.run.refDrift z s (.inl (origB j, cueB j)) - CB.run.refDrift z s (.inl (replB j, cueB j)) +
        γ * (CB.run.refCoordinate z (.inl (origB j, cueB j)) s -
          CB.run.refCoordinate z (.inl (replB j, cueB j)) s)| ≤ rwB)
    (phaseB : ∀ z ∈ CB.run.good, ∀ j, 0 ≤ pB z j ∧ pB z j + s1B ≤ CB.horizon)
    (readsB : ∀ z ∈ CB.run.good, ∀ j, ∀ t ∈ Icc (pB z j) (pB z j + s1B),
      CB.run.score z (origB j) t = CB.run.refAct z (origB j) t ∧
        CB.run.score z (replB j) t = CB.run.refAct z (replB j) t)
    (commonStartB : ∀ z ∈ CB.run.good, ∀ j,
      CB.run.refAct z (origB j) (pB z j) = xbB ∧ CB.run.refAct z (replB j) (pB z j) = xbB)
    (supportB : ∀ z ∈ CB.run.good, ∀ j, ∀ s ∈ Ioc (pB z j) (pB z j + s1B),
      |(CB.reference z).target (origB j) s - (CB.reference z).target (replB j) s -
        κB * (CB.run.refCoordinate z (.inl (origB j, cueB j)) DB -
          CB.run.refCoordinate z (.inl (replB j, cueB j)) DB - KB j z)| ≤ ηB)
    (floorB : ∀ z ∈ CB.run.good, ∀ j, ∀ s ∈ Ioc (pB z j) (pB z j + s1B),
      bmB ≤ (CB.reference z).target (origB j) s ∧ bmB ≤ (CB.reference z).target (replB j) s)
    (earlyB : xbB < CB.run.data.reads.actionBar - CB.run.error ∧
      referenceActivity CB.experiment.data.data.activity.ν
        (1 - CB.experiment.data.data.activity.g) xbB s0B < CB.run.data.reads.actionBar -
          CB.run.error)
    (lateB : CB.run.data.reads.actionBar + CB.run.error ≤
      referenceActivity CB.experiment.data.data.activity.ν bmB xbB s1B)
    (othersB : ∀ z ∈ CB.run.good, ∀ j, ∀ o, o ≠ origB j → o ≠ replB j →
      CB.run.data.reads.outputs o = true → ∀ t ∈ Icc (pB z j) (pB z j + s1B),
        CB.run.score z o t < CB.run.data.reads.actionBar - CB.run.error)
    (releaseB : ∀ z ∈ CB.run.good, ∀ j, pB z j ≤ (CB.run.schedule z).release ((orderB z).symm j) ∧
      (CB.run.schedule z).release ((orderB z).symm j) ≤ pB z j + s1B)
    (hcodeB : Measurable codeB) (hBCB : (d : ℝ) ≤ BCB) (boundedB : ∀ v, 0 ≤ codeB v ∧ codeB v ≤ BCB)
    (codingB : ∀ (π : Equiv.Perm (Fin d)) (v : ℕ → Fin N ⊕ Unit),
      (∀ k : Fin d, v k = .inl (origB (π k)) ∨ v k = .inl (replB (π k))) →
        codeB v = ((Finset.univ.filter fun k : Fin d ↦ v k = .inl (origB (π k))).card : ℝ))
    (hKB : ∀ j, Measurable (KB j))
    (lawB : ∀ j, CB.run.data.μ.real {z | KB j z ≤ w0 * Real.exp (-γ * DB)} =
      F (w0 * Real.exp (-γ * DB)))
    (densityB : ∀ j, ∀ u v, u ≤ v → CB.run.data.μ.real {z | KB j z ∈ Icc u v} ≤ LKB * (v - u))
    :
    (d : ℝ) * F (w0 * Real.exp (-γ * DB)) ≤ (d : ℝ) * F (w0 * Real.exp (-γ * DA)) ∧
    |(∫ z, codeA (fun k ↦ (CA.run.record k z).2) ∂CA.run.data.μ) - d * F (w0 * Real.exp (-γ * DA))|
      ≤
      2 * d * LKA * ((ewA * Real.exp (-γ * DA) + rwA / γ * (1 - Real.exp (-γ * DA))) +
        (ηA + 2 * CA.run.error /
          (1 - Real.exp (-CA.experiment.data.data.activity.ν * s0A))) / κA) +
      BCA * CA.run.control.failure ∧
    |(∫ z, codeB (fun k ↦ (CB.run.record k z).2) ∂CB.run.data.μ) - d * F (w0 * Real.exp (-γ * DB))|
      ≤
      2 * d * LKB * ((ewB * Real.exp (-γ * DB) + rwB / γ * (1 - Real.exp (-γ * DB))) +
        (ηB + 2 * CB.run.error /
          (1 - Real.exp (-CB.experiment.data.data.activity.ν * s0B))) / κB) +
      BCB * CB.run.control.failure ∧
    ((2 * d * LKA * ((ewA * Real.exp (-γ * DA) + rwA / γ * (1 - Real.exp (-γ * DA))) +
        (ηA + 2 * CA.run.error /
          (1 - Real.exp (-CA.experiment.data.data.activity.ν * s0A))) / κA) +
      BCA * CA.run.control.failure) + (2 * d * LKB * ((ewB * Real.exp (-γ * DB) + rwB / γ * (1 -
        Real.exp (-γ * DB))) +
        (ηB + 2 * CB.run.error /
          (1 - Real.exp (-CB.experiment.data.data.activity.ν * s0B))) / κB) +
      BCB * CB.run.control.failure) <
      (d : ℝ) * (F (w0 * Real.exp (-γ * DA)) - F (w0 * Real.exp (-γ * DB))) →
      (∫ z, codeB (fun k ↦ (CB.run.record k z).2) ∂CB.run.data.μ) < (∫ z, codeA (fun k ↦
        (CA.run.record k z).2) ∂CA.run.data.μ)) := by
  have hA := result_05_23_clause_2_general CA cueA origA replA orderA KA pA F codeA hγ hDA hDHA hκA
    hs0A hs01A hewA hrwA hηA hneA houtA initialA coefficientsA phaseA readsA commonStartA supportA
    floorA earlyA lateA othersA releaseA hcodeA hBCA boundedA codingA hKA lawA densityA
  have hB := result_05_23_clause_2_general CB cueB origB replB orderB KB pB F codeB hγ hDB hDHB hκB
    hs0B hs01B hewB hrwB hηB hneB houtB initialB coefficientsB phaseB readsB commonStartB supportB
    floorB earlyB lateB othersB releaseB hcodeB hBCB boundedB codingB hKB lawB densityB
  refine ⟨?_, hA, hB, fun hgap ↦ ?_⟩
  · refine mul_le_mul_of_nonneg_left (hF ?_) (Nat.cast_nonneg d)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hw0
  · have h1 := (abs_le.mp hA).1
    have h2 := (abs_le.mp hB).2
    linarith

/-- 05.23 (23.1)–(23.5), paired 2E, for any case of noise: the shocking (H) and everyday (L) runs
at the same assigned delay D, each with clause 2's own conditions for the same d, curve F,
initial advantage w0 and rewriting rate γ. Each actual expected coded count is within its error
of the same value d·F(w0e^(-γD)), so the two differ by at most EH+EL (twice the error when the
errors match). At the constant case this theorem is `result_05_23_clause_3_full`. -/
theorem result_05_23_clause_3_full_general (CH CL : NoiseLearning Ω N n T Λ J 𝒩) {d : ℕ}
    (F : ℝ → ℝ) {w0 γ D : ℝ} (hγ : 0 < γ) (hD : 0 ≤ D)
    (cueH origH replH : Fin d → Fin N) (orderH : Ω → Equiv.Perm (Fin d)) (KH : Fin d → Ω → ℝ)
    (pH : Ω → Fin d → ℝ) (codeH : (ℕ → Fin N ⊕ Unit) → ℝ)
    {ewH rwH κH ηH s0H s1H xbH bmH LKH BCH : ℝ}
    (hDHH : D ≤ CH.horizon) (hκH : 0 < κH) (hs0H : 0 < s0H)
    (hs01H : s0H ≤ s1H) (hewH : 0 ≤ ewH) (hrwH : 0 ≤ rwH) (hηH : 0 ≤ ηH)
    (hneH : ∀ j, origH j ≠ replH j)
    (houtH : ∀ j, CH.run.data.reads.outputs (origH j) = true ∧
      CH.run.data.reads.outputs (replH j) = true)
    (initialH : ∀ z ∈ CH.run.good, ∀ j, |CH.run.refCoordinate z (.inl (origH j, cueH j)) 0 -
      CH.run.refCoordinate z (.inl (replH j, cueH j)) 0 - w0| ≤ ewH)
    (coefficientsH : ∀ z ∈ CH.run.good, ∀ j, ∀ s ∈ Icc 0 D,
      |CH.run.refDrift z s (.inl (origH j, cueH j)) - CH.run.refDrift z s (.inl (replH j, cueH j)) +
        γ * (CH.run.refCoordinate z (.inl (origH j, cueH j)) s -
          CH.run.refCoordinate z (.inl (replH j, cueH j)) s)| ≤ rwH)
    (phaseH : ∀ z ∈ CH.run.good, ∀ j, 0 ≤ pH z j ∧ pH z j + s1H ≤ CH.horizon)
    (readsH : ∀ z ∈ CH.run.good, ∀ j, ∀ t ∈ Icc (pH z j) (pH z j + s1H),
      CH.run.score z (origH j) t = CH.run.refAct z (origH j) t ∧
        CH.run.score z (replH j) t = CH.run.refAct z (replH j) t)
    (commonStartH : ∀ z ∈ CH.run.good, ∀ j,
      CH.run.refAct z (origH j) (pH z j) = xbH ∧ CH.run.refAct z (replH j) (pH z j) = xbH)
    (supportH : ∀ z ∈ CH.run.good, ∀ j, ∀ s ∈ Ioc (pH z j) (pH z j + s1H),
      |(CH.reference z).target (origH j) s - (CH.reference z).target (replH j) s -
        κH * (CH.run.refCoordinate z (.inl (origH j, cueH j)) D -
          CH.run.refCoordinate z (.inl (replH j, cueH j)) D - KH j z)| ≤ ηH)
    (floorH : ∀ z ∈ CH.run.good, ∀ j, ∀ s ∈ Ioc (pH z j) (pH z j + s1H),
      bmH ≤ (CH.reference z).target (origH j) s ∧ bmH ≤ (CH.reference z).target (replH j) s)
    (earlyH : xbH < CH.run.data.reads.actionBar - CH.run.error ∧
      referenceActivity CH.experiment.data.data.activity.ν
        (1 - CH.experiment.data.data.activity.g) xbH s0H < CH.run.data.reads.actionBar -
          CH.run.error)
    (lateH : CH.run.data.reads.actionBar + CH.run.error ≤
      referenceActivity CH.experiment.data.data.activity.ν bmH xbH s1H)
    (othersH : ∀ z ∈ CH.run.good, ∀ j, ∀ o, o ≠ origH j → o ≠ replH j →
      CH.run.data.reads.outputs o = true → ∀ t ∈ Icc (pH z j) (pH z j + s1H),
        CH.run.score z o t < CH.run.data.reads.actionBar - CH.run.error)
    (releaseH : ∀ z ∈ CH.run.good, ∀ j, pH z j ≤ (CH.run.schedule z).release ((orderH z).symm j) ∧
      (CH.run.schedule z).release ((orderH z).symm j) ≤ pH z j + s1H)
    (hcodeH : Measurable codeH) (hBCH : (d : ℝ) ≤ BCH) (boundedH : ∀ v, 0 ≤ codeH v ∧ codeH v ≤ BCH)
    (codingH : ∀ (π : Equiv.Perm (Fin d)) (v : ℕ → Fin N ⊕ Unit),
      (∀ k : Fin d, v k = .inl (origH (π k)) ∨ v k = .inl (replH (π k))) →
        codeH v = ((Finset.univ.filter fun k : Fin d ↦ v k = .inl (origH (π k))).card : ℝ))
    (hKH : ∀ j, Measurable (KH j))
    (lawH : ∀ j, CH.run.data.μ.real {z | KH j z ≤ w0 * Real.exp (-γ * D)} =
      F (w0 * Real.exp (-γ * D)))
    (densityH : ∀ j, ∀ u v, u ≤ v → CH.run.data.μ.real {z | KH j z ∈ Icc u v} ≤ LKH * (v - u))
    (cueL origL replL : Fin d → Fin N) (orderL : Ω → Equiv.Perm (Fin d)) (KL : Fin d → Ω → ℝ)
    (pL : Ω → Fin d → ℝ) (codeL : (ℕ → Fin N ⊕ Unit) → ℝ)
    {ewL rwL κL ηL s0L s1L xbL bmL LKL BCL : ℝ}
    (hDHL : D ≤ CL.horizon) (hκL : 0 < κL) (hs0L : 0 < s0L)
    (hs01L : s0L ≤ s1L) (hewL : 0 ≤ ewL) (hrwL : 0 ≤ rwL) (hηL : 0 ≤ ηL)
    (hneL : ∀ j, origL j ≠ replL j)
    (houtL : ∀ j, CL.run.data.reads.outputs (origL j) = true ∧
      CL.run.data.reads.outputs (replL j) = true)
    (initialL : ∀ z ∈ CL.run.good, ∀ j, |CL.run.refCoordinate z (.inl (origL j, cueL j)) 0 -
      CL.run.refCoordinate z (.inl (replL j, cueL j)) 0 - w0| ≤ ewL)
    (coefficientsL : ∀ z ∈ CL.run.good, ∀ j, ∀ s ∈ Icc 0 D,
      |CL.run.refDrift z s (.inl (origL j, cueL j)) - CL.run.refDrift z s (.inl (replL j, cueL j)) +
        γ * (CL.run.refCoordinate z (.inl (origL j, cueL j)) s -
          CL.run.refCoordinate z (.inl (replL j, cueL j)) s)| ≤ rwL)
    (phaseL : ∀ z ∈ CL.run.good, ∀ j, 0 ≤ pL z j ∧ pL z j + s1L ≤ CL.horizon)
    (readsL : ∀ z ∈ CL.run.good, ∀ j, ∀ t ∈ Icc (pL z j) (pL z j + s1L),
      CL.run.score z (origL j) t = CL.run.refAct z (origL j) t ∧
        CL.run.score z (replL j) t = CL.run.refAct z (replL j) t)
    (commonStartL : ∀ z ∈ CL.run.good, ∀ j,
      CL.run.refAct z (origL j) (pL z j) = xbL ∧ CL.run.refAct z (replL j) (pL z j) = xbL)
    (supportL : ∀ z ∈ CL.run.good, ∀ j, ∀ s ∈ Ioc (pL z j) (pL z j + s1L),
      |(CL.reference z).target (origL j) s - (CL.reference z).target (replL j) s -
        κL * (CL.run.refCoordinate z (.inl (origL j, cueL j)) D -
          CL.run.refCoordinate z (.inl (replL j, cueL j)) D - KL j z)| ≤ ηL)
    (floorL : ∀ z ∈ CL.run.good, ∀ j, ∀ s ∈ Ioc (pL z j) (pL z j + s1L),
      bmL ≤ (CL.reference z).target (origL j) s ∧ bmL ≤ (CL.reference z).target (replL j) s)
    (earlyL : xbL < CL.run.data.reads.actionBar - CL.run.error ∧
      referenceActivity CL.experiment.data.data.activity.ν
        (1 - CL.experiment.data.data.activity.g) xbL s0L < CL.run.data.reads.actionBar -
          CL.run.error)
    (lateL : CL.run.data.reads.actionBar + CL.run.error ≤
      referenceActivity CL.experiment.data.data.activity.ν bmL xbL s1L)
    (othersL : ∀ z ∈ CL.run.good, ∀ j, ∀ o, o ≠ origL j → o ≠ replL j →
      CL.run.data.reads.outputs o = true → ∀ t ∈ Icc (pL z j) (pL z j + s1L),
        CL.run.score z o t < CL.run.data.reads.actionBar - CL.run.error)
    (releaseL : ∀ z ∈ CL.run.good, ∀ j, pL z j ≤ (CL.run.schedule z).release ((orderL z).symm j) ∧
      (CL.run.schedule z).release ((orderL z).symm j) ≤ pL z j + s1L)
    (hcodeL : Measurable codeL) (hBCL : (d : ℝ) ≤ BCL) (boundedL : ∀ v, 0 ≤ codeL v ∧ codeL v ≤ BCL)
    (codingL : ∀ (π : Equiv.Perm (Fin d)) (v : ℕ → Fin N ⊕ Unit),
      (∀ k : Fin d, v k = .inl (origL (π k)) ∨ v k = .inl (replL (π k))) →
        codeL v = ((Finset.univ.filter fun k : Fin d ↦ v k = .inl (origL (π k))).card : ℝ))
    (hKL : ∀ j, Measurable (KL j))
    (lawL : ∀ j, CL.run.data.μ.real {z | KL j z ≤ w0 * Real.exp (-γ * D)} =
      F (w0 * Real.exp (-γ * D)))
    (densityL : ∀ j, ∀ u v, u ≤ v → CL.run.data.μ.real {z | KL j z ∈ Icc u v} ≤ LKL * (v - u))
    :
    |(∫ z, codeH (fun k ↦ (CH.run.record k z).2) ∂CH.run.data.μ) - d * F (w0 * Real.exp (-γ * D))| ≤
      2 * d * LKH * ((ewH * Real.exp (-γ * D) + rwH / γ * (1 - Real.exp (-γ * D))) +
        (ηH + 2 * CH.run.error /
          (1 - Real.exp (-CH.experiment.data.data.activity.ν * s0H))) / κH) +
      BCH * CH.run.control.failure ∧
    |(∫ z, codeL (fun k ↦ (CL.run.record k z).2) ∂CL.run.data.μ) - d * F (w0 * Real.exp (-γ * D))| ≤
      2 * d * LKL * ((ewL * Real.exp (-γ * D) + rwL / γ * (1 - Real.exp (-γ * D))) +
        (ηL + 2 * CL.run.error /
          (1 - Real.exp (-CL.experiment.data.data.activity.ν * s0L))) / κL) +
      BCL * CL.run.control.failure ∧
    |(∫ z, codeH (fun k ↦ (CH.run.record k z).2) ∂CH.run.data.μ) - (∫ z, codeL (fun k ↦
      (CL.run.record k z).2) ∂CL.run.data.μ)| ≤
      (2 * d * LKH * ((ewH * Real.exp (-γ * D) + rwH / γ * (1 - Real.exp (-γ * D))) +
        (ηH + 2 * CH.run.error /
          (1 - Real.exp (-CH.experiment.data.data.activity.ν * s0H))) / κH) +
      BCH * CH.run.control.failure) + (2 * d * LKL * ((ewL * Real.exp (-γ * D) + rwL / γ * (1 -
        Real.exp (-γ * D))) +
        (ηL + 2 * CL.run.error /
          (1 - Real.exp (-CL.experiment.data.data.activity.ν * s0L))) / κL) +
      BCL * CL.run.control.failure) := by
  have hH := result_05_23_clause_2_general CH cueH origH replH orderH KH pH F codeH hγ hD hDHH hκH
    hs0H hs01H hewH hrwH hηH hneH houtH initialH coefficientsH phaseH readsH commonStartH supportH
    floorH earlyH lateH othersH releaseH hcodeH hBCH boundedH codingH hKH lawH densityH
  have hL := result_05_23_clause_2_general CL cueL origL replL orderL KL pL F codeL hγ hD hDHL hκL
    hs0L hs01L hewL hrwL hηL hneL houtL initialL coefficientsL phaseL readsL commonStartL supportL
    floorL earlyL lateL othersL releaseL hcodeL hBCL boundedL codingL hKL lawL densityL
  refine ⟨hH, hL, ?_⟩
  have h1 := abs_le.mp hH
  have h2 := abs_le.mp hL
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end MindFormal
