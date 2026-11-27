import MindFormal.Run.SupportHistory
import MindFormal.Run.PhysicalGroup
import MindFormal.Tools.AwareSets
import MindFormal.Equations.AwarenessBudget
set_option linter.style.header false

namespace MindFormal.Awareness
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- AS1.2, written without a stochastic integrating-factor convention:
the ordinary convolution of target minus cumulative innovation, plus that
innovation, is exactly the reflected activity. -/
def margin (E : StateExperiment Ω N n T Λ J) (ω : Ω) (bar t : ℝ) (i : Fin N) : ℝ :=
  let G := E.supportHistory ω
  expConv G.data.activity.ν (G.x 0 i)
    (fun s ↦ G.target i s - E.supportInnovation ω i s) t +
      E.supportInnovation ω i t - bar

/-- Main sign-set characterization of 23.6 on the mind's own noise,
ordinary-activity-floor corner. All targets are the actual complete targets;
no writer, value, native clock, pulse or world return is held. -/
theorem aware_sign_set_own_floor_corner (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (bar t : ℝ) (ht : 0 ≤ t) :
    E.aware ω t bar = {i | 0 ≤ margin E ω bar t i} := by
  ext i
  have he := E.support_integrating_factor ω i t ht
  change bar ≤ (E.supportHistory ω).x t i ↔ _
  change _ ↔ 0 ≤ expConv _ _ _ _ + _ - bar
  rw [← he]
  exact sub_nonneg.symm

/-- At a positive bar the full support excess, including all competitors,
decides whether the current target supports the bar. This is a target test,
not an instantaneous-awareness assertion. -/
theorem positive_bar_support (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (t bar : ℝ) (hbar : 0 < bar) (i : Fin N) :
    bar ≤ (E.supportHistory ω).target i t ↔
      (E.supportHistory ω).J t i ≥
        ((E.supportHistory ω).data.activity.g + bar) * E.supportPool ω t := by
  have h := E.support_excess ω t bar i
  rw [← sub_nonneg, h, le_max_iff]
  have hn : ¬ (0 : ℝ) ≤ -bar := by linarith
  simp only [hn, or_false]
  rw [le_div_iff₀ (E.support_pool_pos ω t)]
  dsimp [SupportRead.excess, StateExperiment.supportPool]
  constructor <;> intro hh <;> linarith

/-- Zero awareness bar is the whole content set on every realized path. -/
theorem zero_bar (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) :
    E.aware ω t 0 = univ := by
  ext i
  simp only [StateExperiment.aware, mem_ofPred_eq, mem_univ, iff_true]
  exact ((E.supportHistory ω).realPath t).property.1 i

/-- Raising a bar on the same realized path can only shrink the set. -/
theorem bar_antitone (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ)
    {a b : ℝ} (hab : a ≤ b) : E.aware ω t b ⊆ E.aware ω t a :=
  fun _ hi ↦ hab.trans hi

/-- AS1.5 applied to the actual full-pool targets. No analogous bound is
asserted for instantaneous noisy awareness unless activity equals its target. -/
theorem target_budget_own_floor_corner (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (t bar : ℝ) (hbar : 0 < bar) (S : Finset (Fin N))
    (hs : ∀ i ∈ S, bar ≤ (E.supportHistory ω).target i t) :
    (S.card : ℝ) * (bar + (E.supportHistory ω).data.activity.g) < 1 := by
  exact SupportRead.supported_target_budget _ _ _ _
    (E.supportHistory ω).data.activity.σ_pos
    (fun _ ↦ (E.supportHistory ω).data.transform.nonneg _) hbar S hs

/-- Residence is decided by the least realized support-history margin on
the whole compact interval. The attaining time exists by continuity, even
when inputs and native pulse modes switch inside the interval. -/
theorem residence_minimum_own_floor_corner (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (bar : ℝ) (i : Fin N) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∃ u ∈ Icc a b, (∀ t ∈ Icc a b, margin E ω bar u i ≤ margin E ω bar t i) ∧
      ((∀ t ∈ Icc a b, i ∈ E.aware ω t bar) ↔ 0 ≤ margin E ω bar u i) := by
  have he (t : ℝ) (ht : t ∈ Icc a b) : margin E ω bar t i =
      (E.supportHistory ω).x t i - bar := by
    dsimp only [margin]
    rw [← E.support_integrating_factor ω i t (ha.trans ht.1)]
  have hc : ContinuousOn (fun t ↦ margin E ω bar t i) (Icc a b) := by
    have hx : Continuous (fun t ↦ (E.supportHistory ω).x t i - bar) := by
      change Continuous (fun t ↦ (E.supportHistory ω).state t (.inr (.inl i)) - bar)
      exact ((continuous_apply _).comp (E.supportHistory ω).state.continuous).sub continuous_const
    exact hx.continuousOn.congr (fun t ht ↦ he t ht)
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hc
  refine ⟨u,hu,hmin,?_⟩
  constructor
  · intro h
    rw [he u hu]
    exact sub_nonneg.mpr (h u hu)
  · intro h t ht
    have hh := h.trans (hmin ht)
    change 0 ≤ margin E ω bar t i at hh
    rw [he t ht] at hh
    exact sub_nonneg.mp hh

/-- Two actual continuations add an aware content exactly when the old
accumulated margin is negative and the new margin is nonnegative. A message
label alone is not a sufficient direction condition. -/
theorem entry_between_continuations_own_floor_corner
    (E E' : StateExperiment Ω N n T Λ J) (ω : Ω) (bar t : ℝ) (ht : 0 ≤ t) (i : Fin N) :
    (i ∉ E.aware ω t bar ∧ i ∈ E'.aware ω t bar) ↔
      margin E ω bar t i < 0 ∧ 0 ≤ margin E' ω bar t i := by
  rw [aware_sign_set_own_floor_corner E ω bar t ht,
    aware_sign_set_own_floor_corner E' ω bar t ht]
  simp only [mem_ofPred_eq, not_le]

variable {A : Type*} [Fintype A] [Nonempty A] {H : ℝ} {N n : A → ℕ} {T Λ : A → Type*}
  [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]

/-- Tagged recipient incidence of the constructed interacting group.
Each recipient keeps its own equations and threshold. -/
def groupAware (D : PhysicalGroupData A H N n T Λ) (bar : A → ℝ)
    (t : HorizonTime H) : Set ((a : A) × Fin (N a)) :=
  {p | bar p.1 ≤ mindActivity ((D.path p.1) t).val p.2}

/-- The additive-noise, activity-floor group corner:
every incidence is its recipient's single-mind read with the other actual
action histories supplied to that mind's original world. -/
theorem group_recipient_sign_set_additive_floor_corner
    (D : PhysicalGroupData A H N n T Λ) (bar : A → ℝ) (t : HorizonTime H) :
    groupAware D bar t = {p | 0 ≤
      mindActivity (((D.single D.history p.1).coupledPath) t).val p.2 - bar p.1} := by
  ext p
  simp only [groupAware, mem_ofPred_eq]
  rw [(physical_group_member_additive_floor_corner D p.1).2]
  exact sub_nonneg.symm

end
end MindFormal.Awareness
