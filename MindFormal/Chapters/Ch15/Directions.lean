import MindFormal.Chapters.Ch12.Directions
import MindFormal.Chapters.Ch15.Writes
import MindFormal.Equations.NativeComparison
import MindFormal.Run.ComparisonRace
import MindFormal.Chapters.Ch07.ActRace
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- TX1 paragraph 4: the structural contribution retains prediction error
and binding, weighted by every sender's actual activity. -/
theorem structural_support_own (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (i : Fin N) :
    let G := E.supportHistory ω
    (∑ j, G.x t j * assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,j))) =
      currentGain G.data (G.input t) (G.state t) *
        ((1-G.data.β) * (G.e t i - ∑ l, G.W t i l * G.x t l) * (∑ j, G.p t j * G.x t j) +
          G.data.β * G.x t i * ((∑ j, G.p t j * G.x t j) - ∑ j, G.W t i j * G.x t j)) := by
  dsimp only
  let G := E.supportHistory ω
  calc
    _ = ∑ j, currentGain G.data (G.input t) (G.state t) *
        ((1-G.data.β) * (G.e t i - ∑ l, G.W t i l * G.x t l) * (G.p t j * G.x t j) +
          G.data.β * G.x t i * (G.p t j * G.x t j - G.W t i j * G.x t j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [relation_drift_eq]
      dsimp [structuralBracket,PhysicalGlobalData.x,PhysicalGlobalData.p,PhysicalGlobalData.e,
        PhysicalGlobalData.W,PhysicalGlobalData.r,PhysicalGlobalData.v,G]
      ring
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_sub_distrib]

/-- The exact share difference at two times of the same own-noise history.
The full pool change includes both pulse onset and expiration and every
other changing support. This is an identity, not a signed acceptance claim. -/
theorem share_change_own (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t s : ℝ) (i : Fin N) :
    let G := E.supportHistory ω
    G.J s i / E.supportPool ω s - G.J t i / E.supportPool ω t =
      (E.supportPool ω t * (G.J s i - G.J t i) -
        G.J t i * (E.supportPool ω s - E.supportPool ω t)) /
      (E.supportPool ω t * E.supportPool ω s) := by
  dsimp only
  have hp := (E.support_pool_pos ω t).ne'
  have hs := (E.support_pool_pos ω s).ne'
  field_simp
  ring

/-- At a simultaneous handoff, an increased receiver numerator and
nonincreasing sum of the other supports raise its share. Reversing those
inequalities lowers it. This explicitly includes the departing pulse;
unchanged rows respond to the total pool change through `share_change_own`. -/
theorem handoff_share {z z' rest rest' : ℝ}
    (hz : 0 ≤ z) (hrest : 0 < rest) (hrest' : 0 < rest')
    (increase : z ≤ z') (others : rest' ≤ rest) :
    z / (z + rest) ≤ z' / (z' + rest') := by
  have hz' : 0 ≤ z' := hz.trans increase
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_nonneg hz (sub_nonneg.mpr others),
    mul_nonneg hrest.le (sub_nonneg.mpr increase)]

/-- A receiver's share rises when its own numerator rises and every other
numerator falls, with the complete positive pool retained. -/
theorem share_order {K : Type*} [Fintype K] (z z' : K → ℝ) (i : K) (σ : ℝ)
    (hσ : 0 < σ) (hz : ∀ j, 0 ≤ z j) (hz' : ∀ j, 0 ≤ z' j)
    (increase : z i ≤ z' i) (others : ∀ j, j ≠ i → z' j ≤ z j) :
    z i / pool σ z ≤ z' i / pool σ z' := by
  apply (div_le_div_iff₀ (pool_pos σ z hσ hz) (pool_pos σ z' hσ hz')).mpr
  unfold pool
  rw [mul_add,mul_add,Finset.mul_sum,Finset.mul_sum]
  apply add_le_add (mul_le_mul_of_nonneg_right increase hσ.le)
  apply Finset.sum_le_sum
  intro j _
  by_cases hji : j = i
  · subst j
    exact le_of_eq (mul_comm _ _)
  · exact (mul_le_mul_of_nonneg_left (others j hji) (hz i)).trans
      (mul_le_mul_of_nonneg_right increase (hz j))

/-- TX1 paragraph 4 at the actual state: simultaneously expire one pulse
and start another. The arriving share rises and the departing share falls;
the unchanged rows have exactly the negative total-pool-change term. Both
pulses enter the comparison. No later state evolution is frozen by this test. -/
theorem pulse_handoff_own (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ≥0)
    (arrive depart : Fin N) (hne : arrive ≠ depart)
    (harrive : (E.supportHistory ω).pulse t arrive = 0)
    (hdepart : (E.supportHistory ω).pulse t depart = 1) :
    let G := E.supportHistory ω
    let q' := Function.update (Function.update (G.pulse t) depart 0) arrive 1
    let z := G.J t
    let z' := assembledInputs G.data (G.input t) q' (G.state t)
    z arrive / pool G.data.activity.σ z ≤ z' arrive / pool G.data.activity.σ z' ∧
    z' depart / pool G.data.activity.σ z' ≤ z depart / pool G.data.activity.σ z ∧
    ∀ j, j ≠ arrive → j ≠ depart →
      z' j / pool G.data.activity.σ z' - z j / pool G.data.activity.σ z =
        -(z j * (pool G.data.activity.σ z' - pool G.data.activity.σ z)) /
          (pool G.data.activity.σ z * pool G.data.activity.σ z') := by
  dsimp only
  let G := E.supportHistory ω
  let q' := Function.update (Function.update (G.pulse t) depart 0) arrive 1
  let z := G.J t
  let z' := assembledInputs G.data (G.input t) q' (G.state t)
  have hu := (constructed_input_physical E.own.data.toPhysicalNoiseData).1 t ω
  have h0 : ∀ i, 0 ≤ z i := fun _ ↦ G.data.transform.nonneg _
  have h1 : ∀ i, 0 ≤ z' i := fun _ ↦ G.data.transform.nonneg _
  have ha : z arrive ≤ z' arrive := by
    have hh := E.admission.drive_attended _ (hu arrive) (G.v t arrive)
    change E.mind.transform.ψ (E.mind.drive _ _ _ + _ + _) ≤
      E.mind.transform.ψ (E.mind.drive _ (q' arrive) _ + _ + _)
    dsimp only [q']
    rw [Function.update_self,harrive]
    apply transform_monotone
    dsimp only [PhysicalGlobalData.v] at hh
    linarith
  have hd : z' depart ≤ z depart := by
    have hh := E.admission.drive_attended _ (hu depart) (G.v t depart)
    change E.mind.transform.ψ (E.mind.drive _ (q' depart) _ + _ + _) ≤
      E.mind.transform.ψ (E.mind.drive _ _ _ + _ + _)
    dsimp only [q']
    rw [Function.update_of_ne hne.symm,Function.update_self,hdepart]
    apply transform_monotone
    dsimp only [PhysicalGlobalData.v] at hh
    linarith
  have same : ∀ j, j ≠ arrive → j ≠ depart → z' j = z j := by
    intro j hja hjd
    change G.data.transform.ψ (G.data.drive _ (q' j) _ + _ + _) = _
    dsimp only [q']
    rw [Function.update_of_ne hja,Function.update_of_ne hjd]
    rfl
  refine ⟨share_order z z' arrive _ G.data.activity.σ_pos h0 h1 ha ?_,
    share_order z' z depart _ G.data.activity.σ_pos h1 h0 hd ?_,?_⟩
  · intro j hja
    by_cases hjd : j = depart
    · simpa [hjd] using hd
    · exact (same j hja hjd).le
  · intro j hjd
    by_cases hja : j = arrive
    · simpa [hja] using ha
    · exact (same j hja hjd).ge
  · intro j hja hjd
    change z' j / pool G.data.activity.σ z' - z j / pool G.data.activity.σ z =
      -(z j * (pool G.data.activity.σ z' - pool G.data.activity.σ z)) /
        (pool G.data.activity.σ z * pool G.data.activity.σ z')
    rw [same j hja hjd]
    have hp := (pool_pos _ z G.data.activity.σ_pos h0).ne'
    have hp' := (pool_pos _ z' G.data.activity.σ_pos h1).ne'
    field_simp
    ring

/-- The value-drift contribution to an accepting-minus-refusing score is
the contraction with its declared value derivative coefficients. It retains
every kind's separate rate and signed response. Activity, Ito and reflection
terms are separate parts of the total score drift, not asserted absent. -/
theorem value_score_contribution_own (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ)
    (accept refuse : Fin N) (dAccept dRefuse : Fin n → T → ℝ) :
    let G := E.supportHistory ω
    (∑ b, ∑ a, (dAccept b a * assembledDrift G.data (G.input t) (G.pulse t) (G.state t)
      (.inr (.inr (.inl (accept,b,a)))) -
      dRefuse b a * assembledDrift G.data (G.input t) (G.pulse t) (G.state t)
        (.inr (.inr (.inl (refuse,b,a)))))) =
    ∑ b, ∑ a, G.data.η b * G.data.response (assembledResidual G.data (G.input t) (G.state t) a) b *
      (G.p t accept * dAccept b a - G.p t refuse * dRefuse b a) := by
  dsimp only
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [valueDrift_eq,valueDrift_eq]
  dsimp only [PhysicalGlobalData.p,PhysicalGlobalData.r]
  ring

/-- The read differential is the actual derivative of the fixed admitted
output, evaluated at this own-run state, not a supplied array of slopes. -/
def output_differential (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (i : Fin N) :
    (ℝ × (Fin n → T → ℝ)) →L[ℝ] ℝ :=
  fderiv ℝ (fun z : ℝ × (Fin n → T → ℝ) ↦ physicalReadReal E.mind.reads.output z.1 z.2)
    ((E.supportHistory ω).x t i, (E.supportHistory ω).v t i)

/-- TX1 paragraph 4 at a differentiable read: its actual differential
applied to III is exactly the printed value contribution. Differentiability
is the entry's explicit hold; the partials themselves are computed, and
the theorem also proves that they are derivatives at the actual state. -/
theorem value_differential_own (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ)
    (accept refuse : Fin N)
    (hd : ∀ i ∈ ({accept,refuse} : Set (Fin N)),
      DifferentiableAt ℝ
        (fun z : ℝ × (Fin n → T → ℝ) ↦ physicalReadReal E.mind.reads.output z.1 z.2)
        ((E.supportHistory ω).x t i, (E.supportHistory ω).v t i)) :
    let G := E.supportHistory ω
    let D := output_differential E ω t
    (∀ i ∈ ({accept,refuse} : Set (Fin N)), HasFDerivAt
      (fun z : ℝ × (Fin n → T → ℝ) ↦ physicalReadReal E.mind.reads.output z.1 z.2)
      (D i) (G.x t i,G.v t i)) ∧
    D accept (0,fun b a ↦ assembledDrift G.data (G.input t) (G.pulse t) (G.state t)
        (.inr (.inr (.inl (accept,b,a))))) -
      D refuse (0,fun b a ↦ assembledDrift G.data (G.input t) (G.pulse t) (G.state t)
        (.inr (.inr (.inl (refuse,b,a))))) =
      ∑ b, ∑ a, G.data.η b *
        G.data.response (assembledResidual G.data (G.input t) (G.state t) a) b *
        (G.p t accept * D accept (0,fun b' a' ↦ if b' = b ∧ a' = a then 1 else 0) -
          G.p t refuse * D refuse (0,fun b' a' ↦ if b' = b ∧ a' = a then 1 else 0)) := by
  classical
  dsimp only
  refine ⟨fun i hi ↦ (hd i hi).hasFDerivAt,?_⟩
  rw [clm_pair_expand (output_differential E ω t accept) 0,
    clm_pair_expand (output_differential E ω t refuse) 0]
  simp only [zero_mul,zero_add,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [valueDrift_eq,valueDrift_eq]
  dsimp only [PhysicalGlobalData.p,PhysicalGlobalData.r]
  ring

/-- A primary delivery change at one fixed actual state changes the full
surprise by exactly the reward-vector difference. Subtracting III retains
the signed response difference; no cross-element monotonicity is inferred. -/
theorem delivery_contribution_own (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ)
    (u' : Fin N → ℝ) (i : Fin N) (b : Fin n) (a : T) :
    let G := E.supportHistory ω
    assembledDrift G.data u' (G.pulse t) (G.state t) (.inr (.inr (.inl (i,b,a)))) -
      assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inr (.inr (.inl (i,b,a)))) =
      G.p t i * G.data.η b *
        (G.data.response (fun b' ↦ assembledResidual G.data (G.input t) (G.state t) a b' +
          (G.data.reward u' b' - G.data.reward (G.input t) b')) b -
        G.data.response (assembledResidual G.data (G.input t) (G.state t) a) b) := by
  dsimp only
  rw [valueDrift_eq,valueDrift_eq]
  have hres : assembledResidual (E.supportHistory ω).data u' ((E.supportHistory ω).state t) a =
      fun b' ↦ assembledResidual (E.supportHistory ω).data ((E.supportHistory ω).input t)
        ((E.supportHistory ω).state t) a b' +
      ((E.supportHistory ω).data.reward u' b' -
        (E.supportHistory ω).data.reward ((E.supportHistory ω).input t) b') := by
    funext b'
    unfold assembledResidual
    ring
  rw [hres]
  dsimp only [PhysicalGlobalData.p,PhysicalGlobalData.r]
  ring

/-- TX1's comparison bridge on two complete own-noise continuations coupled
on Omega. The common actual release and score order are the entry's explicit
whole-path holds. The search result and fixed-priority inclusion are proved. -/
theorem acceptance_inclusion_own (E F : StateExperiment Ω N n T Λ J)
    (ω : Ω) (H : ℝ≥0) (k l : ℕ) (accept : Fin N)
    (mask : E.mind.reads.outputs = F.mind.reads.outputs)
    (bar : E.mind.reads.actionBar = F.mind.reads.actionBar)
    (release : ((E.supportHistory ω).native H false).release k =
      ((F.supportHistory ω).native H false).release l)
    (higher : ∀ t ∈ Icc (((E.supportHistory ω).native H false).release k) H,
      (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) accept ≤
      (F.supportHistory ω).reads.scores false ((F.supportHistory ω).realPath t) accept)
    (lower : ∀ t ∈ Icc (((E.supportHistory ω).native H false).release k) H, ∀ j, j ≠ accept →
      (F.supportHistory ω).reads.scores false ((F.supportHistory ω).realPath t) j ≤
      (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) j)
    {t : ℝ} (hit : (((E.supportHistory ω).native H false).search k).event = some (t, accept)) :
    ∃ s ≤ t, (((F.supportHistory ω).native H false).search l).event = some (s, accept) := by
  let S := ((E.supportHistory ω).native H false).search k
  let S' := ((F.supportHistory ω).native H false).search l
  have hg : (fun t ↦ (F.supportHistory ω).reads.guards false ((F.supportHistory ω).realPath t)) =
      (fun t j ↦ if E.mind.reads.outputs j then
        (F.supportHistory ω).reads.scores false ((F.supportHistory ω).realPath t) j -
          E.mind.reads.actionBar else -1) := by
    funext t j
    change (if F.mind.reads.outputs j then
      (F.supportHistory ω).reads.scores false ((F.supportHistory ω).realPath t) j -
        F.mind.reads.actionBar else -1) = _
    rw [mask,bar]
  let S'' := S'.reindex hg rfl release.symm
  obtain ⟨s,hs,he⟩ := native_acceptance_mono E.mind.reads.outputs E.mind.reads.actionBar
    S S'' accept higher lower hit
  exact ⟨s,hs,(S'.reindex_event hg rfl release.symm).symm.trans he⟩

/-- The exact population change is switches toward acceptance minus
switches away. Measurable events may be the native acceptance instruments
of any coupled pair of complete offers; no independence is needed. -/
theorem acceptance_switch_mass (μ : Measure Ω) [IsFiniteMeasure μ]
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ.real B - μ.real A = μ.real (B \ A) - μ.real (A \ B) := by
  have ha := measureReal_inter_add_sdiff (μ := μ) (s := A) hB
  have hb := measureReal_inter_add_sdiff (μ := μ) (s := B) hA
  rw [inter_comm B A] at hb
  linarith

/-- If the uncertified parts of the two switch sets together have mass at
most unresolved, the signed change lies in the claimed switch interval.
All failed certificates belong in that unresolved allowance. -/
theorem acceptance_switch_interval (μ : Measure Ω) [IsFiniteMeasure μ]
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {toward away unresolved : ℝ}
    (hp : toward ≤ μ.real (B \ A)) (hm : away ≤ μ.real (A \ B))
    (rest : (μ.real (B \ A) - toward) + (μ.real (A \ B) - away) ≤ unresolved) :
    toward - away - unresolved ≤ μ.real B - μ.real A ∧
      μ.real B - μ.real A ≤ toward - away + unresolved := by
  rw [acceptance_switch_mass μ hA hB]
  constructor <;> linarith

end
end MindFormal.Transactions
