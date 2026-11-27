import MindFormal.Run.A678NativeEncounter.Certificate
import MindFormal.Run.GroupsWorld.NativeMargins

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open A678NativeEncounter
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

abbrev Item := (a : A) × Fin (N a)
abbrev ValueCoordinate := (a : A) × (Fin (N a) × Fin (n a) × V a)

/-- Exactly the four path arguments in RP12. All value kinds, horizons,
contents and participants are retained. Relations and D4 traces still enter
the complete evolution producing these paths. -/
structure MarginView (H : ℝ≥0) where
  activity : HorizonTime H → Item (N := N) → ℝ
  value : HorizonTime H → ValueCoordinate (N := N) (n := n) (V := V) → ℝ
  output : HorizonTime H → Item (N := N) → ℝ
  attention : HorizonTime H → Item (N := N) → ℝ

variable (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def stateView {H : ℝ≥0}
    (p : HorizonTime H → GroupCoordinate (N := N) (n := n) (V := V) (Λ := Λ) → ℝ) :
    MarginView (N := N) (n := n) (V := V) H where
  activity t i := p t ⟨i.1, .inr (.inl i.2)⟩
  value t i := p t ⟨i.1, .inr (.inr (.inl i.2))⟩
  output t i := (E.observed.member i.1).reads.scores false
    (physicalRetract (fun c ↦ p t ⟨i.1, c⟩)) i.2
  attention t i := (E.observed.member i.1).reads.scores true
    (physicalRetract (fun c ↦ p t ⟨i.1, c⟩)) i.2

def ViewClose {H : ℝ≥0} (p q : MarginView (N := N) (n := n) (V := V) H)
    (ex ev eo ey : ℝ) : Prop :=
  (∀ t i, |p.activity t i - q.activity t i| ≤ ex) ∧
  (∀ t i, |p.value t i - q.value t i| ≤ ev) ∧
  (∀ t i, |p.output t i - q.output t i| ≤ eo) ∧
  (∀ t i, |p.attention t i - q.attention t i| ≤ ey)

/-- A verified sensitivity of a measurable signed path functional, rather
than a conclusion about this experiment's winner. -/
def MarginSensitivity {H : ℝ≥0}
    (F : MarginView (N := N) (n := n) (V := V) H → ℝ)
    (Lx Lv Lo Ly : ℝ) : Prop :=
  ∀ p q ex ev eo ey, 0 ≤ ex → 0 ≤ ev → 0 ≤ eo → 0 ≤ ey →
    ViewClose p q ex ev eo ey →
    |F p - F q| ≤ Lx * ex + Lv * ev + Lo * eo + Ly * ey

omit [Fintype A] [∀ a, Fintype (V a)] in
theorem margin_on_common_corridor {H : ℝ≥0} {K : Type*}
    (actual reference : Ω → MarginView (N := N) (n := n) (V := V) H)
    (good : Set Ω) {failure ex ev eo ey : ℝ}
    (mass : 1 - failure ≤ μ.real good)
    (hx : 0 ≤ ex) (hv : 0 ≤ ev) (ho : 0 ≤ eo) (hy : 0 ≤ ey)
    (corridor : ∀ ω ∈ good, ViewClose (actual ω) (reference ω) ex ev eo ey)
    (F : K → MarginView (N := N) (n := n) (V := V) H → ℝ)
    (Lx Lv Lo Ly : K → ℝ)
    (sensitivity : ∀ k, MarginSensitivity (F k) (Lx k) (Lv k) (Lo k) (Ly k))
    (margins : ∀ ω ∈ good, ∀ k,
      Lx k * ex + Lv k * ev + Lo k * eo + Ly k * ey < F k (reference ω)) :
    1 - failure ≤ μ.real {ω | ∀ k, 0 < F k (actual ω)} := by
  apply mass.trans
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω k
  have h := (abs_le.mp (sensitivity k _ _ ex ev eo ey hx hv ho hy
    (corridor ω hω))).1
  have hm := margins ω hω k
  linarith

/-- Local score sensitivities on the declared enclosing region. Both
arguments vary; no actual path error or selected label is a field. The
activity/value reads are those of the instance, including physical retraction. -/
def ScoreSensitivity {H : ℝ≥0}
    (R : CheckedReference (N := N) (n := n) (V := V) (Λ := Λ) hB H)
    (enclosure : Set Ω) (radius : ℝ) (Lx Lv : Bool → ℝ) : Prop :=
  ∀ ω ∈ enclosure, ∀ t : HorizonTime H, ∀ z,
    ‖z - R.path ω t‖ < radius → ∀ c a i,
      |(E.observed.member a).reads.scores c (physicalRetract (fun j ↦ z ⟨a, j⟩)) i -
        (E.observed.member a).reads.scores c
          (physicalRetract (fun j ↦ R.path ω t ⟨a, j⟩)) i| ≤
      Lx c * |z ⟨a, .inr (.inl i)⟩ - R.path ω t ⟨a, .inr (.inl i)⟩| +
      Lv c * ‖(fun b v ↦ z ⟨a, .inr (.inr (.inl (i, b, v)))⟩) -
        (fun b v ↦ R.path ω t ⟨a, .inr (.inr (.inl (i, b, v)))⟩)‖

omit [Finite J] in
theorem state_view_close {H : ℝ≥0}
    (R : CheckedReference (N := N) (n := n) (V := V) (Λ := Λ) hB H)
    {enclosure : Set Ω} {radius δ : ℝ} {Lx Lv : Bool → ℝ}
    (hs : ScoreSensitivity E R enclosure radius Lx Lv)
    (hx : ∀ c, 0 ≤ Lx c) (hv : ∀ c, 0 ≤ Lv c)
    {ω : Ω} (hω : ω ∈ enclosure) (hδ : 0 ≤ δ)
    (bound : ∀ t : HorizonTime H,
      ‖groupPath E H ω t - R.path ω t‖ ≤ δ ∧
      ‖groupPath E H ω t - R.path ω t‖ < radius) :
    ViewClose (stateView E (groupPath E H ω)) (stateView E (R.path ω))
      δ δ (Lx false * δ + Lv false * δ) (Lx true * δ + Lv true * δ) := by
  have coord (t : HorizonTime H) (j : GroupCoordinate (N := N) (n := n) (V := V) (Λ := Λ)) :
      |groupPath E H ω t j - R.path ω t j| ≤ δ :=
    (pi_norm_le_iff_of_nonneg hδ).mp (bound t).1 j
  have score (c : Bool) (t : HorizonTime H) (i : Item (N := N)) :
      |(E.observed.member i.1).reads.scores c
        (physicalRetract (fun j ↦ groupPath E H ω t ⟨i.1, j⟩)) i.2 -
        (E.observed.member i.1).reads.scores c
          (physicalRetract (fun j ↦ R.path ω t ⟨i.1, j⟩)) i.2| ≤
        Lx c * δ + Lv c * δ := by
    apply (hs ω hω t _ (bound t).2 c i.1 i.2).trans
    apply add_le_add (mul_le_mul_of_nonneg_left (coord t _) (hx c))
    apply mul_le_mul_of_nonneg_left _ (hv c)
    apply (pi_norm_le_iff_of_nonneg hδ).mpr
    intro b
    apply (pi_norm_le_iff_of_nonneg hδ).mpr
    intro v
    exact coord t _
  exact ⟨fun t i ↦ coord t _, fun t i ↦ coord t _, score false, score true⟩

end
end MindFormal.A630NativeMargins
