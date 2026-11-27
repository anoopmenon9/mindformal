import MindFormal.Chapters.Ch17.A640Standards.Budget
import MindFormal.Chapters.Ch12.Contrasts
set_option linter.style.header false

namespace MindFormal.A640Standards.ReadObject
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.propDecidable

/-- RM1.4's exact monotonicity: raise own support or lower the full
other load and the normalized share increases. -/
theorem share_mono {a a' b b' : ℝ} (ha : 0 ≤ a) (haa : a ≤ a')
    (hb : 0 < b') (hbb : b' ≤ b) : a / (a+b) ≤ a' / (a'+b') := by
  have hp : 0 < a+b := add_pos_of_nonneg_of_pos ha (hb.trans_le hbb)
  have hp' : 0 < a'+b' := add_pos_of_nonneg_of_pos (ha.trans haa) hb
  rw [div_le_div_iff₀ hp hp']
  nlinarith [mul_le_mul haa hbb hb.le (ha.trans haa)]

/-- RM1.4's monotone target bounds on a full support rectangle.
The own extreme is paired with every rival's opposite extreme. -/
theorem target_rectangle {C : Type*} [Fintype C] [DecidableEq C]
    (z lo hi : C → ℝ) {σ g : ℝ} (hσ : 0 < σ) (hlo : ∀ i, 0 ≤ lo i)
    (hz : ∀ i, lo i ≤ z i ∧ z i ≤ hi i) (i : C) :
    max (lo i / (σ + lo i + ∑ j ∈ Finset.univ.erase i, hi j) - g) 0 ≤
      normalizedTarget σ g z i ∧
    normalizedTarget σ g z i ≤
      max (hi i / (σ + hi i + ∑ j ∈ Finset.univ.erase i, lo j) - g) 0 := by
  have hloS : 0 ≤ ∑ j ∈ Finset.univ.erase i, lo j := Finset.sum_nonneg (fun j _ ↦ hlo j)
  have hzl : (∑ j ∈ Finset.univ.erase i, lo j) ≤ ∑ j ∈ Finset.univ.erase i, z j :=
    Finset.sum_le_sum (fun j _ ↦ (hz j).1)
  have hzh : (∑ j ∈ Finset.univ.erase i, z j) ≤ ∑ j ∈ Finset.univ.erase i, hi j :=
    Finset.sum_le_sum (fun j _ ↦ (hz j).2)
  have hp : pool σ z = z i + (σ + ∑ j ∈ Finset.univ.erase i, z j) := by
    have hs := Finset.sum_erase_add Finset.univ z (Finset.mem_univ i)
    unfold pool
    linarith
  have hl := share_mono (hlo i) (hz i).1
    (add_pos_of_pos_of_nonneg hσ (hloS.trans hzl)) (add_le_add_right hzh σ)
  have hu := share_mono ((hlo i).trans (hz i).1) (hz i).2
    (add_pos_of_pos_of_nonneg hσ hloS) (add_le_add_right hzl σ)
  have rearr (a b : ℝ) : σ+a+b = a+(σ+b) := by ring
  simp only [normalizedTarget, hp, rearr]
  exact ⟨max_le_max (sub_le_sub_right hl g) le_rfl, max_le_max (sub_le_sub_right hu g) le_rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} {B : OwnBox E H}

/-- Endpoints of the existing coefficient enclosure, retaining its
nonnegative support interpretation. Any finite support interval can be
encoded by its midpoint and half-width in this same LoadComparison. -/
def supportLower (C : LoadComparison B) (k : ℕ) (i : Fin N) : ℝ :=
  max (C.load k i - C.error k i) 0
def supportUpper (C : LoadComparison B) (k : ℕ) (i : Fin N) : ℝ :=
  max (C.load k i + C.error k i) 0

/-- Exact lower target from the support box, not a Lipschitz error. -/
def targetLower (C : LoadComparison B) (k : ℕ) (i : Fin N) : ℝ :=
  max (supportLower C k i / (E.mind.activity.σ + supportLower C k i +
    ∑ j ∈ Finset.univ.erase i, supportUpper C k j) - E.mind.activity.g) 0
/-- Exact upper target from the support box. -/
def targetUpper (C : LoadComparison B) (k : ℕ) (i : Fin N) : ℝ :=
  max (supportUpper C k i / (E.mind.activity.σ + supportUpper C k i +
    ∑ j ∈ Finset.univ.erase i, supportLower C k j) - E.mind.activity.g) 0

/-- RM1.4 on one coefficient cell of the actual original run. The
only path condition here is discharged by OwnBox.event below. -/
theorem target_rectangle_own (C : LoadComparison B) {ω : Ω}
    (hω : E.own.data.toPhysicalNoiseData.Good ω) (hs : ω ∈ B.stream)
    (hb : ∀ t ∈ Icc (0 : ℝ) H,
      InCorridorBox (E.start.state ω).val B.X B.Xr B.ρW B.ρv ((E.supportHistory ω).state t))
    {k : ℕ} (hk : k < C.cells) {t : ℝ} (ht : t ∈ Ioo (C.cut k) (C.cut (k + 1))) (i : Fin N) :
    targetLower C k i ≤ (E.supportHistory ω).target i t ∧
      (E.supportHistory ω).target i t ≤ targetUpper C k i := by
  apply target_rectangle ((E.supportHistory ω).J t)
    (supportLower C k) (supportUpper C k) E.mind.activity.σ_pos
    (fun j ↦ le_max_right _ _) _ i
  intro j
  have he := abs_le.mp (C.support_cell_bound hω hs hb hk ht j)
  constructor
  · exact max_le (by linarith [he.1]) ((E.supportHistory ω).data.transform.nonneg _)
  · exact (show (E.supportHistory ω).J t j ≤ C.load k j + C.error k j by linarith [he.2]).trans
      (le_max_left _ _)

/-- RM1.4's piecewise lower activity, with the ordinary floor and the
project's sharp reflected allowance. -/
def activityLower (C : LoadComparison B) (i : Fin N) (t : ℝ) : ℝ :=
  max (piecewiseComparison E.mind.activity.ν (C.start i-C.startError i) C.cut
    (fun k ↦ targetLower C k i) C.cells t - 2*B.allowance (.inr (.inl i))) 0
/-- RM1.4's piecewise upper activity with the same complete bill. -/
def activityUpper (C : LoadComparison B) (i : Fin N) (t : ℝ) : ℝ :=
  piecewiseComparison E.mind.activity.ν (C.start i+C.startError i) C.cut
    (fun k ↦ targetUpper C k i) C.cells t + 2*B.allowance (.inr (.inl i))

/-- RM1.4: one constructed event carries both exact monotone support
envelopes through the piecewise exponential weights, jointly at all times.
No target Lipschitz surrogate or unknown-path enclosure is a premise. -/
theorem monotone_event (C : LoadComparison B) (hH : H ≤ E.horizon) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
        activityLower C i t ≤ (E.supportHistory ω).x t i ∧
        (E.supportHistory ω).x t i ≤ activityUpper C i t := by
  obtain ⟨good,hm,hs,hp,hg⟩ := B.event hH
  refine ⟨good,hm,hp,fun ω hω t ht i ↦ ?_⟩
  let G := E.supportHistory ω
  have hc := piecewiseComparison_error E.mind.activity.ν_pos ht C.cut C.cells
    C.ordered C.first C.last
    (fun k ↦ (targetLower C k i+targetUpper C k i)/2)
    (fun k ↦ (targetUpper C k i-targetLower C k i)/2)
    (G.target_integrable i H.coe_nonneg)
    (show |mindActivity (G.state 0) i-C.start i| ≤ C.startError i by
      rw [physicalGlobal_state_zero G]; exact C.initial _ (B.start_mem ω (hs hω)) i)
    (fun k hk s hsk ↦ by
      have hh := target_rectangle_own C (hg ω hω).1 (hs hω)
        (fun u hu ↦ ((hg ω hω).2 u hu).1) hk hsk i
      rw [abs_le]
      constructor <;> linarith)
  have hx := G.activity_near_targetConv i
    (fun s hs' ↦ (((hg ω hω).2 s hs').2 (.inr (.inl i))).le) t ht
  change |G.targetConv i t - _| ≤ _ at hc
  change |G.x t i - G.targetConv i t| ≤ _ at hx
  have he : |G.x t i - piecewiseComparison E.mind.activity.ν (C.start i) C.cut
      (fun k ↦ (targetLower C k i+targetUpper C k i)/2) C.cells t| ≤
      Real.exp (-E.mind.activity.ν*t)*C.startError i +
      (∑ k ∈ Finset.range C.cells, comparisonWeight E.mind.activity.ν t (C.cut k) (C.cut (k + 1)) *
        ((targetUpper C k i-targetLower C k i)/2)) + 2*B.allowance (.inr (.inl i)) := by
    exact (abs_sub_le (G.x t i) (G.targetConv i t) _).trans (by linarith)
  have ha := abs_le.mp he
  have hsum : (∑ k ∈ Finset.range C.cells, comparisonWeight E.mind.activity.ν t
      (C.cut k) (C.cut (k + 1))*((targetLower C k i+targetUpper C k i)/2)) =
      ((∑ k ∈ Finset.range C.cells, comparisonWeight E.mind.activity.ν t
        (C.cut k) (C.cut (k + 1))*targetLower C k i) +
      (∑ k ∈ Finset.range C.cells, comparisonWeight E.mind.activity.ν t
        (C.cut k) (C.cut (k + 1))*targetUpper C k i))/2 := by
    simp_rw [← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
  have hdiff : (∑ k ∈ Finset.range C.cells, comparisonWeight E.mind.activity.ν t
      (C.cut k) (C.cut (k + 1))*((targetUpper C k i-targetLower C k i)/2)) =
      ((∑ k ∈ Finset.range C.cells, comparisonWeight E.mind.activity.ν t
        (C.cut k) (C.cut (k + 1))*targetUpper C k i) -
      (∑ k ∈ Finset.range C.cells, comparisonWeight E.mind.activity.ν t
        (C.cut k) (C.cut (k + 1))*targetLower C k i))/2 := by
    simp_rw [← mul_div_assoc, mul_sub, ← Finset.sum_div, Finset.sum_sub_distrib]
  dsimp only [activityLower, activityUpper, piecewiseComparison] at *
  rw [hsum,hdiff] at ha
  constructor
  · apply max_le _ ((G.realPath t).property.1 i)
    change _ ≤ G.x t i
    linarith [ha.1]
  · linarith [ha.2]

end
end MindFormal.A640Standards.ReadObject
