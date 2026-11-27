import MindFormal.Run.A771GlobalWellPosed.Push
set_option linter.style.header false

/-!
02.12, G01: **the focus pulse's endpoint conventions.** The pulse of a focus history may be taken
with either endpoint of each window `[a, a + ρ]` closed or open (`historyEndpointPulse`; closed
left and open right is the native pulse). Off the countably many window endpoints of a history
the conventions agree, so at almost every time (`historyEndpointPulse_ae`); the predictable
version of the pulse along a process's own focus record is therefore the same under every
convention (`endpointArgs_eq`), and so are the mind's own coefficients read along it
(`ownCoeffE`), its free path and its reflected path. A process solves the equation with one
convention exactly when it solves it with the native one (`solvesOwnE_iff`), and its free path and
push are the same (`levelFreeE_eq`).
-/

namespace MindFormal.A771GlobalWellPosed
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)
open MindFormal.StateMindData MindFormal.ItoFiltration

open Classical in
/-- 02.12: **the pulse of a focus history with endpoint conventions**: one on a content's window
after each of its focus events, the window's left end closed when `l` and its right end closed
when `r`. -/
def historyEndpointPulse {C : Type*} (ρ : ℝ) (l r : Bool) (h : FiniteActionHistory C) (t : ℝ)
    (i : C) : ℝ :=
  if ∃ k, (h.val k).2 = Sum.inl i ∧ (if l then (h.val k).1 ≤ t else (h.val k).1 < t) ∧
      (if r then t ≤ (h.val k).1 + ρ else t < (h.val k).1 + ρ) then 1 else 0

open Classical in
/-- The native pulse is the convention closed on the left and open on the right. -/
theorem historyEndpointPulse_native {C : Type*} (ρ : ℝ) (h : FiniteActionHistory C) :
    historyEndpointPulse ρ true false h = historyPulse ρ h := by
  funext t i
  simp [historyEndpointPulse, historyPulse]

/-- **Off the window endpoints, the conventions agree.** -/
theorem historyEndpointPulse_off {C : Type*} (ρ : ℝ) (l r : Bool) (h : FiniteActionHistory C)
    {t : ℝ} (ht : ∀ k, t ≠ (h.val k).1 ∧ t ≠ (h.val k).1 + ρ) :
    historyEndpointPulse ρ l r h t = historyPulse ρ h t := by
  classical
  funext i
  have hiff : (∃ k, (h.val k).2 = Sum.inl i ∧ (if l then (h.val k).1 ≤ t else (h.val k).1 < t) ∧
      (if r then t ≤ (h.val k).1 + ρ else t < (h.val k).1 + ρ)) ↔
      (∃ k, (h.val k).2 = Sum.inl i ∧ (h.val k).1 ≤ t ∧ t < (h.val k).1 + ρ) := by
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    have h1 : (if l then (h.val k).1 ≤ t else (h.val k).1 < t) ↔ (h.val k).1 ≤ t := by
      cases l
      · exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle (Ne.symm (ht k).1)⟩
      · exact Iff.rfl
    have h2 : (if r then t ≤ (h.val k).1 + ρ else t < (h.val k).1 + ρ) ↔ t < (h.val k).1 + ρ := by
      cases r
      · exact Iff.rfl
      · exact ⟨fun hle ↦ lt_of_le_of_ne hle (ht k).2, le_of_lt⟩
    rw [h1, h2]
  unfold historyEndpointPulse historyPulse
  by_cases H : ∃ k, (h.val k).2 = Sum.inl i ∧ (h.val k).1 ≤ t ∧ t < (h.val k).1 + ρ
  · rw [ite_eq_left (hiff.mpr H), ite_eq_left H]
  · rw [ite_eq_right (fun h' ↦ H (hiff.mp h')), ite_eq_right H]

/-- **At almost every time, the conventions agree.** -/
theorem historyEndpointPulse_ae {C : Type*} (ρ : ℝ) (l r : Bool) (h : FiniteActionHistory C) :
    ∀ᵐ s : ℝ≥0 ∂timeMeasure,
      historyEndpointPulse ρ l r h (s : ℝ) = historyPulse ρ h (s : ℝ) := by
  have hnull : ∀ k : ℕ, ∀ᵐ s : ℝ≥0 ∂timeMeasure,
      (s : ℝ) ≠ (h.val k).1 ∧ (s : ℝ) ≠ (h.val k).1 + ρ := by
    intro k
    have hpt : ∀ a : ℝ, ∀ᵐ s : ℝ≥0 ∂timeMeasure, (s : ℝ) ≠ a := by
      intro a
      by_cases ha : 0 ≤ a
      · set p : ℝ≥0 := ⟨a, ha⟩ with hp
        have hz : ∀ᵐ s : ℝ≥0 ∂timeMeasure, s ≠ p := by
          refine ae_iff.mpr ?_
          simpa using MathFin.ItoIntegralL2.timeMeasure_singleton p
        filter_upwards [hz] with s hs heq
        exact hs (NNReal.eq heq)
      · exact Eventually.of_forall fun s hs ↦ ha (hs ▸ s.coe_nonneg)
    filter_upwards [hpt (h.val k).1, hpt ((h.val k).1 + ρ)] with s h1 h2 using ⟨h1, h2⟩
  filter_upwards [ae_all_iff.mpr hnull] with s hs
  exact historyEndpointPulse_off ρ l r h hs

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T]
  [Fintype Λ] [Fintype J] (M : StateMindData Ω N n T Λ J)
  {X : ℝ≥0 → Ω → MindState (Fin N) n T Λ} (hX : ∀ ω, Continuous fun t ↦ X t ω)
  (hXa : StronglyAdapted M.filtration X)

/-- 02.12: the pulse of a process's own focus record under endpoint conventions, read after
time zero. -/
def ownPulseE (l r : Bool) (s : ℝ≥0) (ω : Ω) : Fin N → ℝ :=
  if (0 : WithTop ℝ≥0) < s then
    historyEndpointPulse (M.pause true) l r ((ownRecs M hX ω) true).val s else 0

/-- 02.12: the arguments the mind's coefficients read along a process under the pulse's endpoint
conventions. -/
def endpointArgs (l r : Bool) (z : ℝ≥0 × Ω) (x : MindState (Fin N) n T Λ) :
    MindArguments (Fin N) n T Λ :=
  (clampBox M.inputBound (predVersion (pieceInput M.world M.inputBound (fun _ ↦ 0)
      (ownRecs M hX)) z),
    clampBox 1 (predVersion (ownPulseE M hX l r) z), clampBox M.radius x)

/-- **Under every endpoint convention the coefficients read the same arguments.** -/
theorem endpointArgs_eq (l r : Bool) :
    endpointArgs M hX l r = M.pieceArgs (fun _ ↦ 0) (ownRecs M hX) := by
  funext z x
  obtain ⟨s, ω⟩ := z
  have hq : ∀ᵐ s' ∂timeMeasure, s' ∈ Ioc 0 s →
      ownPulseE M hX l r s' ω = piecePulse (M.pause true) (fun _ ↦ 0) (ownRecs M hX) s' ω := by
    filter_upwards [historyEndpointPulse_ae (M.pause true) l r ((ownRecs M hX ω) true).val]
      with s' hs' _
    simp only [ownPulseE, piecePulse]
    split_ifs
    · exact hs'
    · rfl
  simp only [endpointArgs, pieceArgs, predVersion_congr_ae hq le_rfl]

include hXa in
/-- **02.12, G01: the mind's own coefficients along a process, under the pulse's endpoint
conventions.** -/
def ownCoeffE (l r : Bool) : ItoFiltration.LocalCoeff M.filtration
    (CoordinateIndex (Fin N) n T Λ) J where
  drift z x := M.driftMap (endpointArgs M hX l r z x)
  amp z x := M.amp (endpointArgs M hX l r z x)
  drift_meas x := by
    simp only [endpointArgs_eq]
    exact (ownCoeff M hX hXa).drift_meas x
  amp_meas x := by
    simp only [endpointArgs_eq]
    exact (ownCoeff M hX hXa).amp_meas x
  lip _ := M.pieceLip
  drift_lip R z := by
    simp only [endpointArgs_eq]
    exact (ownCoeff M hX hXa).drift_lip R z
  amp_lip R z := by
    simp only [endpointArgs_eq]
    exact (ownCoeff M hX hXa).amp_lip R z
  K := M.pieceBound
  drift_growth z x := by
    simp only [endpointArgs_eq]
    exact (ownCoeff M hX hXa).drift_growth z x
  amp_growth z x := by
    simp only [endpointArgs_eq]
    exact (ownCoeff M hX hXa).amp_growth z x

theorem ownCoeffE_agree (l r : Bool) (R : ℝ≥0) (z : ℝ≥0 × Ω) (x : MindState (Fin N) n T Λ) :
    ((ownCoeffE M hX hXa l r).truncate R).drift z x =
        ((ownCoeff M hX hXa).truncate R).drift z x ∧
      ((ownCoeffE M hX hXa l r).truncate R).amp z x =
        ((ownCoeff M hX hXa).truncate R).amp z x := by
  refine ⟨?_, ?_⟩
  · change M.driftMap (endpointArgs M hX l r z (clampBox R x)) = _
    rw [endpointArgs_eq]
    rfl
  · change M.amp (endpointArgs M hX l r z (clampBox R x)) = _
    rw [endpointArgs_eq]
    rfl

variable {M}

/-- **02.12, G01: a process solves the mind's equation at a bridge under the pulse's endpoint
conventions** `l` (window closed on the left) and `r` (closed on the right). -/
def SolvesOwnE (l r : Bool) (x₀ : Ω → MindState (Fin N) n T Λ) : Prop :=
  (∀ᵐ ω ∂M.μ, X 0 ω = x₀ ω) ∧
    ∀ᵐ ω ∂M.μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ownExit M hX ω → t ≤ M.horizon →
      X t ω = ((ownCoeffE M hX hXa l r).truncate M.radius).solPath M.sources
        M.ranges.pathReflection x₀ (clampLp hX hXa) t ω

/-- **Changing only the pulse's endpoint conventions changes nothing**: a process solves the
equation under any convention exactly when it solves it under the native one. -/
theorem solvesOwnE_iff (l r : Bool) (x₀ : Ω → MindState (Fin N) n T Λ) :
    SolvesOwnE hX hXa l r x₀ ↔ SolvesOwn hX hXa x₀ := by
  have := M.probability
  have h := solPath_congr_coeff (B := M.sources) ((ownCoeffE M hX hXa l r).truncate M.radius)
    ((ownCoeff M hX hXa).truncate M.radius) M.ranges.pathReflection x₀ (clampLp hX hXa)
    (Eventually.of_forall fun ω ↦ Eventually.of_forall fun s x ↦
      ownCoeffE_agree M hX hXa l r M.radius (s, ω) x)
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h0, ?_⟩
    filter_upwards [h1, h] with ω h1 h2 t ht htH
    rw [h1 t ht htH, h2 t]
  · rintro ⟨h0, h1⟩
    refine ⟨h0, ?_⟩
    filter_upwards [h1, h] with ω h1 h2 t ht htH
    rw [h1 t ht htH, h2 t]

/-- 02.12: a process's free path at a bridge under the pulse's endpoint conventions. -/
def levelFreeE (l r : Bool) (x₀ : Ω → MindState (Fin N) n T Λ) (t : ℝ≥0) (ω : Ω) :
    MindState (Fin N) n T Λ :=
  ((ownCoeffE M hX hXa l r).truncate M.radius).freePath M.sources x₀ (clampLp hX hXa) t ω

/-- 02.12: the floor's push of a process at a bridge under the pulse's endpoint conventions. -/
def levelPushE (l r : Bool) (x₀ : Ω → MindState (Fin N) n T Λ) (t : ℝ≥0) (ω : Ω) :
    MindState (Fin N) n T Λ :=
  X t ω - levelFreeE hX hXa l r x₀ t ω

/-- **Under every endpoint convention the free path and the push are the native ones**, almost
surely at every time. -/
theorem levelFreeE_eq (l r : Bool) (x₀ : Ω → MindState (Fin N) n T Λ) :
    ∀ᵐ ω ∂M.μ, ∀ t, levelFreeE hX hXa l r x₀ t ω = levelFree hX hXa x₀ t ω ∧
      levelPushE hX hXa l r x₀ t ω = levelPush hX hXa x₀ t ω := by
  have := M.probability
  filter_upwards [freePath_congr_coeff (B := M.sources)
    ((ownCoeffE M hX hXa l r).truncate M.radius) ((ownCoeff M hX hXa).truncate M.radius) x₀
    (clampLp hX hXa) (Eventually.of_forall fun ω ↦ Eventually.of_forall fun s x ↦
      ownCoeffE_agree M hX hXa l r M.radius (s, ω) x)] with ω h t
  exact ⟨h t, by simp only [levelPushE, levelPush, levelFreeE, levelFree, h t]⟩

end
end MindFormal.A771GlobalWellPosed
