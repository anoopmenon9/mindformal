import MindFormal.Run.A617Choice.Finite

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {P : A595Finite.Parameters E a H}
  {C : A595Finite.Read P}

/-- A binary cash query specified entirely by primitive read, box, error,
clock and endpoint bounds. Either clock is allowed. Its release is the
actual carried release, including earlier marks and refractory remainder.
The two ports share their qualification bar; all other outputs are tested.
No answer, successful path, independent reset or event is a field. -/
structure BinaryQuery (C : A595Finite.Read P) where
  clock : Bool
  slot : ℕ
  bounds : A595Finite.RaceBounds C clock
  port : Fin 2 → Fin (N a)
  injective : Function.Injective port
  lower : ℝ
  upper : ℝ
  lower_nonneg : 0 ≤ lower
  ordered : lower ≤ upper
  deadline : upper ≤ H
  released : ∀ ω ∈ P.stream,
    E.observed.nativeRelease H ω a clock slot ∈ Icc lower upper
  bar : ℝ
  masked : ∀ s : MindState (Fin (N a)) (n a) (V a) (Λ a),
    InCorridorBox 0 P.X P.Xr P.W P.v s → ∀ b,
      (E.observed.member a).reads.guards clock (physicalRetract s) (port b) =
        (E.observed.member a).reads.scores clock (physicalRetract s) (port b) - bar
  atEnd : ∃ b, bounds.guardError upper (port b) ≤ bounds.guard upper (port b)
  unoffered : ∀ t ∈ Icc lower upper, ∀ j,
    j ≠ port 0 → j ≠ port 1 → bounds.guard t j < -bounds.guardError t j
  error : ℝ
  error_nonneg : 0 ≤ error
  errors : ∀ t ∈ Icc lower upper, ∀ b, bounds.scoreError t (port b) ≤ error
  scale : ℝ
  scale_pos : 0 < scale
  contrast : ℝ
  contrast_eq : ∀ t ∈ Icc lower upper,
    bounds.score t (port 0) - bounds.score t (port 1) = scale * contrast
  band : ℝ
  band_nonneg : 0 ≤ band
  band_error : 2 * error ≤ scale * band

namespace BinaryQuery
variable (D : BinaryQuery C)

theorem masked_native {ω : Ω} (h : C.Certified ω) {t : ℝ}
    (ht : t ∈ Icc 0 (H : ℝ)) (b : Fin 2) :
    E.observed.nativeGuard H ω a D.clock t (D.port b) =
      E.observed.nativeScore H ω a D.clock t (D.port b) - D.bar := by
  unfold ObservedContinuation.nativeGuard ObservedContinuation.nativeScore
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ht]
  exact D.masked _ (h.box _ (Real.toNNReal_le_iff_le_coe.mpr ht.2)) b

/-- Even inside the unresolved band the actual query returns one of the
two ports. Outside the band the literal native maximum has the certified
sign. Qualification, earliest hit, all rivals and the carried clock are
proved from the primitive bounds rather than supplied as an answer. -/
theorem native {ω : Ω} (h : C.Certified ω) :
    ∃ t ∈ Icc D.lower D.upper, ∃ b : Fin 2,
      (E.observed.records H ω a D.clock).val.val D.slot = (t, Sum.inl (D.port b)) ∧
      (D.band < D.contrast → b = 0) ∧ (D.contrast < -D.band → b = 1) := by
  let S := E.observed.nativeSearch H ω a D.clock D.slot
  have hr := D.released ω h.stream
  have huH : D.upper ∈ Icc 0 (H : ℝ) :=
    ⟨D.lower_nonneg.trans D.ordered, D.deadline⟩
  obtain ⟨endPort, hend⟩ := D.atEnd
  have hqual : 0 ≤ E.observed.nativeGuard H ω a D.clock D.upper (D.port endPort) := by
    have hb := (abs_le.mp (h.guard D.bounds huH (D.port endPort))).1
    linarith
  have hex : ∃ t j, S.event = some (t, j) := by
    cases he : S.event with
    | none => exact False.elim (not_lt_of_ge hqual
        (S.deferred he D.upper ⟨hr.2, D.deadline⟩ (D.port endPort)))
    | some p => exact ⟨p.1, p.2, rfl⟩
  obtain ⟨t, j, he⟩ := hex
  have ha := S.attained t j he
  have htu : t ≤ D.upper := by
    by_contra hn
    exact not_lt_of_ge hqual
      (S.earliest t j he D.upper hr.2 (lt_of_not_ge hn) (D.port endPort))
  have ht : t ∈ Icc D.lower D.upper := ⟨hr.1.trans ha.1, htu⟩
  have htH : t ∈ Icc 0 (H : ℝ) :=
    ⟨D.lower_nonneg.trans ht.1, ht.2.trans D.deadline⟩
  have hp : ∃ b : Fin 2, j = D.port b := by
    by_cases h0 : j = D.port 0
    · exact ⟨0, h0⟩
    by_cases h1 : j = D.port 1
    · exact ⟨1, h1⟩
    have hb := (abs_le.mp (h.guard D.bounds htH j)).2
    have hn := D.unoffered t ht j h0 h1
    exact False.elim (by linarith [ha.2.2])
  obtain ⟨b, rfl⟩ := hp
  have hs0 := abs_le.mp (h.score D.bounds htH (D.port 0))
  have hs1 := abs_le.mp (h.score D.bounds htH (D.port 1))
  have hc := D.contrast_eq t ht
  have he0 := D.errors t ht 0
  have he1 := D.errors t ht 1
  refine ⟨t, ht, b, ?_, ?_, ?_⟩
  · rw [E.observed.native_record_slot, he]
  · intro hpos
    have hdiff : E.observed.nativeScore H ω a D.clock t (D.port 1) <
        E.observed.nativeScore H ω a D.clock t (D.port 0) := by
      have hh := mul_lt_mul_of_pos_left hpos D.scale_pos
      linarith [D.band_error, hs0.1, hs1.2]
    fin_cases b
    · rfl
    · have hq : 0 ≤ E.observed.nativeGuard H ω a D.clock t (D.port 0) := by
        rw [D.masked_native h htH 0]
        have hq1 : 0 ≤ E.observed.nativeGuard H ω a D.clock t (D.port 1) := ha.2.2
        rw [D.masked_native h htH 1] at hq1
        linarith
      exact False.elim (not_lt_of_ge (S.maximal t (D.port 1) he (D.port 0) hq) hdiff)
  · intro hneg
    have hdiff : E.observed.nativeScore H ω a D.clock t (D.port 0) <
        E.observed.nativeScore H ω a D.clock t (D.port 1) := by
      have hh := mul_lt_mul_of_pos_left hneg D.scale_pos
      linarith [D.band_error, hs0.2, hs1.1]
    fin_cases b
    · have hq : 0 ≤ E.observed.nativeGuard H ω a D.clock t (D.port 1) := by
        rw [D.masked_native h htH 1]
        have hq0 : 0 ≤ E.observed.nativeGuard H ω a D.clock t (D.port 0) := ha.2.2
        rw [D.masked_native h htH 0] at hq0
        linarith
      exact False.elim (not_lt_of_ge (S.maximal t (D.port 0) he (D.port 1) hq) hdiff)
    · rfl

end BinaryQuery
end
end MindFormal.A617Choice
