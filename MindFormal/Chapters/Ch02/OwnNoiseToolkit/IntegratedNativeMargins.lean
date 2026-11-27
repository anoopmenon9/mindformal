import MindFormal.Chapters.Ch02.MatchedSaving.NativeMargins
import MindFormal.Chapters.Ch02.OwnNoiseToolkit.IntegratedReadCertificate
set_option linter.style.header false

namespace MindFormal.MatchedSaving
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} {B : IntegratedBox E H}

namespace IntegratedReadCertificate
variable {C : IntegratedPreparationComparison B} (R : IntegratedReadCertificate C)

def ratio (ω : Ω) : ℝ := R.head ω R.go / R.head ω R.stay
def cutoff (ω : Ω) : ℝ := C.target ω R.go / C.target ω R.stay
def radius (ω : Ω) : ℝ :=
  (R.error ω R.go + R.cutoff ω * R.error ω R.stay) / R.head ω R.stay

/-- Pointwise first V transport from the derived read inequalities.
It retains actual record identity, binary completion and both inner margins. -/
theorem native_on_barriers {ω : Ω} (hstream : ω ∈ B.stream)
    (bars : ∀ t ∈ Icc (0 : ℝ) H,
      (∀ i, i = R.go ∨ i = R.stay →
        (C.reference ω i t ≤ R.head ω i - R.error ω i → guard (E := E) ω t i < 0) ∧
        (R.head ω i + R.error ω i ≤ C.reference ω i t → 0 ≤ guard (E := E) ω t i)) ∧
      (∀ i, i ≠ R.go → i ≠ R.stay → guard (E := E) ω t i < 0))
    (targets : 0 < C.target ω R.go ∧ 0 < C.target ω R.stay)
    (deadline : R.head ω R.stay + R.error ω R.stay < C.reference ω R.stay H) :
    (∃ t ∈ Icc (0 : ℝ) H, E.supportRecord H false 0 ω = (t, Sum.inl R.go) ∨
      E.supportRecord H false 0 ω = (t, Sum.inl R.stay)) ∧
    (R.ratio ω < R.cutoff ω - R.radius ω →
      ∃ t ∈ Icc (0 : ℝ) H, E.supportRecord H false 0 ω = (t, Sum.inl R.go)) ∧
    (R.cutoff ω + R.radius ω < R.ratio ω →
      ∃ t ∈ Icc (0 : ℝ) H, E.supportRecord H false 0 ω = (t, Sum.inl R.stay)) := by
  let G := E.supportHistory ω
  let S := zeroRelease ((G.native H false).search 0) (G.native H false).initial_release
  have hev : S.event = ((G.native H false).search 0).event := zeroRelease_event _ _
  have convert_event (i : Fin N) (h : ∃ t ∈ Icc (0 : ℝ) H, S.event = some (t,i)) :
      ∃ t ∈ Icc (0 : ℝ) H, E.supportRecord H false 0 ω = (t,Sum.inl i) := by
    obtain ⟨t, ht, he⟩ := h
    exact ⟨t, ht, (E.support_record_event_iff H false 0 ω t i).mpr (hev.symm.trans he)⟩
  have response (i : Fin N) (hi : i = R.go ∨ i = R.stay) :
      0 < R.error ω i ∧ 0 < R.head ω i := by
    have he := (activity_budget_positive C.Ex_nonneg C.Ev_nonneg
      (R.slope_pos ω hstream i hi) (R.lip_nonneg ω hstream i hi)
      (R.budget ω hstream i hi)).1
    exact ⟨he, he.trans (R.error_lt ω hstream i hi)⟩
  have eg := response R.go (Or.inl rfl)
  have en := response R.stay (Or.inr rfl)
  have hglo : 0 < R.head ω R.go - R.error ω R.go :=
    sub_pos.mpr (R.error_lt ω hstream R.go (Or.inl rfl))
  have hnlo : 0 < R.head ω R.stay - R.error ω R.stay :=
    sub_pos.mpr (R.error_lt ω hstream R.stay (Or.inr rfl))
  have hgp : 0 < R.head ω R.go + R.error ω R.go := add_pos eg.2 eg.1
  have hnp : 0 < R.head ω R.stay + R.error ω R.stay := add_pos en.2 en.1
  have ta := targets
  have rivals := fun t ht i hi hj ↦ (bars t ht).2 i hi hj
  have upperG := fun t ht hh ↦ ((bars t ht).1 R.go (Or.inl rfl)).2 hh
  have upperN := fun t ht hh ↦ ((bars t ht).1 R.stay (Or.inr rfl)).2 hh
  have lowerG := fun t ht hh ↦ ((bars t ht).1 R.go (Or.inl rfl)).1 hh
  have lowerN := fun t ht hh ↦ ((bars t ht).1 R.stay (Or.inr rfl)).1 hh
  have hnH := deadline
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨t, ht, he⟩ := native_binary_reply R.go R.stay S H.coe_nonneg
      (upperN H ⟨H.coe_nonneg, le_rfl⟩ hnH.le) rivals
    rcases he with he | he
    · obtain ⟨t, ht, he⟩ := convert_event R.go ⟨t,ht,he⟩
      exact ⟨t,ht,Or.inl he⟩
    · obtain ⟨t, ht, he⟩ := convert_event R.stay ⟨t,ht,he⟩
      exact ⟨t,ht,Or.inr he⟩
  · intro hy
    have hi : (R.head ω R.go + R.error ω R.go) /
        (R.head ω R.stay - R.error ω R.stay) < R.cutoff ω :=
      (inner_yes_ratio en.2 (R.error_lt ω hstream R.stay (Or.inr rfl))).mp hy
    have hN : R.head ω R.stay - R.error ω R.stay < C.reference ω R.stay H := by
      linarith
    obtain ⟨hr, _, htN, htH⟩ := earlier_passage E.mind.activity.ν_pos ta.1 ta.2 hgp hnlo hN hi
    have hGH : R.head ω R.go + R.error ω R.go < C.reference ω R.go H := by
      have hmono := referenceActivity_strictMono E.mind.activity.ν_pos ta.1 (htN.trans_le htH)
      rw [referenceActivity_at_passage E.mind.activity.ν_pos hgp hr] at hmono
      exact hmono
    have sep : (R.head ω R.go + R.error ω R.go) / C.target ω R.go <
        (R.head ω R.stay - R.error ω R.stay) / C.target ω R.stay := by
      have hc := (div_lt_div_iff₀ hnlo ta.2).mp hi
      exact (div_lt_div_iff₀ ta.1 ta.2).mpr (by nlinarith)
    apply convert_event R.go
    exact native_barrier_first R.go R.stay E.mind.activity.ν_pos ta.1 ta.2 hgp hGH sep S
      upperG (fun t ht hh ↦ lowerN t ht hh.le) rivals
  · intro hn
    have hi : R.cutoff ω < (R.head ω R.go - R.error ω R.go) /
        (R.head ω R.stay + R.error ω R.stay) :=
      (inner_no_ratio en.2 hnp).mp hn
    have sep : (R.head ω R.stay + R.error ω R.stay) / C.target ω R.stay <
        (R.head ω R.go - R.error ω R.go) / C.target ω R.go := by
      have hc := (div_lt_div_iff₀ ta.2 hnp).mp hi
      exact (div_lt_div_iff₀ ta.2 ta.1).mpr (by nlinarith)
    apply convert_event R.stay
    exact native_barrier_first R.stay R.go E.mind.activity.ν_pos ta.2 ta.1 hnp hnH sep S
      upperN (fun t ht hh ↦ lowerG t ht hh.le)
      (fun t ht i hi hj ↦ rivals t ht i hj hi)


/-- M9 on the original first V record, including binary completion inside
the strip. Its event and every read barrier are constructed from primitive
coefficient tests. This theorem uses arbitrary state-stopped integrated brackets;
the original native record is constructed from primitive read tests. -/
theorem native_event (hH : H ≤ E.horizon)
    (targets : ∀ ω ∈ B.stream, 0 < C.target ω R.go ∧ 0 < C.target ω R.stay)
    (deadline : ∀ ω ∈ B.stream,
      R.head ω R.stay + R.error ω R.stay < C.reference ω R.stay H) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1 - B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,
        (∃ t ∈ Icc (0 : ℝ) H, E.supportRecord H false 0 ω = (t, Sum.inl R.go) ∨
          E.supportRecord H false 0 ω = (t, Sum.inl R.stay)) ∧
        (R.ratio ω < R.cutoff ω - R.radius ω →
          ∃ t ∈ Icc (0 : ℝ) H, E.supportRecord H false 0 ω = (t, Sum.inl R.go)) ∧
        (R.cutoff ω + R.radius ω < R.ratio ω →
          ∃ t ∈ Icc (0 : ℝ) H, E.supportRecord H false 0 ω = (t, Sum.inl R.stay)) := by
  obtain ⟨good, hm, hs, hp, hg⟩ := R.event hH
  refine ⟨good, hm, hs, hp, fun ω hω ↦ ?_⟩
  exact R.native_on_barriers (hs hω) (hg ω hω) (targets ω (hs hω))
    (deadline ω (hs hω))

end IntegratedReadCertificate
end
end MindFormal.MatchedSaving
