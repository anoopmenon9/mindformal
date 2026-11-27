import MindFormal.Example.ReceiptTiming.Experiment
import MindFormal.Example.ReceiptTiming.Population
import MindFormal.Run.ReceiptTiming.SourceRestriction
import MindFormal.Run.RestartedExcursion

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

def personGround (G : EquationGround Ω (Fin N × Source)) (p : Fin N) :
    EquationGround Ω Source :=
  sourceRestriction G (fun j ↦ (p,j)) (fun _ _ h ↦ (Prod.mk.inj h).2)

theorem loadedSum_bound {ε b : ℝ} (hε : 0 < ε) (hb : 0 ≤ b)
    (G : EquationGround Ω Source) (t : ℝ≥0) (ω : Ω)
    (hB : ∀ j,ε*|G.brownian j t ω| ≤ b) (c : Coord) :
    |loadedSum ((constantNoise ε).matrix c) G.brownian t ω| ≤ b := by
  rcases c with ij | (i | (iba | il))
  · have hrow (j : Source) : (constantNoise ε).matrix (.inl ij) j=
        if j=.inl ij then ε else 0 := by
      by_cases hj : j=.inl ij <;> simp [constantNoise,loading,hj]
    simpa [loadedSum,hrow,ite_mul,abs_mul,abs_of_pos hε] using hB (.inl ij)
  · have hrow (j : Source) : (constantNoise ε).matrix (.inr (.inl i)) j=
        if j=.inr (.inl i) then ε else 0 := by
      by_cases hj : j=.inr (.inl i) <;> simp [constantNoise,loading,hj]
    simpa [loadedSum,hrow,ite_mul,abs_mul,abs_of_pos hε] using hB (.inr (.inl i))
  · have hrow (j : Source) : (constantNoise ε).matrix (.inr (.inr (.inl iba))) j=
        if j=.inr (.inr iba) then ε else 0 := by
      by_cases hj : j=.inr (.inr iba) <;> simp [constantNoise,loading,hj]
    simpa [loadedSum,hrow,ite_mul,abs_mul,abs_of_pos hε] using hB (.inr (.inr iba))
  · simpa [loadedSum,constantNoise,loading] using hb

/-- One original-source event identifies the complete native drivers for
every person and all three arms. Finite null-set intersections add no bill. -/
theorem population_native_drivers (P : Preparation) {ε γ b : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hb : 0 < b)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-56*N*Real.exp (-(b^2/(2*P.H*ε^2))) ≤ G.μ.real good ∧
      ∀ ω ∈ good,∀ p : Fin N,∀ arm : Arm,
        let E := experiment P arm hε hγ (personGround G p) hG
        E.own.data.toPhysicalNoiseData.Good ω ∧
        (∀ t : ℝ≥0,t ≤ P.H → ∀ c,|(E.supportHistory ω).driver t c| ≤ b) ∧
        ∀ t : ℝ≥0,t ≤ P.H → ∀ c,(E.supportHistory ω).driver t c=
          loadedSum ((constantNoise ε).matrix c) (personGround G p).brownian t ω := by
  let E := fun (p : Fin N) (arm : Arm) ↦
    experiment P arm hε hγ (personGround G p) hG
  let full : Set Ω := {ω | ∀ p : Fin N,∀ arm : Arm,
    (E p arm).own.data.toPhysicalNoiseData.Good ω ∧
    ∀ t : ℝ≥0,t ≤ P.H → ∀ c,
      ((E p arm).supportHistory ω).driver t c=
        loadedSum ((constantNoise ε).matrix c) (personGround G p).brownian t ω}
  have ha : ∀ᵐ ω ∂G.μ,ω ∈ full := by
    apply ae_all_iff.mpr
    intro p
    apply ae_all_iff.mpr
    intro arm
    have hg := physicalBrownian_good_ae (E p arm).own.data.toPhysicalNoiseData
    have hc := (E p arm).ownPath_constant (constantNoise ε)
    filter_upwards [hg,hc] with ω hgood hconst
    refine ⟨hgood,fun t ht c ↦ ?_⟩
    rw [(E p arm).own_driver_eq hgood]
    exact hconst t ht c
  have hn : G.μ fullᶜ=0 := ae_iff.mp ha
  have hmfull : MeasurableSet full := by
    simpa only [compl_compl] using (G.filtration.le 0 _ (hG fullᶜ hn)).compl
  obtain ⟨raw,hm,hp,hraw⟩ := population_original_tube N G hG
    ⟨P.H,P.horizon_positive.le⟩ P.horizon_positive ε b hε hb
  have he : raw ∩ full =ᵐ[G.μ] raw := by
    filter_upwards [ha] with ω hω
    simp [hω]
  have hmass : G.μ.real (raw ∩ full)=G.μ.real raw := by
    rw [measureReal_def,measureReal_def,measure_congr he]
  refine ⟨raw ∩ full,hm.inter hmfull,by rw [hmass]; exact hp,?_⟩
  intro ω hω p arm
  refine ⟨(hω.2 p arm).1,(fun t ht c ↦ ?_),(hω.2 p arm).2⟩
  rw [(hω.2 p arm).2 t ht c]
  exact loadedSum_bound hε hb.le (personGround G p) t ω
    (fun j ↦ hraw ω hω.1 p j t ht) c

end
end MindFormal.ReceiptTiming
