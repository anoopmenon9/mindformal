import MindTag
import MindFormal.Chapters.Ch18.A641Awareness.MeanSpectral

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory GroupsWorld GivenCompleteHistory Module Submodule Set
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : History (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) (hB:=hB))

/-- C: the paid linear instrument implication (2.7). The displayed
implementation equality is the independently certified transmission/read
hold from the source: Kout is the declared recipient's scored mean map,
and Ωmsg includes all residual native communication, acquisition, timing,
continuing writes, competing load, read and execution costs. Its existence
or smallness is not inferred from stacking. Any private support channel
must be retained in this equality or in Ωmsg. Arbitrary nonlinear decoders
are outside this particular linear-rank comparison. -/
@[clause "19.30" 8]
theorem result_19_30_8_L645 {C D : Type*} [Fintype C] [Fintype D]
    {R : A → Type*} [∀ a,Fintype (R a)]
    (lower : ∀ a i j,(E.normal.range a).lower (.inl (i,j))=none)
    (upper : ∀ a i j,(E.normal.range a).upper (.inl (i,j))=none)
    (row : (a : A) → R a → Fin (N a)) (column : (a : A) → C → Fin (N a)) :
    ∀ᵐ ω ∂μ,∀ H : ℝ≥0,0 < H → ∃ k : ℕ,H ≤ (E.equations.window k).time ω ∧
      ∀ _h : ∀ (r : (a : A) × R a),MeanRowHold E H ω r.1 (row r.1 r.2) (column r.1),
      ∀ (L : Matrix D ((a : A) × R a) ℝ) (Ωmsg Kout Ktarget : Matrix D C ℝ),
      Kout=L*meanInstrument E (fun r : (a : A) × R a ↦ r.1) (fun r ↦ row r.1 r.2)
        (fun r ↦ column r.1) H ω+Ωmsg →
      let m := finrank ℝ (span ℝ (range (groupMeanPresence E column H ω)))
      let εrem := instrumentBill E (fun r : (a : A) × R a ↦ r.1) (fun r ↦ row r.1 r.2)
        (fun r ↦ column r.1) k H ω
      matrixTail Kout m ≤ ‖(Matrix.toEuclideanLin L).toContinuousLinearMap‖*εrem+matrixNorm Ωmsg ∧
      max (matrixTail Ktarget m-‖(Matrix.toEuclideanLin L).toContinuousLinearMap‖*εrem-
        matrixNorm Ωmsg) 0 ≤ matrixNorm (Kout-Ktarget) := by
  filter_upwards [result_19_30_7_L645 E lower upper row column] with ω he H hH
  obtain ⟨k,hk,hh⟩ := he H hH
  refine ⟨k,hk,fun h L Ωmsg Kout Ktarget hkout ↦ ?_⟩
  obtain ⟨hm,hp,_,_,ho⟩ := hh h
  exact decoder_bill _ _ _ L Ωmsg Kout Ktarget hp hm hkout ho

end
end MindFormal.A641Awareness
