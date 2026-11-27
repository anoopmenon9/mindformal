import MindTag
import MindFormal.Run.A641Awareness.MeanStack
import MindFormal.Tools.A641Awareness.MatrixBills
import MindFormal.Chapters.Ch18.A641Awareness.GroupRank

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
  (lower : ∀ a i j,(E.normal.range a).lower (.inl (i,j))=none)
  (upper : ∀ a i j,(E.normal.range a).upper (.inl (i,j))=none)

include lower upper

/-- C: (2.3), for any fixed monitored receiving rows and sender columns
of an actual finite native history. The rank-one term uses the common
mean trace presence; the remainder and its printed bill retain both
complete covariances, endpoint change and the actual stopped original
innovation. This is pathwise accounting, with no centering assumption. -/
@[clause "19.30" 2]
theorem result_19_30_2_L645 {R C : Type*} [Fintype R] [Fintype C]
    (a : A) (row : R → Fin (N a)) (column : C → Fin (N a)) :
    ∀ᵐ ω ∂μ,∀ H : ℝ≥0,0 < H → ∃ k : ℕ,H ≤ (E.equations.window k).time ω ∧
      ∀ _h : ∀ r,MeanRowHold E H ω a (row r) column,
      let M := meanInstrument E (fun _ : R ↦ a) row (fun _ ↦ column) H ω
      let P := principalInstrument E (fun _ : R ↦ a) row (fun _ ↦ column) H ω
      let O := remainderInstrument E (fun _ : R ↦ a) row (fun _ ↦ column) k H ω
      M=P+O ∧ P.rank ≤ 1 ∧ matrixTail M 1 ≤ matrixNorm O ∧
        matrixNorm O ≤ instrumentBill E (fun _ : R ↦ a) row (fun _ ↦ column) k H ω := by
  filter_upwards [finite_instrument_mean E lower upper (fun _ : R ↦ a) row (fun _ ↦ column)]
    with ω he H hH
  obtain ⟨k,hk,hh⟩ := he H hH
  refine ⟨k,hk,fun h ↦ ?_⟩
  obtain ⟨hm,ho⟩ := hh h
  have hp : (principalInstrument E (fun _ : R ↦ a) row (fun _ ↦ column) H ω).rank ≤ 1 :=
    Matrix.rank_vecMulVec_le
      (fun r ↦ timeMean H (meanForce E a ω (row r))/timeMean H (loss E a ω (row r)))
      (fun j ↦ timeMean H (meanPresence E a ω (column j)))
  refine ⟨hm,hp,?_,ho⟩
  have he' := matrixTail_le (meanInstrument E (fun _ : R ↦ a) row (fun _ ↦ column) H ω)
    (principalInstrument E (fun _ : R ↦ a) row (fun _ ↦ column) H ω) hp
  have hd : meanInstrument E (fun _ : R ↦ a) row (fun _ ↦ column) H ω-
      principalInstrument E (fun _ : R ↦ a) row (fun _ ↦ column) H ω=
      remainderInstrument E (fun _ : R ↦ a) row (fun _ ↦ column) k H ω := by rw [hm];abel
  rwa [hd] at he'

/-- C: the calibrated relation-instrument bill (2.5), and its exact
orthonormal two-direction normalization. The target and tolerance are
registered in the same rows, columns and units. No nonlinear-computation
lower bound, native decoder or convergence is inferred. -/
@[clause "19.30" 4]
theorem result_19_30_4_L645 {R C : Type*} [Fintype R] [Fintype C]
    (a : A) (row : R → Fin (N a)) (column : C → Fin (N a)) :
    matrixTail (1 : Matrix (Fin 2) (Fin 2) ℝ) 1=1 ∧
    (∀ᵐ ω ∂μ,∀ H : ℝ≥0,0 < H → ∃ k : ℕ,H ≤ (E.equations.window k).time ω ∧
      ∀ _h : ∀ r,MeanRowHold E H ω a (row r) column,
      ∀ (K : Matrix R C ℝ) (εcal : ℝ),
        matrixNorm (meanInstrument E (fun _ : R ↦ a) row (fun _ ↦ column) H ω-K) ≤ εcal →
        matrixTail K 1 ≤ εcal+
          instrumentBill E (fun _ : R ↦ a) row (fun _ ↦ column) k H ω) := by
  refine ⟨identity_two_tail,?_⟩
  filter_upwards [result_19_30_2_L645 E lower upper a row column] with ω he H hH
  obtain ⟨k,hk,hh⟩ := he H hH
  refine ⟨k,hk,fun h K εcal hcal ↦ ?_⟩
  obtain ⟨hm,hp,_,ho⟩ := hh h
  exact calibration_bill _ _ _ K hp hm hcal ho

/-- The explicit unit two-direction consequence of the same native bill. -/
theorem identity_calibration_bill (a : A) (row column : Fin 2 → Fin (N a)) :
    ∀ᵐ ω ∂μ,∀ H : ℝ≥0,0 < H → ∃ k : ℕ,H ≤ (E.equations.window k).time ω ∧
      ∀ _h : ∀ r,MeanRowHold E H ω a (row r) column,∀ εcal : ℝ,
      matrixNorm (meanInstrument E (fun _ : Fin 2 ↦ a) row (fun _ ↦ column) H ω-1) ≤ εcal →
      1-εcal ≤ instrumentBill E (fun _ : Fin 2 ↦ a) row (fun _ ↦ column) k H ω := by
  filter_upwards [(result_19_30_4_L645 E lower upper a row column).2] with ω he H hH
  obtain ⟨k,hk,hh⟩ := he H hH
  refine ⟨k,hk,fun h εcal hcal ↦ ?_⟩
  have hb := hh h 1 εcal hcal
  rw [identity_two_tail] at hb
  linarith

/-- C: (2.6) for the full finite interacting group on its declared
aligned columns. Rank counts independent mean-presence directions;
all native row remainders enter the single summed bill. -/
@[clause "19.30" 7]
theorem result_19_30_7_L645 {C : Type*} [Fintype C]
    {R : A → Type*} [∀ a,Fintype (R a)]
    (row : (a : A) → R a → Fin (N a)) (column : (a : A) → C → Fin (N a)) :
    ∀ᵐ ω ∂μ,∀ H : ℝ≥0,0 < H → ∃ k : ℕ,H ≤ (E.equations.window k).time ω ∧
      ∀ _h : ∀ (r : (a : A) × R a),MeanRowHold E H ω r.1 (row r.1 r.2) (column r.1),
      let M := meanInstrument E (fun r : (a : A) × R a ↦ r.1) (fun r ↦ row r.1 r.2)
        (fun r ↦ column r.1) H ω
      let P := stackedPrincipal (groupMeanPresence E column H ω) (groupMeanMultiplier E row H ω)
      let O := remainderInstrument E (fun r : (a : A) × R a ↦ r.1) (fun r ↦ row r.1 r.2)
        (fun r ↦ column r.1) k H ω
      let m := finrank ℝ (span ℝ (range (groupMeanPresence E column H ω)))
      M=P+O ∧ P.rank ≤ m ∧ m ≤ Fintype.card A ∧
        matrixTail M m ≤ matrixNorm O ∧ matrixNorm O ≤
          instrumentBill E (fun r : (a : A) × R a ↦ r.1) (fun r ↦ row r.1 r.2)
            (fun r ↦ column r.1) k H ω := by
  filter_upwards [finite_instrument_mean E lower upper (fun r : (a : A) × R a ↦ r.1)
    (fun r ↦ row r.1 r.2) (fun r ↦ column r.1)] with ω he H hH
  obtain ⟨k,hk,hh⟩ := he H hH
  refine ⟨k,hk,fun h ↦ ?_⟩
  obtain ⟨hm,ho⟩ := hh h
  have hp := stackedPrincipal_rank (groupMeanPresence E column H ω) (groupMeanMultiplier E row H ω)
  refine ⟨hm,hp.1,hp.2,?_,ho⟩
  have hb := matrixTail_le
    (meanInstrument E (fun r : (a : A) × R a ↦ r.1) (fun r ↦ row r.1 r.2)
      (fun r ↦ column r.1) H ω)
    (stackedPrincipal (groupMeanPresence E column H ω) (groupMeanMultiplier E row H ω)) hp.1
  have he' : meanInstrument E (fun r : (a : A) × R a ↦ r.1) (fun r ↦ row r.1 r.2)
      (fun r ↦ column r.1) H ω-
      stackedPrincipal (groupMeanPresence E column H ω) (groupMeanMultiplier E row H ω)=
      remainderInstrument E (fun r : (a : A) × R a ↦ r.1) (fun r ↦ row r.1 r.2)
        (fun r ↦ column r.1) k H ω := by
    have hm' : meanInstrument E (fun r : (a : A) × R a ↦ r.1) (fun r ↦ row r.1 r.2)
        (fun r ↦ column r.1) H ω=
        stackedPrincipal (groupMeanPresence E column H ω) (groupMeanMultiplier E row H ω)+
        remainderInstrument E (fun r : (a : A) × R a ↦ r.1) (fun r ↦ row r.1 r.2)
          (fun r ↦ column r.1) k H ω := hm
    rw [hm']
    abel
  rwa [he'] at hb

end
end MindFormal.A641Awareness
