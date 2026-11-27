import MindFormal.Tools.A695LogicPaper.GroupedEpisodes
import MindFormal.Example.A652Semantic.RawCorner

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Grouped
noncomputable section
open Set MeasureTheory Matrix A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped BigOperators NNReal
variable {G J : ℕ} [NeZero G] [NeZero J]

def occupancy : Port G J → ℝ := fun _ ↦ 1/(G*J:ℝ)

theorem occupancy_positive (i : Port G J) : 0 < occupancy i := by
  have hg : (0:ℝ) < G := Nat.cast_pos.mpr (NeZero.pos G)
  have hj : (0:ℝ) < J := Nat.cast_pos.mpr (NeZero.pos J)
  unfold occupancy
  positivity

theorem occupancy_sum : (∑ i : Port G J,occupancy i)=1 := by
  simpa only [occupancy,all] using all_row (G := G) (J := J) (0 : Port G J)

/-- Arbitrary equal finite groups are acquired from zero using positive
finite within/between rates. Both acquisition and query costs are exposed;
no group matrix is supplied as an initial bank. -/
theorem finite_acquisition (P : Parameters)
    (hg : P.activity.g < 1 / 4) (hσ : 8 * ((G * J : ℕ) + 1 : ℝ) < P.activity.σ)
    {γ δ rmax bq bwq qfail : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hδ1 : δ < 1 / 4)
    (hrmax : 0 < rmax) (hbq : 0 < bq) (hbq1 : bq < 1 / 8)
    (hbwq : 0 < bwq) (hbwq1 : bwq < 1 / 4) (hqfail : 0 < qfail) :
    ∃ fast slow : ℝ,∃ hf : 0 < fast,∃ hs : 0 < slow,
    ∃ C : TrainingRead (generator (G := G) (J := J) hf hs) (occupancy (G := G) (J := J)),
      C.P.activity.σ=P.activity.σ ∧ C.P.activity.g=P.activity.g ∧ C.P.rate=P.rate ∧
      C.D.U=C.P.activity.ν ∧ C.P.activity.ν⁻¹ < rmax ∧
      (1-P.activity.g)/2 < amplitude C.P C.D.U ∧
      learnedCeiling C.P (generator (G := G) (J := J) hf hs)
        (occupancy (G := G) (J := J)) C.D.U < 2 ∧
      C.J.M=2 ∧ C.J.K1=4 ∧ C.J.X=3/2 ∧ C.J.Lq=1 ∧ C.J.H=1 ∧
      C.J.bq=bq ∧ C.J.bw=bwq ∧
      (∀ i j,0 < C.G i j) ∧
      (∀ i j,|C.G i j-amplitude C.P C.D.U*within (G := G) (J := J) i j| < γ) ∧
      C.delta < δ ∧
      C.P.m*2*PageReductions.Query.force (flat (N := G*J) C.P) C.P.activity.σ (3/2) 4 < δ ∧
      C.price ⟨fast+slow,by positivity⟩ < qfail ∧
      C.D.bx=C.P.activity.ν⁻¹ ∧ 1 < (C.T:ℝ) ∧ C.D.Kw=3 ∧ C.D.X=3/2 := by
  obtain ⟨fast,slow,hf,hs,hmix⟩ := finite_mixing P.rate_pos (show 0 < γ/4 by positivity)
  let Q := generator (G := G) (J := J) hf hs
  let q : ℝ≥0 := ⟨fast+slow,by positivity⟩
  obtain ⟨C,hCs,hCg,hCr,hCU,hν,hA,hceil,hM,hK,hX,hL,hH,hbq',hbw',hpos,hgap,
    hδ',hwrite,hprice,hbx,hT,hKw,hDX⟩ := A652Semantic.finite_corner_read_raw P Q
      (irreducible (G := G) (J := J) hf hs) (occupancy (G := G) (J := J))
      (stationary (G := G) (J := J) hf hs) (occupancy_sum (G := G) (J := J))
      (occupancy_positive (G := G) (J := J))
      hg hσ q (by change 0 < fast+slow; linarith) (rate_cap hf hs)
      (show 0 < γ/2 by positivity) hδ hδ1 hrmax hbq hbq1 hbwq hbwq1 hqfail
  refine ⟨fast,slow,hf,hs,C,hCs,hCg,hCr,hCU,hν,hA,hceil,hM,hK,hX,hL,hH,hbq',hbw',
    hpos,?_,hδ',hwrite,hprice,hbx,hT,hKw,hDX⟩
  have hAmp0 : 0 < amplitude C.P C.D.U := C.D.amplitude_pos
  have hAmp1 : amplitude C.P C.D.U < 1 := by
    have hden : 0 < C.P.activity.σ+C.D.U := add_pos C.P.activity.σ_pos C.D.U_pos
    have hh : C.D.U/(C.P.activity.σ+C.D.U) < 1 :=
      (div_lt_one hden).mpr (by linarith [C.P.activity.σ_pos])
    unfold amplitude
    linarith [C.P.activity.g_pos]
  intro i j
  have hrow := mixing_error hf hs P.rate_pos j
  have hent : |Q.resolvent P.rate j i-within (G := G) (J := J) j i| ≤
      2*(slow/(P.rate+slow)+P.rate/(P.rate+slow+fast)) :=
    (Finset.single_le_sum (fun k _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans hrow
  have hid : bindingRow Q (occupancy (G := G) (J := J)) (amplitude C.P C.D.U) C.P.rate i j=
      amplitude C.P C.D.U*Q.resolvent P.rate j i := by
    rw [hCr]
    unfold bindingRow occupancy
    field_simp [NeZero.ne G,NeZero.ne J]
  have he := abs_sub_le (C.G i j)
    (bindingRow Q (occupancy (G := G) (J := J)) (amplitude C.P C.D.U) C.P.rate i j)
    (amplitude C.P C.D.U*within (G := G) (J := J) i j)
  have hsmall : |bindingRow Q (occupancy (G := G) (J := J)) (amplitude C.P C.D.U) C.P.rate i j-
      amplitude C.P C.D.U*within (G := G) (J := J) i j| < γ/2 := by
    rw [hid,← mul_sub,abs_mul,abs_of_pos hAmp0,within_symm i j]
    have hrate := P.rate_pos
    have hnn : 0 ≤ 2*(slow/(P.rate+slow)+P.rate/(P.rate+slow+fast)) := by positivity
    have ht := mul_le_mul_of_nonneg_left hent hAmp0.le
    nlinarith
  linarith [hgap i j]

end
end MindFormal.A695LogicPaper.Grouped
