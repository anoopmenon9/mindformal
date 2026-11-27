import MindFormal.Example.A617Judgment.EpisodeBlankTwoPulse
import MindFormal.Example.A617Judgment.EpisodeRestContraction
set_option linter.style.header false

/-! B5 starts from the actual state entering the second pulse. The
initial activity is bounded, never reset; all relation writers continue. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Episodes PageReductions.Query
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Parameters) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (ω : Ω)
local notation "R" => StateExperiment.supportHistory (experimentWorld P B hB H W) ω

theorem two_pulse_rest_path (T : ℝ≥0) {bx Kbar δ : ℝ} (hbx : 0 ≤ bx) (hδ : 0 ≤ δ)
    (G : Fin N → Fin N → ℝ) (a b : Fin N) (Hpulse : ℝ) (hHp : 0 ≤ Hpulse)
    (C : QueryCertificate P G Kbar δ bx) (hH : (C.H : ℝ) = Hpulse + Hpulse)
    (hG : ∀ i j, |G i j| ≤ Kbar)
    (hstart : ∀ i j, |mindRelation ((R).state T) i j - G i j| ≤ δ)
    (hpast : ∀ r ∈ Icc (0 : ℝ) T, ∀ i,
      |(R).driver r.toNNReal (.inr (.inl i))| ≤ bx)
    (hnew : ∀ r ∈ Icc (T : ℝ) (T + C.Lq + C.H), ∀ i,
      |(R).driver r.toNNReal (.inr (.inl i)) - (R).driver T (.inr (.inl i))| ≤ C.bq)
    (hwriter : ∀ r ∈ Icc (T : ℝ) (T + C.Lq + C.H), ∀ i j,
      |(R).driver r.toNNReal (.inl (i, j)) - (R).driver T (.inl (i, j))| ≤ C.bw)
    (hu : ∀ r ∈ Ioc (T : ℝ) (T + C.Lq + C.H), ∀ i, (R).input r i ≤ P.activity.σ)
    (hquery : ∀ r ∈ Ioc ((T : ℝ) + C.Lq) (T + C.Lq + C.H),
      (R).input r = Pi.single (if r - ((T : ℝ) + C.Lq) ≤ Hpulse then a else b)
        P.activity.σ) :
    (∀ r ∈ Icc (0 : ℝ) (T+C.Lq+C.H), ∀ i,
      0 ≤ mindActivity ((R).state r) i ∧ mindActivity ((R).state r) i ≤ C.X) ∧
    ∃ z : Fin N → ℝ, field P.activity.σ P.activity.g G b z=z ∧
      (∀ i, 0 ≤ z i ∧ z i ≤ 1-P.activity.g) ∧
      ∀ t ∈ Icc 0 Hpulse, ∀ i,
        |mindActivity ((R).state (T+C.Lq+Hpulse+t)) i-z i| ≤
          C.X*Real.exp (-P.activity.ν*(1-rate N P.activity.σ C.M)*t)+
            (N*(N+1)*C.X*continuationMatrixError (N := N) P δ (C.Lq+C.H)
                C.X C.K1 C.bw/P.activity.σ+4*C.bq)/(1-rate N P.activity.σ C.M) := by
  have hX0 : 0 ≤ C.X := by
    linarith [C.activity_cap,P.activity.g_lt_one,C.bq_pos,hbx]
  have hF := force_nonneg (flat (N := N) P) P.activity.σ_pos.le hX0 C.K1_pos.le
  have hdW : 0 ≤ continuationMatrixError (N := N) P δ (C.Lq+C.H) C.X C.K1 C.bw := by
    unfold continuationMatrixError
    exact add_nonneg (add_nonneg hδ
      (mul_nonneg (mul_nonneg P.m_pos.le (by positivity)) hF)) C.bw_pos.le
  have hclose : Kbar+δ+P.m*(C.Lq+C.H)*force (flat (N := N) P) P.activity.σ C.X C.K1+
      C.bw < C.K1 := by
    have hh := C.relation_cap
    dsimp only [continuationMatrixError] at hh
    linarith
  obtain ⟨hact,hpulse,hcap,hmatrix⟩ := continuation_caps P B hB H W ω T (C.Lq+C.H)
    hbx C.bq_pos.le C.bw_pos.le C.K1_pos.le C.activity_cap.le C.quiet_cap G hG hstart
    hpast (by simpa only [NNReal.coe_add,add_assoc] using hnew)
    (by simpa only [NNReal.coe_add,add_assoc] using hwriter)
    (by simpa only [NNReal.coe_add,add_assoc] using hu) hclose
  let v : ℝ := T+C.Lq+Hpulse
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hvspan : v ∈ Icc (T : ℝ) (T+C.Lq+C.H) := by
    dsimp [v]
    rw [hH]
    constructor <;> linarith [C.Lq.coe_nonneg]
  have hspan {r : ℝ} (hr : r ∈ Icc v (v+Hpulse)) :
      r ∈ Icc (T : ℝ) (T+C.Lq+C.H) := by
    dsimp [v] at hr
    rw [hH]
    constructor <;> linarith [hr.1,hr.2,C.Lq.coe_nonneg]
  have hfull {r : ℝ} (hr : r ∈ Icc (T : ℝ) (T+C.Lq+C.H)) :
      r ∈ Icc (0 : ℝ) (T+(C.Lq+C.H)) :=
    ⟨T.coe_nonneg.trans hr.1,by simpa only [NNReal.coe_add,add_assoc] using hr.2⟩
  obtain ⟨z,hz,hzb,_,_⟩ := frozen_rest_enclosure P.activity.σ_pos P.activity.g_pos
    C.cutoff C.M_nonneg G b C.row_bound C.query_contract
  have hzx (i : Fin N) : z i ≤ C.X := by
    have hc := C.activity_cap
    have hbq := C.bq_pos
    linarith [(hzb i).2]
  have hs (i : Fin N) : |mindActivity ((R).state v) i-z i| ≤ C.X := by
    have hx := (hact v (hfull hvspan) i).1
    exact abs_le.mpr ⟨by linarith [(hzb i).1,hzx i],by linarith [(hzb i).1]⟩
  have hn (r : ℝ) (hr : r ∈ Icc v (v+Hpulse)) (i : Fin N) :
      |(R).driver r.toNNReal (.inr (.inl i))-
        (R).driver v.toNNReal (.inr (.inl i))| ≤ 2*C.bq := by
    have hh := abs_sub_le ((R).driver r.toNNReal (.inr (.inl i)))
      ((R).driver T (.inr (.inl i))) ((R).driver v.toNNReal (.inr (.inl i)))
    rw [abs_sub_comm ((R).driver T (.inr (.inl i)))] at hh
    linarith [hnew r (hspan hr) i,hnew v hvspan i]
  have hinput (r : ℝ) (hr : r ∈ Ioc v (v+Hpulse)) :
      (R).input r=Pi.single b P.activity.σ := by
    have hr' := hspan ⟨hr.1.le,hr.2⟩
    have hv' : T+C.Lq < r := by dsimp [v] at hr; linarith [hr.1]
    rw [hquery r ⟨hv',hr'.2⟩,ite_eq_right (by dsimp [v] at hr; linarith [hr.1])]
  have hc := native_rest_contraction P (R) rfl hv hHp hX0 hdW C.M_nonneg
    (by linarith [C.bq_pos] : 0 ≤ 2*C.bq) hX0 G b C.row_bound C.query_contract z hz hs hn
    hinput (fun r hr ↦ hpulse r (hfull (hspan ⟨hr.1.le,hr.2⟩)))
    (fun r hr i ↦ (hact r (hfull (hspan hr)) i).1.2)
    (fun r hr i j ↦ hmatrix r (by
      simpa only [NNReal.coe_add,add_assoc] using hspan hr) i j)
  refine ⟨fun r hr i ↦ (hact r (by
    simpa only [NNReal.coe_add,add_assoc] using hr) i).1,z,hz,hzb,?_⟩
  intro t ht i
  simpa only [v,show 2*(2*C.bq)=4*C.bq by ring] using hc t ht i

end
end MindFormal.A617Judgment.EpisodeFamily
