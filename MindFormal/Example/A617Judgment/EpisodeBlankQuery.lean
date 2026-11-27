import MindFormal.Example.A617Judgment.EpisodeQueryParameters
import MindFormal.Example.A617Judgment.EpisodeQueryNative
import MindFormal.Example.A617Judgment.EpisodeBlank
import MindFormal.Example.A617Judgment.EpisodeContinuationCaps
set_option linter.style.header false

/-! N5's deterministic implication on the original continuing run. The
frozen comparison is constructed internally and both query cuts are charged. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Episodes PageReductions.Query
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Parameters) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (ω : Ω)
local notation "R" => StateExperiment.supportHistory (experimentWorld P B hB H W) ω

theorem blank_query_path (T : ℝ≥0) {bx Kbar δ : ℝ} (hbx : 0 ≤ bx) (hδ : 0 ≤ δ)
    (G : Fin N → Fin N → ℝ) (e : Fin N) (C : QueryCertificate P G Kbar δ bx)
    (hG : ∀ i j, |G i j| ≤ Kbar)
    (hstart : ∀ i j, |mindRelation ((R).state T) i j - G i j| ≤ δ)
    (hpast : ∀ r ∈ Icc (0 : ℝ) T, ∀ i,
      |(R).driver r.toNNReal (.inr (.inl i))| ≤ bx)
    (hnew : ∀ r ∈ Icc (T : ℝ) (T + C.Lq + C.H), ∀ i,
      |(R).driver r.toNNReal (.inr (.inl i)) - (R).driver T (.inr (.inl i))| ≤ C.bq)
    (hwriter : ∀ r ∈ Icc (T : ℝ) (T + C.Lq + C.H), ∀ i j,
      |(R).driver r.toNNReal (.inl (i, j)) - (R).driver T (.inl (i, j))| ≤ C.bw)
    (hu : ∀ r ∈ Ioc (T : ℝ) (T + C.Lq + C.H), ∀ i, (R).input r i ≤ P.activity.σ)
    (hblank : ∀ r ∈ Ioc (T : ℝ) (T + C.Lq), (R).input r = 0)
    (hquery : ∀ r ∈ Ioc ((T : ℝ) + C.Lq) (T + C.Lq + C.H),
      (R).input r = Pi.single e P.activity.σ) :
    (∀ r ∈ Icc (0 : ℝ) (T + C.Lq + C.H), ∀ i,
      0 ≤ mindActivity ((R).state r) i ∧ mindActivity ((R).state r) i ≤ C.X) ∧
    ∀ t ∈ Icc (0 : ℝ) C.H, ∀ i, i ≠ e →
      |mindActivity ((R).state (T + C.Lq+t)) i-
        closedQuery P.activity.ν P.activity.g (2*P.activity.σ)
          (queryB (1 / 2 - P.activity.g) G e) (queryC (1 / 2 - P.activity.g) G e i) t| ≤
        (1 / 2 - P.activity.g)*(rate N P.activity.σ C.M)^2/
          (1-rate N P.activity.σ C.M)*thirdTail P.activity.ν t+
        continuationActivityError (N := N) P C.M δ (C.Lq+C.H) C.Lq C.X C.K1 C.bq C.bw := by
  have hbq := C.bq_pos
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
  have hspan {r : ℝ} (hr : r ∈ Icc (T : ℝ) (T + C.Lq + C.H)) :
      r ∈ Icc (0 : ℝ) (T+(C.Lq+C.H)) := ⟨T.coe_nonneg.trans hr.1,by
        simpa only [NNReal.coe_add,add_assoc] using hr.2⟩
  have hblankspan {r : ℝ} (hr : r ∈ Icc (T : ℝ) (T + C.Lq)) :
      r ∈ Icc (T : ℝ) (T + C.Lq + C.H) := ⟨hr.1,by linarith [C.H.coe_nonneg,hr.2]⟩
  have hb0 := native_blank_enclosure P (R) rfl T.coe_nonneg C.Lq.coe_nonneg
    C.bq_pos.le hX0 C.K1_pos.le C.blank_contract
    (fun i ↦ by
      have hh := (hact T ⟨T.coe_nonneg,
        le_add_of_nonneg_right (C.Lq+C.H).coe_nonneg⟩ i).1
      simpa only [abs_of_nonneg hh.1] using hh.2)
    (fun r hr i ↦ by simpa only [Real.toNNReal_coe] using hnew r (hblankspan hr) i)
    hblank (fun r hr ↦ hpulse r (hspan (hblankspan ⟨hr.1.le,hr.2⟩)))
    (fun r hr i j ↦ (hcap r (by
      simpa only [NNReal.coe_add,add_assoc] using hblankspan hr) i j).le)
  have hstartq (i : Fin N) : |mindActivity ((R).state (T + C.Lq)) i| ≤
      blankError (N := N) P C.Lq C.X C.K1 C.bq := hb0 C.Lq ⟨C.Lq.coe_nonneg,le_rfl⟩ i
  have hb00 : 0 ≤ blankError (N := N) P C.Lq C.X C.K1 C.bq := by
    unfold blankError
    exact add_nonneg (mul_nonneg hX0 (Real.exp_pos _).le)
      (div_nonneg (by positivity) (sub_pos.mpr C.blank_contract).le)
  have hqspan {r : ℝ} (hr : r ∈ Icc ((T : ℝ) + C.Lq) (T + C.Lq + C.H)) :
      r ∈ Icc (T : ℝ) (T + C.Lq + C.H) :=
    ⟨(le_add_of_nonneg_right C.Lq.coe_nonneg).trans hr.1,hr.2⟩
  have hnoiseq (r : ℝ) (hr : r ∈ Icc ((T : ℝ) + C.Lq) (T + C.Lq + C.H)) (i : Fin N) :
      |(R).driver r.toNNReal (.inr (.inl i))-
        (R).driver ((T : ℝ) + C.Lq).toNNReal (.inr (.inl i))| ≤ 2*C.bq := by
    have htq : (T : ℝ) + C.Lq ∈ Icc (T : ℝ) (T + C.Lq + C.H) :=
      ⟨le_add_of_nonneg_right C.Lq.coe_nonneg,le_add_of_nonneg_right C.H.coe_nonneg⟩
    have hh := abs_sub_le ((R).driver r.toNNReal (.inr (.inl i)))
      ((R).driver T (.inr (.inl i)))
      ((R).driver ((T : ℝ) + C.Lq).toNNReal (.inr (.inl i)))
    rw [abs_sub_comm ((R).driver T (.inr (.inl i)))] at hh
    linarith [hnew r (hqspan hr) i,hnew _ htq i]
  obtain ⟨x,hx,_,_,he⟩ := frozen_closed_enclosure P.activity.ν_pos P.activity.σ_pos
    P.activity.g_pos C.cutoff C.M_nonneg C.H G e C.row_bound C.query_contract
  have hn := native_query_enclosure P (R) rfl
    (add_nonneg T.coe_nonneg C.Lq.coe_nonneg) C.H.coe_nonneg hX0 hdW C.M_nonneg
    (by positivity : 0 ≤ 2*C.bq) hb00 G e C.row_bound C.query_contract x hx hstartq
    hnoiseq hquery (fun r hr ↦ hpulse r (hspan (hqspan ⟨hr.1.le,hr.2⟩)))
    (fun r hr i ↦ (hact r (hspan (hqspan hr)) i).1.2)
    (fun r hr i j ↦ hmatrix r (by
      simpa only [NNReal.coe_add,add_assoc] using hqspan hr) i j)
  refine ⟨fun r hr i ↦ (hact r (by
    simpa only [NNReal.coe_add,add_assoc] using hr) i).1,?_⟩
  intro t ht i hie
  have hnative := hn t ht i
  rw [show 2*(2*C.bq) = 4*C.bq by ring] at hnative
  change |mindActivity ((R).state (T + C.Lq+t)) i-x t i| ≤
    continuationActivityError (N := N) P C.M δ (C.Lq+C.H) C.Lq C.X C.K1 C.bq C.bw at hnative
  exact (abs_sub_le _ (x t i) _).trans (by linarith [he t ht i hie])

end
end MindFormal.A617Judgment.EpisodeFamily
