import MindFormal.Chapters.Ch06.ResponsiveConsequences.Jumps
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology BigOperators

/-- SR4: full reference reserves integrate over every AC native-mode
piece, with separate entering and actual event-value jumps. Signed reserves
remain valid at zero useful input; logarithms require positive useful input
on every closed piece. Availability is tested on this same physical reference. -/
theorem accumulated_reference {Ω : Type*} [MeasurableSpace Ω]
    {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference E.mind.drift H) (need : ℝ) (hn : 0 < need)
    {K : ℕ} (e : ℕ → ℝ) (he0 : e 0=0) (hlt : ∀ k, e k < e (k+1))
    (hK : e K ≤ H) (w : ℕ → ℝ → Fin N → ℝ) (q : ℕ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ i, AbsolutelyContinuousOnInterval (fun t ↦ w k t i) (e k) (e (k+1)))
    (hwnn : ∀ k < K, ∀ t ∈ Icc (e k) (e (k+1)), 0 ≤ w k t)
    (fixed : ∀ k < K, ∀ t ∈ Ioo (e k) (e (k+1)), R.input t=w k t ∧ R.mode t=q k) :
    let θ := E.mind.activity.g+need
    let S := fun i t ↦ (1-θ)*R.useful i t-θ*R.rest i t
    let G := fun k i t ↦ (1-θ)*R.pathUseful (w k) (q k) i t-
      θ*R.pathRest (w k) (q k) i t
    (∀ i, type_of% (accumulated_actual (K := K) e he0 hlt (S i) (fun k ↦ G k i)
      (by
        intro k hk
        have mono := monotone_nat_of_le_succ (fun k ↦ (hlt k).le)
        have h0 : 0 ≤ e k := he0 ▸ mono (Nat.zero_le k)
        have hH : e (k+1) ≤ H := (mono (by omega : k+1 ≤ K)).trans hK
        obtain ⟨t,ht⟩ := nonempty_Ioo.mpr (hlt k)
        have hq := (fixed k hk t ht).2 ▸ R.mode_binary t ⟨h0.trans ht.1.le,ht.2.le.trans hH⟩
        have hac := R.path_ac E.own.data.toPhysicalNoiseData.regular
          E.admission.transform_bounded_lipschitz (hw k hk)
          (fun t ht ↦ hwnn k hk t (by rwa [uIcc_of_le (hlt k).le] at ht))
          hq h0 (hlt k).le hH
        exact ((hac.1 i).const_mul (1-θ)).fun_sub ((hac.2 i).const_mul θ))
      (by
        intro k hk t ht
        dsimp [S,G]
        rw [R.useful_eq_path (fixed k hk t ht),R.rest_eq_path (fixed k hk t ht)]))) ∧
    (∀ reads : ℝ → Finset (Fin N), ∀ t,
      (∃ i ∈ reads t, need < R.target i t) ↔ ∃ i ∈ reads t, 0 < S i t) ∧
    (θ < 1 → ∀ i,
      (∀ k < K, ∀ t ∈ Icc (e k) (e (k+1)), 0 < R.pathUseful (w k) (q k) i t) →
      let logS := fun t ↦ Real.log ((1-θ)*R.useful i t/(θ*R.rest i t))
      let logG := fun k t ↦ Real.log
        ((1-θ)*R.pathUseful (w k) (q k) i t/(θ*R.pathRest (w k) (q k) i t))
      IntervalIntegrable (deriv logS) volume 0 (e K) ∧
      (∀ k < K, ∀ t ∈ Ioo (e k) (e (k+1)),
        logS t=logS 0+(∫ s in (0:ℝ)..t, deriv logS s)+
          ∑ m ∈ Finset.range (k+1), (logG m (e m)-logS (e m))+
          ∑ m ∈ Finset.Ioc 0 k, (logS (e m)-logG (m-1) (e m))) ∧
      (∀ k, 0 < k → k ≤ K →
        logS (e k)=logS 0+(∫ s in (0:ℝ)..e k, deriv logS s)+
          ∑ m ∈ Finset.range k, (logG m (e m)-logS (e m))+
          ∑ m ∈ Finset.Ioc 0 k, (logS (e m)-logG (m-1) (e m))) ∧
      (∀ t, 0 < R.useful i t → (need < R.target i t ↔ 0 < logS t))) := by
  intro θ S G
  have mono := monotone_nat_of_le_succ (fun k ↦ (hlt k).le)
  have hac (k) (hk : k < K) :
      (∀ i, AbsolutelyContinuousOnInterval (R.pathUseful (w k) (q k) i) (e k) (e (k+1))) ∧
      (∀ i, AbsolutelyContinuousOnInterval (R.pathRest (w k) (q k) i) (e k) (e (k+1))) := by
    have h0 : 0 ≤ e k := he0 ▸ mono (Nat.zero_le k)
    have hH : e (k+1) ≤ H := (mono (by omega : k+1 ≤ K)).trans hK
    obtain ⟨t,ht⟩ := nonempty_Ioo.mpr (hlt k)
    have hq := (fixed k hk t ht).2 ▸ R.mode_binary t ⟨h0.trans ht.1.le,ht.2.le.trans hH⟩
    exact R.path_ac E.own.data.toPhysicalNoiseData.regular
      E.admission.transform_bounded_lipschitz (hw k hk)
      (fun t ht ↦ hwnn k hk t (by rwa [uIcc_of_le (hlt k).le] at ht)) hq h0 (hlt k).le hH
  have agree (i) : ∀ k < K, ∀ t ∈ Ioo (e k) (e (k+1)), S i t=G k i t := by
    intro k hk t ht
    dsimp [S,G]
    rw [R.useful_eq_path (fixed k hk t ht),R.rest_eq_path (fixed k hk t ht)]
  refine ⟨fun i ↦ accumulated_actual (K := K) e he0 hlt (S i) (fun k ↦ G k i)
    (fun k hk ↦ ((hac k hk).1 i |>.const_mul (1-θ)).fun_sub
      ((hac k hk).2 i |>.const_mul θ)) (agree i),?_,?_⟩
  · intro reads t
    apply exists_congr
    intro i
    apply and_congr_right
    intro _
    rw [R.target_share]
    exact signed_reserve_target (R.useful_nonneg i t) (R.rest_pos i t) hn
  · intro hθ i hpos logS logG
    have hθ0 : 0 < θ := add_pos E.mind.activity.g_pos hn
    have logs := accumulated_actual (K := K) e he0 hlt logS logG (fun k hk ↦
      (log_reserve_ac (hlt k).le E.mind.activity.σ_pos hθ0 hθ
        ((hac k hk).1 i) ((hac k hk).2 i) (hpos k hk)
        (fun _ _ ↦ le_add_of_nonneg_right
          (Finset.sum_nonneg fun _ _ ↦ E.mind.transform.nonneg _))).1) (by
          intro k hk t ht
          dsimp [logS,logG]
          rw [R.useful_eq_path (fixed k hk t ht),R.rest_eq_path (fixed k hk t ht)])
    refine ⟨logs.1,logs.2.1,logs.2.2,?_⟩
    intro t ht
    rw [R.target_share]
    exact (reserve_target_sign ht (R.rest_pos i t) hn hθ0 hθ).symm

end
end MindFormal.ResponsiveConsequences
