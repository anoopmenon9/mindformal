import MindFormal.Run.A630TwoRaces.FiniteWinner
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal BigOperators

def declaredValue {N n : ℕ} {V Λ : Type*} [Fintype V]
    (w : Fin n → V → ℝ) (s : MindState (Fin N) n V Λ) (i : Fin N) : ℝ :=
  ∑ z, ∑ b, w b z * mindValue s i b z

def weightNorm {n : ℕ} {V : Type*} [Fintype V] (w : Fin n → V → ℝ) : ℝ :=
  ∑ z, ∑ b, |w b z|

theorem declaredValue_motion {N n : ℕ} {V Λ : Type*} [Fintype V]
    (w : Fin n → V → ℝ) (s s0 : MindState (Fin N) n V Λ) (i : Fin N) {e : ℝ}
    (hv : ∀ b z, |mindValue s i b z - mindValue s0 i b z| ≤ e) :
    |declaredValue w s i - declaredValue w s0 i| ≤ weightNorm w * e := by
  have he : declaredValue w s i - declaredValue w s0 i =
      ∑ z, ∑ b, w b z * (mindValue s i b z - mindValue s0 i b z) := by
    simp only [declaredValue, mul_sub, Finset.sum_sub_distrib]
  rw [he]
  calc _ ≤ ∑ z, |∑ b, w b z * (mindValue s i b z - mindValue s0 i b z)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z, ∑ b, |w b z| * e := by
      apply Finset.sum_le_sum
      intro z _
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hv b z) (abs_nonneg _))
    _ = _ := by simp only [weightNorm, Finset.sum_mul]

/-- TR1.11 on a realized path, retaining the original value innovations
and the complete residual (including delivery, presence rates and every
horizon). No sign of the independently chosen weights is prescribed. -/
theorem weighted_increment {N n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ]
    (G : SharpPath N n V Λ) (w : Fin n → V → ℝ) (i j : Fin N)
    {t : ℝ} (ht : 0 ≤ t) :
    (declaredValue w (G.state t) i - declaredValue w (G.state t) j) -
        (declaredValue w (G.state 0) i - declaredValue w (G.state 0) j) =
      ∑ z, ∑ b, w b z *
        ((∫ s in (0 : ℝ)..t,
            (G.data.presence (mindTrace (G.state s) i) -
              G.data.presence (mindTrace (G.state s) j)) * G.data.η b *
                G.data.response (assembledResidual G.data (G.input s) (G.state s) z) b) +
          (G.driver t.toNNReal (.inr (.inr (.inl (i, b, z)))) -
            G.driver t.toNNReal (.inr (.inr (.inl (j, b, z)))))) := by
  have he (b : Fin n) (z : V) :
      (mindValue (G.state t) i b z - mindValue (G.state 0) i b z) -
        (mindValue (G.state t) j b z - mindValue (G.state 0) j b z) =
      (∫ s in (0 : ℝ)..t,
        (G.data.presence (mindTrace (G.state s) i) -
          G.data.presence (mindTrace (G.state s) j)) * G.data.η b *
            G.data.response (assembledResidual G.data (G.input s) (G.state s) z) b) +
        (G.driver t.toNNReal (.inr (.inr (.inl (i, b, z)))) -
          G.driver t.toNNReal (.inr (.inr (.inl (j, b, z))))) := by
    have hi := G.increment (.inr (.inr (.inl (i, b, z)))) rfl le_rfl ht
    have hj := G.increment (.inr (.inr (.inl (j, b, z)))) rfl le_rfl ht
    simp only [Real.toNNReal_zero, G.driver_zero, Pi.zero_apply, sub_zero] at hi hj
    have hint := intervalIntegral.integral_sub
      (G.drift_integrable (.inr (.inr (.inl (i, b, z)))) le_rfl ht)
      (G.drift_integrable (.inr (.inr (.inl (j, b, z)))) le_rfl ht)
    have heq : (fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
        (.inr (.inr (.inl (i, b, z)))) -
        assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
        (.inr (.inr (.inl (j, b, z))))) = fun s ↦
        (G.data.presence (mindTrace (G.state s) i) -
          G.data.presence (mindTrace (G.state s) j)) * G.data.η b *
            G.data.response (assembledResidual G.data (G.input s) (G.state s) z) b := by
      funext s
      simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl]
      ring
    rw [heq] at hint
    change mindValue (G.state t) i b z - mindValue (G.state 0) i b z = _ at hi
    change mindValue (G.state t) j b z - mindValue (G.state 0) j b z = _ at hj
    linarith
  calc
    _ = ∑ z, ∑ b, w b z *
        ((mindValue (G.state t) i b z - mindValue (G.state 0) i b z) -
          (mindValue (G.state t) j b z - mindValue (G.state 0) j b z)) := by
      simp only [declaredValue, mul_sub, Finset.sum_sub_distrib]
      ring
    _ = _ := by simp_rw [he]

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {P : Prefix.Parameters E a H}

namespace FiniteData
variable (C : FiniteData P)

def weightedWinner (w : Fin (n a) → V a → ℝ) (winner : Fin (N a)) : Set Ω :=
  {ω | ∃ t, (firstSearch E.observed H ω a false (C.release ω false)).event = some (t, winner) ∧
    ∀ j, j ≠ winner → (E.observed.member a).reads.outputs j = true →
      declaredValue w (E.observed.path a t.toNNReal ω) j <
        declaredValue w (E.observed.path a t.toNNReal ω) winner}

theorem value_ranking {ω : Ω} (G : CertifiedPath P ω)
    (w : Fin (n a) → V a → ℝ) (winner : Fin (N a))
    (margin : ∀ j, j ≠ winner → (E.observed.member a).reads.outputs j = true →
      2 * weightNorm w * C.Ev < declaredValue w P.center winner - declaredValue w P.center j)
    (t : ℝ≥0) (ht : t ≤ H) (htu : (t : WithTop ℝ≥0) ≤ P.endTime ω) :
    ∀ j, j ≠ winner → (E.observed.member a).reads.outputs j = true →
      declaredValue w (E.observed.path a t ω) j <
        declaredValue w (E.observed.path a t ω) winner := by
  intro j hj hout
  have hw := abs_le.mp (declaredValue_motion w _ P.center winner
    (C.value_motion G t ht htu winner))
  have hJ := abs_le.mp (declaredValue_motion w _ P.center j
    (C.value_motion G t ht htu j))
  have hm := margin j hj hout
  linarith

theorem weighted_probability [Finite J] (Q : Prefix.Noise P) (D : PulseControl P)
    {Lv : ℝ} (hLv : 0 ≤ Lv) (hread : OutputValueControl P Lv) (winner : Fin (N a))
    (hout : (E.observed.member a).reads.outputs winner = true)
    (hdeadline : (E.observed.member a).reads.actionBar <
      C.lowerScore D.bound Lv D.lo H winner)
    (hrivals : ∀ t ∈ Icc 0 (H : ℝ), ∀ j, j ≠ winner →
      (E.observed.member a).reads.outputs j = true →
        C.upperScore D.bound Lv D.hi t j < (E.observed.member a).reads.actionBar)
    (w : Fin (n a) → V a → ℝ)
    (margin : ∀ j, j ≠ winner → (E.observed.member a).reads.outputs j = true →
      2 * weightNorm w * C.Ev < declaredValue w P.center winner - declaredValue w P.center j) :
    1 - Q.failure ≤ μ.real (C.weightedWinner w winner) := by
  obtain ⟨good, _, hp, hw, hg⟩ := C.winner_event D hLv hread winner hout hdeadline hrivals Q
  apply hp.trans (measureReal_mono ?_)
  intro ω hω
  let G := Classical.choice (hg ω hω)
  obtain ⟨t, hit⟩ := hw hω
  have ht := (firstSearch E.observed H ω a false (C.release ω false)).attained t winner hit
  have he : (t.toNNReal : WithTop ℝ≥0) ≤ P.endTime ω := by
    rw [C.endTime ω, firstQualification_of_event E.observed a false H ω
      (C.release ω false) hit]
  exact ⟨t, hit, C.value_ranking G w winner margin t.toNNReal
    (Real.toNNReal_le_iff_le_coe.mpr ht.2.1) he⟩

end FiniteData
end
end MindFormal.A630TwoRaces
