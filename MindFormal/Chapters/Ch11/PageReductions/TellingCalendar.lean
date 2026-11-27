import MindFormal.Chapters.Ch11.PageReductions.TellingCertificate
import MindFormal.Example.PageReductions.TellingQuery
set_option linter.style.header false

/-! The original word schedule discharges every received-stream and target
hold of T2/T3. Only the source's checked reference margins remain hypotheses. -/
namespace MindFormal.PageReductions.Telling
noncomputable section
open Set MeasureTheory Page Filter
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

theorem calendar_certificate (P : Flat.Parameters N)
    (B : EquationGround Ω (Flat.Coord N)) (hB : CompletedEquationGround B)
    (H T h : ℝ≥0) (hT : 0 < T) (hh : 0 < h) (hH : T + h ≤ H)
    (n : ℕ) (d b : ℝ) (hd : 0 < d) (hb : 0 ≤ b)
    (names : Fin 4 ↪ Fin N) {U X K0 K1 M bx bw bqx bqw sx sw : ℝ}
    (hU : 0 ≤ U) (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1) (hM : 0 ≤ M)
    (hbx : 0 < bx) (hbw : 0 < bw) (hbqx : 0 < bqx) (hbqw : 0 < bqw)
    (hsat : P.saturated = false) (hres : P.residue = 0)
    (hnx : ∀ i, P.noise (.inr (.inl i)) = sx)
    (hnw : ∀ i j, P.noise (.inl (i, j)) = sw)
    (hX : 1 - P.activity.g + 2 * (bx + bqx) < X)
    (hatt : X < P.attention) (hact : X < P.action)
    (hclose : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j,
      Flat.firstOrderMatrix P (pulseCut (calendarStart (n := n) d b) (calendarEnd d b))
        (pulseJump (calendarValue names U))
        (pulseJump (fun k ↦ normalizedTarget P.activity.σ P.activity.g (calendarValue names U k)))
        i j t + Flat.linkError P U X K0
        (jumpVariation (pulseCut (calendarStart (n := n) d b) (calendarEnd d b))
          (pulseJump (fun k ↦ normalizedTarget P.activity.σ P.activity.g (calendarValue names U
            k))) T)
        bx bw T < K0)
    (hrow : ∀ i, ∑ j, |Flat.firstOrderMatrix P
      (pulseCut (calendarStart (n := n) d b) (calendarEnd d b)) (pulseJump (calendarValue names U))
      (pulseJump (fun k ↦ normalizedTarget P.activity.σ P.activity.g (calendarValue names U k)))
      i j T| ≤ M)
    (hL : Query.rate N P.activity.σ M < 1)
    (hqclose : K0 + P.gain * h * Query.force P P.activity.σ X K1 + bqw < K1) :
    let a := calendarStart (n := n) d b
    let z := calendarEnd (n := n) d b
    let v := calendarValue (n := n) names U
    let W := queryWorld P B a z v (fun k i ↦ (calendar_bounds names hU k i).1) T (names 1)
    let G := fun i j ↦ Flat.firstOrderMatrix P (pulseCut a z) (pulseJump v)
      (pulseJump (fun k ↦ normalizedTarget P.activity.σ P.activity.g (v k))) i j T
    let Δ := Flat.linkError P U X K0
      (jumpVariation (pulseCut a z)
        (pulseJump (fun k ↦ normalizedTarget P.activity.σ P.activity.g (v k))) T) bx bw T
    let η := (Query.rate N P.activity.σ M)^2/(1-Query.rate N P.activity.σ M)+
      M*P.activity.g/P.activity.σ+N*M^2/P.activity.σ^2
    let EQ := Query.queryError P X K1 Δ M bqx bqw h
    let E := Flat.experimentWorld P B hB H W
    ∃ A : Set Ω, MeasurableSet A ∧
      1-min 1 (Flat.tubePrice N sx sw bx bw T)-Flat.tubePrice N sx sw bqx bqw h ≤ B.μ.real A ∧
      ∀ᵐ ω ∂B.μ, ω ∈ A →
        (∀ t ∈ Icc (0:ℝ) (T+h), ∀ mode k,
          (((E.supportHistory ω).native t mode).search k).event = none) ∧
        (∀ i j, |mindRelation ((E.supportHistory ω).state T) i j-G i j| ≤ Δ) ∧
        (∀ t ∈ Icc (T:ℝ) (T+h), ∀ i j,
          |mindRelation ((E.supportHistory ω).state t) i j| < K1) ∧
        ∀ q, q ≠ names 1 →
          (4*P.activity.σ*(P.activity.g+P.awareness+η+EQ) < G q (names 1) →
            P.awareness < mindActivity ((E.supportHistory ω).state (T+h)) q) ∧
          (G q (names 1) < 4*P.activity.σ*(P.activity.g+P.awareness-η-EQ) →
            η+EQ < P.awareness →
            mindActivity ((E.supportHistory ω).state (T+h)) q < P.awareness) := by
  let a := calendarStart (n := n) d b
  let z := calendarEnd (n := n) d b
  let v := calendarValue (n := n) names U
  let hv := fun k i ↦ (calendar_bounds (n := n) names hU k i).1
  let W := queryWorld P B a z v hv T (names 1)
  have hab : ∀ k, a k ≤ z k := calendar_order hd.le
  have hdis : Pairwise fun k l ↦ Disjoint (Ioc (a k) (z k)) (Ioc (a l) (z l)) :=
    calendar_disjoint hd hb
  have ha : ∀ k, 0 ≤ a k := calendar_nonneg hd.le hb
  exact Flat.telling_certificate P B hB H T h hT hh hH W (pulseCut a z) (pulseJump v)
    (pulseJump (fun k ↦ normalizedTarget P.activity.σ P.activity.g (v k)))
    (by intro k; rcases k with ⟨k,c⟩; cases c <;> simp only [pulseCut] <;>
      first | exact ha k | exact (ha k).trans (hab k))
    hsat hres (names 1) hU hK0 hK1 hM hbx hbw hbqx hbqw hnx hnw hX hatt hact
    (fun t _ i ↦ pulse_bounds a z v hU hab hdis (calendar_bounds names hU) t i)
    (fun t _ i ↦ congrFun (pulse_model a z v P.activity.g_pos.le hab hdis t) i)
    (Eventually.of_forall fun ω ↦ Eventually.of_forall fun t ht hist _ ↦
      queryWorld_training P B a z v hv hab hdis T (names 1) ht.2 hist ω)
    (Eventually.of_forall fun ω t ht hist _ ↦ queryWorld_query P B a z v hv T (names 1) ht.1 hist ω)
    hclose hrow hL hqclose

end
end MindFormal.PageReductions.Telling
