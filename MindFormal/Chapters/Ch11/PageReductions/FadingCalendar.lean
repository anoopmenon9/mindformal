import MindFormal.Chapters.Ch11.PageReductions.FadingCertificate
import MindFormal.Example.PageReductions.TraceCode
set_option linter.style.header false

/-! A5 on the constructed original finite calendar. No actual input or
reference-target identity is supplied: both follow from the world. -/
namespace MindFormal.PageReductions.Fading
noncomputable section
open Set MeasureTheory Filter Page
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}

theorem calendar_certificate (P : Flat.Parameters N)
    (G : EquationGround Ω (Flat.Coord N)) (hG : CompletedEquationGround G) (H : ℝ≥0)
    (hsat : P.saturated = true) (hres : P.residue = P.focus)
    (hatt : P.attention = 2) (hact : P.action = 2)
    (a b : Fin K → ℝ) (v : Fin K → Fin N → ℝ) {U s m : ℝ} (hU : 0 ≤ U)
    (hab : ∀ k, a k ≤ b k)
    (hdis : Pairwise fun k l ↦ Disjoint (Ioc (a k) (b k)) (Ioc (a l) (b l)))
    (hv : ∀ k i, 0 ≤ v k i ∧ v k i ≤ U)
    (hnoise : ∀ c, P.noise c = s) (T : ℝ≥0) (hT : 0 < T) (hTH : T ≤ H)
    (hm : errorZero P U T < m) :
    let W := Calendar.world P G a b v (fun k i ↦ (hv k i).1)
    let E := Flat.experimentWorld P G hG H W
    let f := stepSignal (pulseCut a b)
      (pulseJump (fun k ↦ normalizedTarget P.activity.σ P.activity.g (v k)))
    ∃ A : Set Ω, MeasurableSet A ∧
      1-min 1 (2*((N:ℝ)+N^2)*Real.exp (-(allowance P U m T^2/(2*s^2*T)))) ≤ G.μ.real A ∧
      ∀ᵐ ω ∂G.μ, ω ∈ A → ∀ t ∈ Icc (0:ℝ) T,
        (∀ i j, |mindRelation ((E.supportHistory ω).state t) i j| ≤
          writerEnvelope P U (allowance P U m T) t) ∧
        (∀ i,
          |mindActivity ((E.supportHistory ω).state t) i-
            expConv P.activity.ν 0 (fun r ↦ f r i) t| < m ∧
          |mindTrace ((E.supportHistory ω).state t) i ()-
            expConv P.rate 0 (expConv P.activity.ν 0 (fun r ↦ f r i)) t| < m) ∧
        (∀ mode k, (((E.supportHistory ω).native t mode).search k).event = none) := by
  let W := Calendar.world P G a b v (fun k i ↦ (hv k i).1)
  exact a5_certificate P G hG H W hsat hres hatt hact _ hU hnoise T hT hTH
    (fun i ↦ stepSignal_integrable _ _ i 0 T)
    (Eventually.of_forall fun ω t _ hist _ i ↦ by
      rw [Calendar.world_read P G a b v _ hab hdis]
      exact (pulse_bounds a b v hU hab hdis hv t i).2)
    (Eventually.of_forall fun ω ↦ Eventually.of_forall fun t _ hist _ i ↦
      congrFun (Calendar.world_target P G a b v _ hab hdis t hist ω) i) hm

/-- The A3/A4 word intervals discharge the calendar disjointness holds.
All sensory values remain primitive finite data; their normalization is
computed by `membership_target` and `digit_target`. -/
theorem word_calendar_certificate (P : Flat.Parameters N)
    (G : EquationGround Ω (Flat.Coord N)) (hG : CompletedEquationGround G) (H : ℝ≥0)
    (hsat : P.saturated = true) (hres : P.residue = P.focus)
    (hatt : P.attention = 2) (hact : P.action = 2)
    (n : ℕ) (h : ℝ) (hh : 0 < h) (v : Fin n → Fin N → ℝ)
    {U s m : ℝ} (hU : 0 ≤ U) (hv : ∀ k i, 0 ≤ v k i ∧ v k i ≤ U)
    (hnoise : ∀ c, P.noise c = s) (T : ℝ≥0) (hT : 0 < T) (hTH : T ≤ H)
    (hm : errorZero P U T < m) :
    type_of% (calendar_certificate P G hG H hsat hres hatt hact
      (wordStart h) (wordEnd h) v hU (word_order hh.le) (word_disjoint hh)
      hv hnoise T hT hTH hm) :=
  calendar_certificate P G hG H hsat hres hatt hact
    (wordStart h) (wordEnd h) v hU (word_order hh.le) (word_disjoint hh)
    hv hnoise T hT hTH hm

/-- Strict A5 errors transfer the original A3 awareness membership test. -/
theorem membership_read {x c S α m : ℝ}
    (hmα : m ≤ α) (hmS : m ≤ S - α)
    (he : |x - c| < m) (hc : c = 0 ∨ S ≤ c) :
    (α ≤ x ↔ S ≤ c) := by
  have ha := abs_lt.mp he
  rcases hc with hzero | hp
  · subst c
    have hm := (abs_nonneg (x-0)).trans_lt he
    have hS : 0 < S := by linarith
    constructor <;> intro h <;> linarith
  · exact ⟨fun _ ↦ hp, fun _ ↦ by linarith⟩

/-- Two A4 error balls are disjoint whenever m is at most half the
proved gap. This is a trace instrument, not a supplied native decoder. -/
theorem trace_read {x c d m gap : ℝ} (hgap : gap ≤ |c - d|)
    (hm : 2 * m ≤ gap) (hc : |x - c| < m) : ¬ |x-d| < m := by
  intro hd
  have ht := abs_sub_le c x d
  rw [abs_sub_comm c x] at ht
  linarith

end
end MindFormal.PageReductions.Fading
