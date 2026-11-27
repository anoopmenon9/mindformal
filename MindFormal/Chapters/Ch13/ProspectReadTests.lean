import MindFormal.Chapters.Ch13.ProspectComparisons
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.Prospect
noncomputable section
open Set
open scoped BigOperators
variable {N n : ℕ} {T Λ J : Type*} [Fintype Λ]

/-- A separately calibrated local read turns exactly the scalar score
ordering into the local output ordering; reachable held arrivals reverse it. -/
theorem calibrated_pair_test (I : EquationInstance N n T Λ J) (port : Fin 2 ↪o Fin N)
    (bank : MindState (Fin N) n T Λ) (u q : Fin N → ℝ) (S : Fin 2 → ℝ)
    (offset χ target : ℝ) (hχ : 0 < χ)
    (h_local : ∀ i x, 0 ≤ x → physicalReadReal I.reads.output x (mindValue bank (port i))=x+offset+χ*S i)
    (h_target : ∀ i, normalizedTarget I.activity.σ I.activity.g
      (assembledInputs I.drift u q bank) (port i)=target)
    (hneed : ∀ i, 0 < I.reads.actionBar-(offset+χ*S i)) :
    (∀ i j x, 0 ≤ x →
      (physicalReadReal I.reads.output x (mindValue bank (port i))<
        physicalReadReal I.reads.output x (mindValue bank (port j)) ↔ S i<S j)) ∧
    (∀ i j, I.reads.actionBar-(offset+χ*S i)<target →
      I.reads.actionBar-(offset+χ*S j)<target →
      (passageTime I.activity.ν
        (normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q bank) (port j))
        0 (I.reads.actionBar-(offset+χ*S j)) <
      passageTime I.activity.ν
        (normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q bank) (port i))
        0 (I.reads.actionBar-(offset+χ*S i)) ↔ S i<S j)) := by
  constructor
  · intro i j x hx
    rw [h_local i x hx,h_local j x hx]
    constructor <;> intro hh <;> nlinarith
  · intro i j hi hj
    rw [h_target i,h_target j]
    have hT : 0 < target := (hneed i).trans hi
    rw [lt_iff_not_ge,reference_race_from_rest I.activity.ν_pos (hneed i) hi (hneed j) hj,
      div_le_div_iff_of_pos_right hT]
    constructor <;> intro hh <;> nlinarith

def framingScore (G L : ℝ → ℝ) (wg wl N : ℝ) (loss : Bool) (i : Fin 2) : ℝ :=
  if loss then (if i=0 then -L (2*N/3) else -(wl*L N))
  else (if i=0 then G (N/3) else wg*G N)

/-- The saved/lost framing tests through the actual independently calibrated
local option reads. Their complete common targets and every positive
requirement are retained; the held arrival test additionally checks reach. -/
theorem framing_read_tests (I : EquationInstance N n T Λ J) (port : Fin 2 ↪o Fin N)
    (bank : Bool → MindState (Fin N) n T Λ) (u q : Bool → Fin N → ℝ)
    (G L : ℝ → ℝ) (wg wl N offset χ target : ℝ) (hχ : 0 < χ)
    (h_local : ∀ side i x, 0 ≤ x →
      physicalReadReal I.reads.output x (mindValue (bank side) (port i))=
        x+offset+χ*framingScore G L wg wl N side i)
    (h_target : ∀ side i, normalizedTarget I.activity.σ I.activity.g
      (assembledInputs I.drift (u side) (q side) (bank side)) (port i)=target)
    (hneed : ∀ side i, 0 < I.reads.actionBar-(offset+χ*framingScore G L wg wl N side i)) :
    (∀ x, 0 ≤ x →
      (physicalReadReal I.reads.output x (mindValue (bank false) (port 1))<
        physicalReadReal I.reads.output x (mindValue (bank false) (port 0)) ↔
          wg*G N<G (N/3)) ∧
      (physicalReadReal I.reads.output x (mindValue (bank true) (port 0))<
        physicalReadReal I.reads.output x (mindValue (bank true) (port 1)) ↔
          wl*L N<L (2*N/3))) ∧
    (∀ side i j, I.reads.actionBar-(offset+χ*framingScore G L wg wl N side i)<target →
      I.reads.actionBar-(offset+χ*framingScore G L wg wl N side j)<target →
      (passageTime I.activity.ν
        (normalizedTarget I.activity.σ I.activity.g
          (assembledInputs I.drift (u side) (q side) (bank side)) (port j))
        0 (I.reads.actionBar-(offset+χ*framingScore G L wg wl N side j)) <
      passageTime I.activity.ν
        (normalizedTarget I.activity.σ I.activity.g
          (assembledInputs I.drift (u side) (q side) (bank side)) (port i))
        0 (I.reads.actionBar-(offset+χ*framingScore G L wg wl N side i)) ↔
        framingScore G L wg wl N side i<framingScore G L wg wl N side j)) ∧
    (∀ c, 0 < c → (wl*(c*L N)<c*L (2*N/3) ↔ wl*L N<L (2*N/3))) := by
  have hp (side : Bool) := calibrated_pair_test I port (bank side) (u side) (q side)
    (framingScore G L wg wl N side) offset χ target hχ (h_local side) (h_target side) (hneed side)
  refine ⟨?_,fun side ↦ (hp side).2,?_⟩
  · intro x hx
    refine ⟨?_,?_⟩
    · simpa [framingScore] using (hp false).1 1 0 x hx
    · have hh := (hp true).1 0 1 x hx
      simp only [framingScore,ite_true,Fin.isValue,one_ne_zero,ite_false] at hh
      exact hh.trans (by constructor <;> intro h <;> linarith)
  · intro c hc
    exact (framing_tests G L wg wl N c hc).2.2

def fourfoldScore (G L : ℝ → ℝ) (p h wg wl : ℝ) (loss : Bool) (i : Fin 2) : ℝ :=
  if loss then (if i=0 then -L (p*h) else -(wl*L h))
  else (if i=0 then G (p*h) else wg*G h)

/-- All four signs in the score table through the actual local reads,
with their separately stated response and complete-target calibration. -/
theorem fourfold_read_tests (I : EquationInstance N n T Λ J) (port : Fin 2 ↪o Fin N)
    (bank : Bool → MindState (Fin N) n T Λ) (u q : Bool → Fin N → ℝ)
    (G L : ℝ → ℝ) (p h wg wl offset χ target : ℝ) (hχ : 0 < χ)
    (hG : 0 < G h) (hL : 0 < L h)
    (h_local : ∀ side i x, 0 ≤ x →
      physicalReadReal I.reads.output x (mindValue (bank side) (port i))=
        x+offset+χ*fourfoldScore G L p h wg wl side i)
    (h_target : ∀ side i, normalizedTarget I.activity.σ I.activity.g
      (assembledInputs I.drift (u side) (q side) (bank side)) (port i)=target)
    (hneed : ∀ side i, 0 < I.reads.actionBar-(offset+χ*fourfoldScore G L p h wg wl side i)) :
    (∀ x, 0 ≤ x →
      (physicalReadReal I.reads.output x (mindValue (bank false) (port 0))<
        physicalReadReal I.reads.output x (mindValue (bank false) (port 1)) ↔ G (p*h)/G h<wg) ∧
      (physicalReadReal I.reads.output x (mindValue (bank false) (port 1))<
        physicalReadReal I.reads.output x (mindValue (bank false) (port 0)) ↔ wg<G (p*h)/G h) ∧
      (physicalReadReal I.reads.output x (mindValue (bank true) (port 1))<
        physicalReadReal I.reads.output x (mindValue (bank true) (port 0)) ↔ L (p*h)/L h<wl) ∧
      (physicalReadReal I.reads.output x (mindValue (bank true) (port 0))<
        physicalReadReal I.reads.output x (mindValue (bank true) (port 1)) ↔ wl<L (p*h)/L h)) ∧
    (∀ side i j, I.reads.actionBar-(offset+χ*fourfoldScore G L p h wg wl side i)<target →
      I.reads.actionBar-(offset+χ*fourfoldScore G L p h wg wl side j)<target →
      (passageTime I.activity.ν
        (normalizedTarget I.activity.σ I.activity.g
          (assembledInputs I.drift (u side) (q side) (bank side)) (port j))
        0 (I.reads.actionBar-(offset+χ*fourfoldScore G L p h wg wl side j)) <
      passageTime I.activity.ν
        (normalizedTarget I.activity.σ I.activity.g
          (assembledInputs I.drift (u side) (q side) (bank side)) (port i))
        0 (I.reads.actionBar-(offset+χ*fourfoldScore G L p h wg wl side i)) ↔
        fourfoldScore G L p h wg wl side i<fourfoldScore G L p h wg wl side j)) := by
  have hp (side : Bool) := calibrated_pair_test I port (bank side) (u side) (q side)
    (fourfoldScore G L p h wg wl side) offset χ target hχ (h_local side) (h_target side) (hneed side)
  refine ⟨?_,fun side ↦ (hp side).2⟩
  intro x hx
  have h₁ := (hp false).1 0 1 x hx
  have h₂ := (hp false).1 1 0 x hx
  have h₃ := (hp true).1 1 0 x hx
  have h₄ := (hp true).1 0 1 x hx
  simp only [fourfoldScore,ite_true,Fin.isValue,one_ne_zero,ite_false] at h₁ h₂ h₃ h₄
  have ht := fourfold_tests (p := p) (h := h) (wg := wg) (wl := wl) hG hL
  exact ⟨h₁.trans ht.1,h₂.trans ht.2.1,h₃.trans ht.2.2.1,h₄.trans ht.2.2.2⟩

end
end MindFormal.Prospect
