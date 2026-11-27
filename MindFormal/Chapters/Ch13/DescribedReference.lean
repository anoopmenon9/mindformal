import MindFormal.Chapters.Ch13.DescribedRace
import MindFormal.Chapters.Ch13.HeldRace
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.DescribedChoice
noncomputable section
open Set
open scoped BigOperators

theorem strict_equal_reference {ν target H : ℝ} (need : Fin 2 → ℝ)
    (hν : 0 < ν) (hT : 0 < target) (hH : 0 ≤ H)
    (hneed : ∀ i, 0 < need i) (hne : need 0 ≠ need 1) :
    (∃ t ≤ H, FirstAt (fun _ : Fin 2 ↦ referenceActivity ν target 0) need t 0) ↔
      need 0 < need 1 ∧ need 0 ≤ referenceActivity ν target 0 H := by
  rw [Choice.held_first_iff (fun _ : Fin 2 ↦ target) need hν hH hneed 0]
  constructor
  · rintro ⟨hd, hp⟩
    have hh := (hp 1 hT).1
    have hn : need 0 ≤ need 1 := by nlinarith
    exact ⟨lt_of_le_of_ne hn hne, hd⟩
  · rintro ⟨hn, hd⟩
    refine ⟨hd, ?_⟩
    intro j _
    fin_cases j
    · exact ⟨le_rfl, fun _ ↦ le_rfl⟩
    · exact ⟨(mul_lt_mul_of_pos_right hn hT).le,
        fun he ↦ False.elim ((mul_lt_mul_of_pos_right hn hT).ne he)⟩

def allaisValue (χ bonus : ℝ) (reduced : Bool) (i : Fin 2) : ℝ :=
  if reduced then (if i = 0 then 825 * χ else 816 * χ)
  else (if i = 0 then 2400 * χ + bonus else 2409 * χ)

variable {N n : ℕ} {T Λ J : Type*} [Fintype Λ]

/-- PI4.1's strict two-query criterion, including both finite deadlines.
The common complete targets, bank reads and starts are the named reference
holds. The actual local reads, not a global forecast, carry the four values. -/
theorem allais_reference (I : EquationInstance N n T Λ J) (port : Fin 2 ↪o Fin N)
    (bank : Bool → MindState (Fin N) n T Λ) (u q : Bool → Fin N → ℝ)
    (χ bonus offset target : ℝ) (deadline : Bool → ℝ)
    (hχ : 0 < χ) (hT : 0 < target) (hH : ∀ f, 0 ≤ deadline f)
    (h_notie : bonus ≠ 9 * χ)
    (h_reads : ∀ f i x, 0 ≤ x → physicalReadReal I.reads.output x (mindValue (bank f) (port i)) =
      x + offset + allaisValue χ bonus f i)
    (h_targets : ∀ f i, normalizedTarget I.activity.σ I.activity.g
      (assembledInputs I.drift (u f) (q f) (bank f)) (port i) = target)
    (hneed : ∀ f i, 0 < I.reads.actionBar - physicalReadReal I.reads.output 0 (mindValue (bank f) (port i))) :
    (∀ f, ∃ t ≤ deadline f,
      FirstAt (fun i ↦ referenceActivity I.activity.ν
        (normalizedTarget I.activity.σ I.activity.g
          (assembledInputs I.drift (u f) (q f) (bank f)) (port i)) 0)
        (fun i ↦ I.reads.actionBar - physicalReadReal I.reads.output 0 (mindValue (bank f) (port i))) t 0) ↔
      9 * χ < bonus ∧ ∀ f,
        I.reads.actionBar - physicalReadReal I.reads.output 0 (mindValue (bank f) (port 0)) ≤
          referenceActivity I.activity.ν target 0 (deadline f) := by
  have hc (f : Bool) := strict_equal_reference
    (fun i ↦ I.reads.actionBar - physicalReadReal I.reads.output 0 (mindValue (bank f) (port i)))
    I.activity.ν_pos hT (hH f) (hneed f) (by
      rw [h_reads f 0 0 le_rfl, h_reads f 1 0 le_rfl]
      cases f <;> simp only [allaisValue, ite_true, Bool.false_eq_true, ite_false,
        Fin.isValue, one_ne_zero] <;> intro h
      · apply h_notie; linarith
      · linarith)
  simp_rw [h_targets]
  simp_rw [hc]
  have hg (f : Bool) :
      (I.reads.actionBar - physicalReadReal I.reads.output 0 (mindValue (bank f) (port 0)) <
        I.reads.actionBar - physicalReadReal I.reads.output 0 (mindValue (bank f) (port 1))) ↔
        (if f then True else 9 * χ < bonus) := by
    rw [h_reads f 0 0 le_rfl, h_reads f 1 0 le_rfl]
    cases f <;> simp only [allaisValue, ite_true, Bool.false_eq_true, ite_false,
      Fin.isValue, one_ne_zero]
    · constructor <;> intro h <;> linarith
    · constructor
      · intro _; trivial
      · intro _; linarith
  simp_rw [hg]
  constructor
  · intro h
    exact ⟨by simpa using (h false).1, fun f ↦ (h f).2⟩
  · rintro ⟨hb, hd⟩
    intro f
    refine ⟨?_, hd f⟩
    cases f <;> simp_all

/-- PI7.1 and the affine reference report calibration. Complete pool and
physical local value reads are used to derive both logarithmic times and
the price gap; neither a native price nor a response is assumed. -/
theorem preference_reference (I : EquationInstance N n T Λ J) (port : Fin 2 ↪o Fin N)
    (bank : MindState (Fin N) n T Λ) (u q : Fin N → ℝ)
    (price : ℝ → ℝ) (priceOffset χp : ℝ)
    (hν : I.activity.ν = 1) (hg : I.activity.g = 1 / 10)
    (hpool : pool I.activity.σ (assembledInputs I.drift u q bank) = 4)
    (h_support : (assembledInputs I.drift u q bank) (port 0) = 2 ∧
      (assembledInputs I.drift u q bank) (port 1) = 1)
    (h_reads : I.reads.actionBar - physicalReadReal I.reads.output 0 (mindValue bank (port 0)) = 1 / 5 ∧
      I.reads.actionBar - physicalReadReal I.reads.output 0 (mindValue bank (port 1)) = 1 / 10)
    (hχp : 0 < χp) (h_price : ∀ x, price x = priceOffset + x / χp) :
    passageTime I.activity.ν
      (normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q bank) (port 0)) 0
      (I.reads.actionBar - physicalReadReal I.reads.output 0 (mindValue bank (port 0))) = Real.log 2 ∧
    passageTime I.activity.ν
      (normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q bank) (port 1)) 0
      (I.reads.actionBar - physicalReadReal I.reads.output 0 (mindValue bank (port 1))) = Real.log 3 ∧
    price (physicalReadReal I.reads.output 0 (mindValue bank (port 1))) -
      price (physicalReadReal I.reads.output 0 (mindValue bank (port 0))) = 1 / (10 * χp) ∧
    0 < price (physicalReadReal I.reads.output 0 (mindValue bank (port 1))) -
      price (physicalReadReal I.reads.output 0 (mindValue bank (port 0))) := by
  have ht0 : normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q bank) (port 0) = 2 / 5 := by
    norm_num [normalizedTarget, hg, hpool, h_support.1]
  have ht1 : normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q bank) (port 1) = 3 / 20 := by
    norm_num [normalizedTarget, hg, hpool, h_support.2]
  have hp : price (physicalReadReal I.reads.output 0 (mindValue bank (port 1))) -
      price (physicalReadReal I.reads.output 0 (mindValue bank (port 0))) = 1 / (10 * χp) := by
    rw [h_price, h_price]
    have hv : physicalReadReal I.reads.output 0 (mindValue bank (port 1)) -
        physicalReadReal I.reads.output 0 (mindValue bank (port 0)) = 1 / 10 := by linarith [h_reads.1, h_reads.2]
    rw [show priceOffset + physicalReadReal I.reads.output 0 (mindValue bank (port 1)) / χp -
      (priceOffset + physicalReadReal I.reads.output 0 (mindValue bank (port 0)) / χp) =
      (physicalReadReal I.reads.output 0 (mindValue bank (port 1)) -
        physicalReadReal I.reads.output 0 (mindValue bank (port 0))) / χp by ring, hv]
    ring
  refine ⟨?_, ?_, hp, ?_⟩
  · norm_num [passageTime, hν, ht0, h_reads.1]
  · norm_num [passageTime, hν, ht1, h_reads.2]
  · rw [hp]; positivity

end
end MindFormal.DescribedChoice
