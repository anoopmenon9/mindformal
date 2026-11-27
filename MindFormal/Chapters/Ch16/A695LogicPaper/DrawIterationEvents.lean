import MindFormal.Chapters.Ch16.A695LogicPaper.DrawNativeCertificate
import MindFormal.Tools.A695LogicPaper.DrawProgram

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory A595Paper Logic.L82.Paper
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Γ Ω : Type*} [Fintype Γ] [MeasurableSpace Ω]
  (P : EnvelopeParameters (viewCount Γ)) (σs : ℝ)
  (E : StateExperiment Ω (viewCount Γ+4) 2 Unit Unit (PageFamily.Coord (viewCount Γ+4)))
  (initial : Tape Γ) (draw : View Γ) (bit : Bool → Γ)
  (start : Command Γ) (table : View Γ → Command Γ)

def idealBit (k : ℕ) (ω : Ω) : Bool :=
  decide (0<comparison (viewCount Γ) P σs E (fun _ ↦ k) ω)

local notation "bits" => idealBit P σs E
local notation "state" => fun (ω : Ω) ↦ idealTape initial draw bit start table (fun j ↦ bits j ω)

def drawInvocation (k : ℕ) : Set Ω := {ω | (state ω k).view=draw}

def programCertificate (k : ℕ) : Set Ω :=
  (drawInvocation P σs E initial draw bit start table k ∩
    drawCertificate (viewCount Γ) P σs E (fun _ ↦ k)) ∪
  ((drawInvocation P σs E initial draw bit start table k)ᶜ ∩
    (E.ownExcursion (pricedRows (viewCount Γ)) (pricedBudget (viewCount Γ) P.K)
      (fun _ ↦ k) 1)ᶜ)

local notation "cert" => programCertificate P σs E initial draw bit start table

theorem ideal_bit_known (k : ℕ) :
    Measurable[E.ground.filtration ((k : ℝ≥0)+1)] (bits k) := by
  let z := comparison (viewCount Γ) P σs E (fun _ ↦ k)
  have hz := freshContrast_at_known E (k : ℝ≥0)
    (contrastRow (activitySource (2 : Fin (viewCount Γ+4))) (activitySource 1))
    P.parameters.ν (Real.sqrt 2*σs) 1
  let : MeasurableSpace Ω := E.ground.filtration ((k : ℝ≥0)+1)
  have hm : Measurable (fun ω ↦ if 0<z ω then true else false) :=
    Measurable.ite (measurableSet_lt measurable_const hz) measurable_const measurable_const
  convert hm using 1
  funext ω
  change decide (0<z ω)=(if 0<z ω then true else false)
  by_cases h : 0<z ω <;> simp only [h,decide_true,decide_false,ite_true,ite_false]

/-- The program's current branch is known before that block's fresh
innovations. It depends only on earlier ideal bits, even for adaptive code. -/
theorem ideal_program_read_known {Y : Type*} [MeasurableSpace Y]
    (k : ℕ) (read : Tape Γ → Y) :
    Measurable[E.ground.filtration k] (fun ω ↦ read (state ω k)) := by
  have hmono : ∀ {s t : ℝ≥0},s ≤ t → E.ground.filtration s ≤ E.ground.filtration t :=
    E.ground.filtration.mono
  let b := bits
  have hb (j : ℕ) (hj : j<k) : Measurable[E.ground.filtration k] (b j) :=
    (ideal_bit_known P σs E j).mono (hmono (by exact_mod_cast Nat.succ_le_of_lt hj)) le_rfl
  let : MeasurableSpace Ω := E.ground.filtration k
  exact measurable_ideal_read initial draw bit start table b k hb read

theorem draw_invocation_known (k : ℕ) :
    MeasurableSet[E.ground.filtration k]
      (drawInvocation P σs E initial draw bit start table k) := by
  have hm := ideal_program_read_known P σs E initial draw bit start table k
    (fun s ↦ decide (s.view=draw))
  have hh := (measurableSet_singleton (true : Bool)).preimage hm
  simpa only [drawInvocation,Set.preimage,Set.mem_singleton_iff,decide_eq_true_eq] using hh

theorem program_certificate_known (k : ℕ) :
    MeasurableSet[E.ground.filtration ((k : ℝ≥0)+1)] (cert k) := by
  have hd := draw_invocation_known P σs E initial draw bit start table k
  have hmono : E.ground.filtration (k : ℝ≥0) ≤ E.ground.filtration ((k : ℝ≥0)+1) :=
    E.ground.filtration.mono (le_add_right le_rfl)
  have hm := hmono _ hd
  exact (hm.inter (draw_certificate_known (viewCount Γ) P σs E k)).union
    (hm.compl.inter (own_excursion_at_known E (pricedRows (viewCount Γ))
      (pricedBudget (viewCount Γ) P.K) (k : ℝ≥0) 1).compl)

theorem program_prefix_known (k : ℕ) :
    MeasurableSet[E.ground.filtration k] (prefixEvent cert k) := by
  induction k with
  | zero => exact MeasurableSet.univ
  | succ k ih =>
    have hm := program_certificate_known P σs E initial draw bit start table k
    have hcast : ((k+1 : ℕ) : ℝ≥0)=(k : ℝ≥0)+1 := by push_cast; rfl
    rw [hcast]
    exact ((E.ground.filtration.mono (le_add_right le_rfl)) _ ih).inter hm

end
end MindFormal.A695LogicPaper.PrivatePaper
