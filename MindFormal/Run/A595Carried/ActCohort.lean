import MindFormal.Run.A595Carried.ActCertificate
import MindFormal.Tools.A595Carried.Cohort

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

def completeFirstAct (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (a : A) (H : ℝ≥0) (i : Fin (N a)) : Set Ω :=
  {ω | ((E.observed.records H ω a false).val.val 0).2=Sum.inl i}

/-- A parameterized original-ground certificate derives the threshold
sandwich from the actual carried-release native search. Its joint event may
depend on the threshold. Integration then charges each one-sided threshold
band only once, with no independence of threshold and certificate. -/
theorem complete_cohort_certificate
    (E : ℝ → CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (a : A) (H : ℝ≥0) (i : Fin (N a)) (C : ∀ θ,CorridorControl (E θ) a H)
    (R : ∀ θ ω,(C θ).ReadBounds ω false) (d : ℝ → Ω → ℝ)
    {lo hi c e ε : ℝ} (hlohi : lo<hi) (he : 0≤e)
    (bar : ∀ θ,((E θ).observed.member a).reads.actionBar=θ)
    (output : ∀ θ,((E θ).observed.member a).reads.outputs i=true)
    (price : ∀ θ,(C θ).failure≤ε)
    (release : ∀ θ ω,ω∈(C θ).enclosure →
      d θ ω≤((E θ).observed.release a ω false:ℝ) ∧
        ((E θ).observed.release a ω false:ℝ)≤H)
    (error : ∀ θ ω,ω∈(C θ).enclosure → (R θ ω).scoreL i*(C θ).error≤e)
    (endpoint : ∀ θ ω,ω∈(C θ).enclosure → (C θ).referenceScore ω false H i=c)
    (mono : ∀ θ ω,ω∈(C θ).enclosure →
      MonotoneOn (fun t ↦ (C θ).referenceScore ω false t i) (Icc (d θ ω) (H:ℝ)))
    (rivals : ∀ θ ω,ω∈(C θ).enclosure → ∀ t∈Icc (d θ ω) (H:ℝ),∀ j,j≠i →
      ((E θ).observed.member a).reads.outputs j=true →
        ((R θ ω).scoreL i+(R θ ω).scoreL j)*(C θ).error<
          (C θ).referenceScore ω false t i-(C θ).referenceScore ω false t j)
    (hp : IntervalIntegrable (fun θ ↦ μ.real (completeFirstAct (E θ) a H i)) volume lo hi) :
    |(∫ θ in lo..hi,μ.real (completeFirstAct (E θ) a H i))/(hi-lo)-
      max 0 (min 1 ((c-lo)/(hi-lo)))|≤e/(hi-lo)+ε := by
  have band (θ : ℝ) :
      (if θ≤c-e then (1:ℝ) else 0)-ε≤μ.real (completeFirstAct (E θ) a H i) ∧
      μ.real (completeFirstAct (E θ) a H i)≤(if θ≤c+e then (1:ℝ) else 0)+ε := by
    obtain ⟨good,hm,hge,hpr,ht⟩ := (C θ).certificate
    have hmass : 1-ε≤μ.real good := by linarith [price θ]
    have point (ω : Ω) (hω : ω∈good) := first_endpoint_band (C θ) (ht ω hω)
      (R θ ω) i (output θ) (release θ ω (hge hω)).1 (release θ ω (hge hω)).2
      (error θ ω (hge hω)) (mono θ ω (hge hω)) (rivals θ ω (hge hω))
    have hl : {ω : Ω | θ≤c-e}∩good⊆completeFirstAct (E θ) a H i := by
      rintro ω ⟨hθ,hω⟩
      apply (point ω hω).1
      rwa [bar,endpoint θ ω (hge hω)]
    have hu : completeFirstAct (E θ) a H i∩good⊆{ω : Ω | θ≤c+e} := by
      rintro ω ⟨ha,hω⟩
      have h := (point ω hω).2 ha
      rwa [bar,endpoint θ ω (hge hω)] at h
    have hb := event_sandwich μ hm hmass hl hu
    by_cases hlow : θ≤c-e <;> by_cases hupp : θ≤c+e <;>
      simpa [hlow,hupp] using hb
  exact cohort_band hlohi he _ hp (fun θ _ ↦ (band θ).1) (fun θ _ ↦ (band θ).2)

end
end MindFormal.A595Carried
