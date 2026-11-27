import MindFormal.Tools.A641Awareness.Strategic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A672Repairs
noncomputable section
open A641Awareness FiniteDecision MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- The benchmark record law is computed from the prior and the two
implemented finite strategies, retaining the complete declared record. -/
def strategicLaw {Θ M Act : Type*} [Fintype Θ] [Fintype M] [Fintype Act]
    (G : StrategicBenchmark Θ M Act) : PMF (Θ × M × Act) :=
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (G.prior z.1*G.sender z.1 z.2.1*G.receiver z.2.1 z.2.2))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦
        mul_nonneg (mul_nonneg (G.prior_probability.1 _) ((G.sender_probability _).1 _))
          ((G.receiver_probability _).1 _))]
      have hs : (∑ z : Θ × M × Act,G.prior z.1*G.sender z.1 z.2.1*G.receiver z.2.1 z.2.2)=1 := by
        simp only [Fintype.sum_prod_type]
        calc
          _ = ∑ θ,∑ m,G.prior θ*G.sender θ m := by
            apply Finset.sum_congr rfl
            intro θ _
            apply Finset.sum_congr rfl
            intro m _
            rw [← Finset.mul_sum,(G.receiver_probability m).2,mul_one]
          _ = ∑ θ,G.prior θ := by
            apply Finset.sum_congr rfl
            intro θ _
            rw [← Finset.mul_sum,(G.sender_probability θ).2,mul_one]
          _ = 1 := G.prior_probability.2
      rw [hs,ENNReal.ofReal_one])

def strategicRecordLaw {Θ M Act R : Type*} [Fintype Θ] [Fintype M] [Fintype Act]
    [MeasurableSpace R] (G : StrategicBenchmark Θ M Act) (record : Θ → M → Act → R) : Measure R :=
  letI : MeasurableSpace (Θ × M × Act) := ⊤
  (strategicLaw G).toMeasure.map (fun z ↦ record z.1 z.2.1 z.2.2)

instance strategicRecordLaw_probability {Θ M Act R : Type*}
    [Fintype Θ] [Fintype M] [Fintype Act] [MeasurableSpace R]
    (G : StrategicBenchmark Θ M Act) (record : Θ → M → Act → R) :
    IsProbabilityMeasure (strategicRecordLaw G record) := by
  let : MeasurableSpace (Θ × M × Act) := ⊤
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

/-- Subsequent deliveries may be random. Their conditional experiment,
including physical costs, transfers and timing, is retained in this law. -/
def strategicDeliveryLaw {Θ M Act R : Type*} [Fintype Θ] [Fintype M] [Fintype Act]
    [MeasurableSpace Θ] [MeasurableSpace M] [MeasurableSpace Act] [MeasurableSpace R]
    (G : StrategicBenchmark Θ M Act) (delivery : Kernel (Θ × M × Act) R) : Measure R :=
  delivery ∘ₘ (strategicLaw G).toMeasure

instance strategicDeliveryLaw_probability {Θ M Act R : Type*}
    [Fintype Θ] [Fintype M] [Fintype Act]
    [MeasurableSpace Θ] [MeasurableSpace M] [MeasurableSpace Act] [MeasurableSpace R]
    (G : StrategicBenchmark Θ M Act) (delivery : Kernel (Θ × M × Act) R)
    [IsMarkovKernel delivery] : IsProbabilityMeasure (strategicDeliveryLaw G delivery) := by
  unfold strategicDeliveryLaw
  infer_instance

def choiceWeight {Z I : Type*} [MeasurableSpace Z] (ν : Measure Z)
    (read : Z → I) (i : I) : ℝ := (ν {z | read z=i}).toReal

def deliveredSender {Θ M Act R : Type*} [Fintype Θ] [Fintype M] [Fintype Act]
    [MeasurableSpace Θ] [MeasurableSpace M] [MeasurableSpace Act] [MeasurableSpace R]
    (G : StrategicBenchmark Θ M Act) (delivery : Kernel (Θ × M × Act) R)
    (criterion : R → ℝ × ℝ) (θ : Θ) (m : M) : ℝ :=
  mean (G.receiver m) (fun a ↦ ∫ r,(criterion r).1 ∂delivery (θ,m,a))

def deliveredReceiver {Θ M Act R : Type*} [Fintype Θ] [Fintype M] [Fintype Act]
    [MeasurableSpace Θ] [MeasurableSpace M] [MeasurableSpace Act] [MeasurableSpace R]
    (G : StrategicBenchmark Θ M Act) (delivery : Kernel (Θ × M × Act) R)
    (criterion : R → ℝ × ℝ) (m : M) (a : Act) : ℝ :=
  mean (G.posterior m) (fun θ ↦ ∫ r,(criterion r).2 ∂delivery (θ,m,a))

end
end MindFormal.A672Repairs
