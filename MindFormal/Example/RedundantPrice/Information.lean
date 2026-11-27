import MindFormal.Example.RedundantPrice.Worlds
import MindFormal.Tools.RedundantPrice.Information

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.RedundantPrice
noncomputable section
open Set MeasureTheory

/-- Each labelled additional panel is a known function of the retained price. -/
def priceCopies (p : ℝ) : Fin 8 → ℝ := fun _ ↦ p

theorem priceCopies_measurable : Measurable priceCopies :=
  Measurable.of_eval fun _ ↦ measurable_id

def copyCarrier (i : Fin 8) : Fin 13 := ⟨i.val+3,by omega⟩

theorem copy_carriers (i : Fin 8) :
    presentation true none (copyCarrier i)=priceCopies (1/4) i ∧
    presentation false none (copyCarrier i)=0 := by
  fin_cases i <;> norm_num [copyCarrier,presentation,priceCopies]

/-- Any received public record, together with these known functions of its quote,
retains exactly the original information. This imposes no equality of physical inputs. -/
theorem quote_information {Ω Z : Type*} [MeasurableSpace Z]
    (record : Ω → Z) (quote : Z → ℝ) (hq : Measurable quote) :
    (inferInstance : MeasurableSpace (Z × (Fin 8 → ℝ))).comap
      (fun ω ↦ (record ω,priceCopies (quote (record ω))))=
      (inferInstance : MeasurableSpace Z).comap record :=
  information_eq record (priceCopies ∘ quote) (priceCopies_measurable.comp hq)

end
end MindFormal.RedundantPrice
