import MindFormal.Example.A699Shared.FourPortBanks
set_option linter.style.header false

namespace MindFormal.A699Shared.FourPort
noncomputable section
open AstraCarried
open scoped BigOperators

/-- Subsequent coarse training acts on the acquired fine bank through
the same complete II map. No old row is removed or projected by hand. -/
def coarseAfterFine (P : Parameters) (t : ℝ) : RelationBank 10 :=
  heldBank (P.withGain 1 (by norm_num)) (groupActivity (coarseGroup 1))
    (heldBank (P.withGain 1 (by norm_num)) (groupActivity (coarseGroup 0)) fineBank t) t

def sibling (j : Fin 4) : Fin 4 := ![1, 0, 3, 2] j

def bindingDecay (t : ℝ) : ℝ := Real.exp (-(9/50 : ℝ)*t)
def activeDecay (t : ℝ) : ℝ := Real.exp (-(24/125 : ℝ)*t)
def inactiveDecay (t : ℝ) : ℝ := Real.exp (-(3/250 : ℝ)*t)

def ownFeatureCoefficient (t : ℝ) : ℝ :=
  3/16 + (1/30 - 3/16)*activeDecay t + (1/15)*bindingDecay t
def siblingFeatureCoefficient (t : ℝ) : ℝ :=
  3/16 + (1/30 - 3/16)*activeDecay t - (1/30)*bindingDecay t
def parentCoefficient (t : ℝ) : ℝ := (3/16)*(1-activeDecay t)
def ownFineCoefficient (t : ℝ) : ℝ := (1/30)*(2+inactiveDecay t)
def siblingFineCoefficient (t : ℝ) : ℝ := (1/30)*(-1+inactiveDecay t)

def carriedColumn (t : ℝ) (j : Fin 4) (i : Fin 10) : ℝ :=
  if i = feature j then ownFeatureCoefficient t else
  if i = feature (sibling j) then siblingFeatureCoefficient t else
  if i = parent j then parentCoefficient t else
  if i = fine j then ownFineCoefficient t else
  if i = fine (sibling j) then siblingFineCoefficient t else 0

set_option maxHeartbeats 3000000 in
-- The forty coordinates each evaluate two full ten-coordinate writer maps.
/-- CC5.6 and the active-row carry, evaluated on every receiver of all
four feature cues. In particular the wrong fine row becomes negative.
The complete pool in the later tests is the ReLU of this whole column. -/
theorem coarseAfterFine_column (P : Parameters) (t : ℝ) (j : Fin 4) (i : Fin 10) :
    coarseAfterFine P t (i, feature j) = carriedColumn t j i := by
  fin_cases j <;> fin_cases i <;>
    norm_num [coarseAfterFine, heldBank, coholdRow, Parameters.withGain,
      groupActivity, coarseGroup, fineBank, finePrefix, fineGroup, groupBank,
      feature, fine, parent, sibling, carriedColumn, ownFeatureCoefficient,
      siblingFeatureCoefficient, parentCoefficient, ownFineCoefficient, siblingFineCoefficient,
      bindingDecay, activeDecay, inactiveDecay, Fin.sum_univ_succ, Finset.sum_range_succ] <;>
    ring

end
end MindFormal.A699Shared.FourPort
