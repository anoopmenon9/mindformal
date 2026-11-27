import MindFormal.Example.A699Shared.PulseReadTail
import MindFormal.Example.AstraCarried.PulseMargins
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory AstraCarried
open scoped NNReal BigOperators
variable {I : Type*} [Finite I] {N : ℕ}

def singleLaunch (P : Parameters) : ℝ≥0 :=
  ⟨launchDuration P.ν (9/10) (1/5), (launchDuration_properties
    (by exact_mod_cast P.ν_pos) (by norm_num : (0 : ℝ) < 1/5)
    (by norm_num : (1/5 : ℝ) < 9/10)).1.le⟩

def poolReadSpec (good bad : Finset (Fin N)) (τ H : ℝ) : ReadSpec N where
  hit := good
  miss := bad
  retain := good
  holdFrom := τ + H/2

/-- A single finite pulse serves every view and every learned bank in
the finite battery. The pulse excludes premature wrong arrivals; the
continued features move under I, and simultaneous holding lasts for half
the read aperture. All entering trace values in [0,1] are retained. -/
theorem pulse_pool_battery (P : Parameters) (W : I → RelationBank N)
    (V : I → Fin N → ℝ) (hV : ∀ ι j, 0 ≤ V ι j) (cue : I → Fin N)
    (good bad : I → Finset (Fin N))
    (hunfed : ∀ ι j, j ∈ good ι ∪ bad ι → j ≠ cue ι)
    (H : ℝ≥0) {α η : ℝ} (hη : 0 < η) (hηα : η < α)
    (hideal : ∀ ι,
      let x := idealActivity P (W ι) (V ι) (hV ι) (cueActivity {cue ι} (1 / 5))
        (cueActivity_nonnegative _ (by norm_num))
      (∀ t ∈ Icc (0 : ℝ) H, (H : ℝ) / 2 ≤ t → ∀ j ∈ good ι, α + 2 * η ≤ x t j) ∧
      (∀ t ∈ Icc (0 : ℝ) H, ∀ j ∈ bad ι, x t j + 2 * η < α)) :
    ∃ (U : ℝ) (hU : 0 < U), ∀ ι (r : Fin N → ℝ) (hr : ∀ j, r j ∈ Icc 0 1),
      (poolReadSpec (good ι) (bad ι) (singleLaunch P) H).margin (singleLaunch P + H) α η
        (referencePath (Calendar.pulseThen (cueActivity {cue ι} U) (V ι)
          (cueActivity_nonnegative _ hU.le) (hV ι) (singleLaunch P)) P
          ⟨blankState (W ι) r, blankState_physical _ r (fun j ↦ (hr j).1)⟩
          (singleLaunch P + H)) := by
  classical
  let := Fintype.ofFinite I
  let K := ∑ ι, ‖W ι‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hWi (ι : I) : ‖W ι‖ ≤ K :=
    Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ ι)
  have hp (ι : I) := pulse_read_close_tail P {cue ι} (by simp)
    (by norm_num : (0 : ℝ) < 1/5) (by norm_num : (1/5 : ℝ) ≤ 1)
    (by norm_num : (1/5 : ℝ) < 1/(({cue ι} : Finset (Fin N)).card : ℝ)-1/10)
    (V ι) (hV ι) K hK (by norm_num : (0 : ℝ) ≤ 1)
    (show 0 < η/2 by positivity) H
  choose δ hδ u hu hclose using hp
  let U := (∑ ι, u ι)+1
  have hU : 0 < U := by
    dsimp [U]
    have := Finset.sum_nonneg (s := Finset.univ) (fun ι _ ↦ (hu ι).le)
    linarith
  have hUi (ι : I) : u ι ≤ U := by
    have hh := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) ↦ (hu j).le)
      (Finset.mem_univ ι)
    dsimp [U]
    linarith
  refine ⟨U,hU,?_⟩
  intro ι r hr
  have hh := hclose ι U (hUi ι) (W ι) (hWi ι) (W ι)
    (by simpa only [sub_self, norm_zero] using (hδ ι).le) r hr
  simp only [Finset.card_singleton, Nat.cast_one, div_one,
    show (1 : ℝ)-1/10 = 9/10 by norm_num] at hh
  have hmiss : ∀ j ∈ (poolReadSpec (good ι) (bad ι) (singleLaunch P) H).miss,
      j ∉ ({cue ι} : Finset (Fin N)) := by
    intro j hj
    simpa only [Finset.mem_singleton] using
      (hunfed ι j (Finset.mem_union_right _ hj))
  apply pulse_reference_margins P {cue ι} (by norm_num : (0 : ℝ) ≤ 1/5) hU.le
    (singleLaunch P).coe_nonneg hη.le hηα (V ι) (hV ι) (W ι) (W ι) r
    (fun j ↦ (hr j).1) (singleLaunch P+H) (by simp) _
    (by dsimp [poolReadSpec]; linarith [H.coe_nonneg]) hmiss
  · simpa only [NNReal.coe_add, add_sub_cancel_left, poolReadSpec] using
      (hideal ι).1 (H : ℝ) ⟨H.coe_nonneg,le_rfl⟩ (by linarith [H.coe_nonneg])
  · simpa only [NNReal.coe_add, add_sub_cancel_left, poolReadSpec] using (hideal ι).2
  · simpa only [NNReal.coe_add, poolReadSpec, add_sub_cancel_left, add_sub_cancel_right]
      using (hideal ι).1
  · exact hh.1
  · intro t ht i
    have ht' : t ∈ Icc (0 : ℝ) H := by
      simpa only [NNReal.coe_add, add_sub_cancel_left] using ht
    exact hh.2 t ht' i

end
end MindFormal.A699Shared
