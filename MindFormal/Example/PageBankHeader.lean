import MindFormal.Example.PageBankState
import MindFormal.Example.PageBankWorld
import MindFormal.Example.PageBankTargets
import MindFormal.Example.PageBankClocks
set_option linter.style.header false

/-! The header certificate on the bank's original own-noise run and native search. -/
namespace MindFormal.PageBank.InWorld
noncomputable section
open Set
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
variable (P : Program M n) (s : ℝ) (hs : 0 < s)
  (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G)
  (H : ℝ≥0) (W : ConstructedWorld (PageFamily.mind (parameters s hs)) G) (ω : Ω)

local notation "bank" => experimentWorld P s hs G hG H W
local notation "run" => StateExperiment.supportHistory (experimentWorld P s hs G hG H W) ω

/-- During the actual header, the complete noisy target is at least .78 for
C and zero for A/B. The only noise restriction is on the twelve billed rows. -/
theorem header_targets {T : ℝ} (hTH : T ≤ 1 / 100)
    (hu : ∀ r ∈ Ioc 0 T, (run).input r = PageDelivery.header)
    (hξx : ∀ r ∈ Icc 0 T, ∀ i,
      |(run).driver r.toNNReal (.inr (.inl i))| ≤ 1 / 1000)
    (hξW : ∀ r ∈ Icc 0 T, ∀ i j,
      |(run).driver r.toNNReal (.inl (i, j))| ≤ 1 / 1000) :
    ∀ r ∈ Ioc 0 T, (78 / 100 : ℝ) ≤ (run).target 2 r ∧
      ∀ i : Fin 3, i ≠ 2 → (run).target i r = 0 := by
  intro r hr
  have hxx u (huu : u ∈ Icc 0 r) i := hξx u ⟨huu.1, huu.2.trans hr.2⟩ i
  have hww u (huu : u ∈ Icc 0 r) i j := hξW u ⟨huu.1, huu.2.trans hr.2⟩ i j
  have hinput u (huu : u ∈ Ioc 0 r) (i : Fin 3) : (run).input u i ≤ 600 := by
    rw [hu u ⟨huu.1, huu.2.trans hr.2⟩]
    fin_cases i <;> norm_num [PageDelivery.header]
  have hx i : mindActivity ((run).state r) i ≤ 1 :=
    (header_activity P s hs G hG H W ω hr.1.le hxx i).le.trans (by norm_num)
  have htr i : mindTrace ((run).state r) i () ≤ 1 :=
    (header_trace P s hs G hG H W ω hr.1.le hxx i).le
  have hw i j : |mindRelation ((run).state r) i j| ≤ 7 / 1000 :=
    (header_relations P s hs G hG H W ω hr.1.le (hr.2.trans hTH) hinput hxx hww i j).le
  let J := assembledInputs (run).data ((run).input r) ((run).pulse r) ((run).state r)
  have hJ : 0 ≤ J := fun i ↦ (run).data.transform.nonneg _
  have hinputeq : (run).input r = PageDelivery.gateInput 600 false false := by
    rw [hu r hr]
    ext i
    fin_cases i <;> norm_num [PageDelivery.header, PageDelivery.gateInput]
  have hp i : |J i - PageDelivery.gateInput 600 false false i| ≤ (31 / 1000 : ℝ) * 600 := by
    rw [← hinputeq]
    have hb := input_perturbation hs ((run).state r) ((run).input r) ((run).pulse r)
      ((run).realPath r).property hx htr hw ((run).input_nonneg r) ((run).pulse_mem r) i
    exact hb.trans (by norm_num)
  refine ⟨?_, fun i hi ↦ ?_⟩
  · have hh := gate_target_correct (by norm_num : (600 : ℝ) ≤ 600)
      false false J hJ hp 2 rfl
    change (7852 / 10000 : ℝ) < normalizedTarget 1 (1 / 10) J 2 at hh
    change (78 / 100 : ℝ) ≤ normalizedTarget 1 (1 / 10) J 2
    linarith
  · exact gate_target_wrong (by norm_num : (600 : ℝ) ≤ 600) false false J hJ hp i hi

/-- A wrong header actor stays strictly below .004 up to the first act. -/
theorem header_wrong_score {t : ℝ} (ht : 0 ≤ t) (htH : t ≤ 1 / 100)
    (hu : ∀ r ∈ Ioc 0 t, (run).input r = PageDelivery.header)
    (hξx : ∀ r ∈ Icc 0 t, ∀ i,
      |(run).driver r.toNNReal (.inr (.inl i))| ≤ 1 / 1000)
    (hξW : ∀ r ∈ Icc 0 t, ∀ i j,
      |(run).driver r.toNNReal (.inl (i, j))| ≤ 1 / 1000)
    {i : Fin 3} (hi : i ≠ 2) :
    (run).reads.output (physicalReadState i ((run).realPath t)) < 4 / 1000 := by
  have htarg := header_targets P s hs G hG H W ω htH hu hξx hξW
  have hb := ((run).activity_from_bounds i le_rfl ht (lo := 0) (hi := 0)
    (b := 1 / 1000) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (fun r hr ↦ by rw [(htarg r hr).2 i hi]; exact ⟨le_rfl, le_rfl⟩)
    (fun r hr ↦ by simpa [(run).driver_zero] using hξx r hr i)).2
  rw [start_zero P s hs G hG H W ω] at hb
  simp only [referenceActivity, mindActivity, Pi.zero_apply, sub_self,
    zero_mul, zero_add] at hb
  have he := (abs_lt.mp (native_score_error P s hs G hG H W ω t i).2).2
  change (run).state t (.inr (.inl i)) ≤ 2 * (1 / 1000) at hb
  change _ - (run).state t (.inr (.inl i)) < 1 / 500 at he
  linarith

/-- If no act has interrupted the header, C's actual output score exceeds
.489 at .01. No restriction is made on the value innovations. -/
theorem header_correct_score
    (hu : ∀ r ∈ Ioc 0 (1 / 100 : ℝ), (run).input r = PageDelivery.header)
    (hξx : ∀ r ∈ Icc 0 (1 / 100 : ℝ), ∀ i,
      |(run).driver r.toNNReal (.inr (.inl i))| ≤ 1 / 1000)
    (hξW : ∀ r ∈ Icc 0 (1 / 100 : ℝ), ∀ i j,
      |(run).driver r.toNNReal (.inl (i, j))| ≤ 1 / 1000) :
    (489 / 1000 : ℝ) <
      (run).reads.output (physicalReadState 2 ((run).realPath (1 / 100))) := by
  have htarg := header_targets P s hs G hG H W ω le_rfl hu hξx hξW
  have hb := ((run).activity_from_bounds 2 le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 100)
    (lo := 78 / 100) (hi := 9 / 10) (b := 1 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun r hr ↦ ⟨(htarg r hr).1, by
      have hh := ((run).target_bounds 2 r).2
      change (run).target 2 r < 1 - (1 / 10 : ℝ) at hh
      linarith⟩)
    (fun r hr ↦ by simpa [(run).driver_zero] using hξx r hr 2)).1
  rw [start_zero P s hs G hG H W ω] at hb
  have hν : (run).data.activity.ν = 100 := rfl
  simp only [referenceActivity, hν, mindActivity, Pi.zero_apply] at hb
  norm_num at hb
  have he := (abs_lt.mp (native_score_error P s hs G hG H W ω (1 / 100) 2).2).1
  change -(1 / 500 : ℝ) < _ - (run).state (1 / 100) (.inr (.inl 2)) at he
  linarith [score_numbers.1]

/-- The original first native action is C by .01. Only the received header through
the capped first hit is used; its agreement hold is charged separately. -/
theorem header_first
    (hinput : ∀ r ∈ Ioc 0 (headerClock P s hs G hG H W ω : ℝ),
      (run).input r = PageDelivery.header)
    (hξx : ∀ r ∈ Icc 0 (1 / 100 : ℝ), ∀ i,
      |(run).driver r.toNNReal (.inr (.inl i))| ≤ 1 / 1000)
    (hξW : ∀ r ∈ Icc 0 (1 / 100 : ℝ), ∀ i j,
      |(run).driver r.toNNReal (.inl (i, j))| ≤ 1 / 1000) :
    ∃ τ ∈ Icc (0 : ℝ) (1 / 100),
      (((run).native (1 / 100) false).search 0).event = some (τ, 2) ∧
      (∀ i, mindActivity ((run).state τ) i < 902 / 1000) ∧
      (∀ i, mindTrace ((run).state τ) i () < 1) ∧
      ∀ i j, |mindRelation ((run).state τ) i j| < 7 / 1000 := by
  let S := (run).native (1 / 100) false
  cases he : (S.search 0).event with
  | none =>
    have hcap : headerClock P s hs G hG H W ω = 1 / 100 := by
      apply WithTop.coe_injective
      rw [coe_headerClock]
      apply min_eq_right
      apply le_of_not_ge
      intro hh
      have hn := (physicalGlobal_hitTime_le (run) (1 / 100) false 0).mp hh
      apply hn
      rwa [← physicalGlobal_native_event]
    have hu r (hr : r ∈ Ioc (0 : ℝ) (1 / 100)) :=
      hinput r (by simpa only [hcap, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat] using hr)
    have hc := header_correct_score P s hs G hG H W ω hu hξx hξW
    have hn := (S.search 0).deferred he (1 / 100)
      ⟨by rw [S.initial_release]; norm_num, le_rfl⟩ 2
    change (run).reads.output (physicalReadState 2 ((run).realPath (1 / 100))) -
      (3 / 10 : ℝ) < 0 at hn
    linarith
  | some p =>
    rcases p with ⟨τ, i⟩
    have ha := (S.search 0).attained τ i he
    have ht : τ ∈ Icc (0 : ℝ) (1 / 100) :=
      ⟨by simpa [S.initial_release] using ha.1, ha.2.1⟩
    have hcap := headerClock_hit P s hs G hG H W (1 / 100) ω he ht.2
    have hu r (hr : r ∈ Ioc (0 : ℝ) τ) :=
      hinput r (by simpa only [hcap, Real.coe_toNNReal _ ht.1] using hr)
    have hxx r (hr : r ∈ Icc 0 τ) k := hξx r ⟨hr.1, hr.2.trans ht.2⟩ k
    have hww r (hr : r ∈ Icc 0 τ) k l := hξW r ⟨hr.1, hr.2.trans ht.2⟩ k l
    have hi : i = 2 := by
      by_contra hne
      have hw := header_wrong_score P s hs G hG H W ω ht.1 ht.2 hu hxx hww hne
      have hq := ha.2.2
      change 0 ≤ (run).reads.output (physicalReadState i ((run).realPath τ)) -
        (3 / 10 : ℝ) at hq
      linarith
    subst i
    refine ⟨τ, ht, rfl, header_activity P s hs G hG H W ω ht.1 hxx,
      header_trace P s hs G hG H W ω ht.1 hxx, ?_⟩
    apply header_relations P s hs G hG H W ω ht.1 ht.2 _ hxx hww
    intro r hr i
    rw [hu r hr]
    fin_cases i <;> norm_num [PageDelivery.header]

end
end MindFormal.PageBank.InWorld
