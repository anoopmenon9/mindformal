import MindFormal.Run.A641Awareness.NativeTightness
import MindFormal.Tools.A641Awareness.Drain
import MindFormal.Tools.A641Awareness.FullRank
import MindFormal.Tools.A641Awareness.LinearTrials
import MindFormal.Tools.A641Awareness.RepeatedTrials

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators Matrix
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

theorem native_drain_block (a : A)
    (floor : ∀ i,(E.normal.range a).lower (.inr (.inl i))=some 0)
    (uncapped : ∀ i,(E.normal.range a).upper (.inr (.inl i))=none)
    (L : Fin (N a) → J → ℝ)
    (hloading : ∀ i t ω j,(E.observed.member a).amplitude
      (E.observed.path a t ω,E.observed.input t ω a,E.observed.rawMode t ω a)
        (.inr (.inl i)) j=L i j)
    (s : ℝ≥0) (R b e : ℝ) (hR : 0 ≤ R) (hb : 0 ≤ b) (c : J → ℝ)
    (control : ∀ (f : J → ℝ) (t : ℝ),(∀ j,|f j-c j*t| ≤ e) → ∀ i,
      |(∑ j,L i j*f j)+(R+(E.observed.member a).activity.ν*
        (1-(E.observed.member a).activity.g))*t| ≤ b) :
    ∀ᵐ ω ∂μ,(∑ i,mindActivity (E.observed.path a s ω) i) ≤ R →
      BrownianFiltration.future B s ω ∈ linearGrid 1 c e →
      ∀ i,mindActivity (E.observed.path a (s+1) ω) i ≤ 2*b := by
  let H := s+1
  have hn := ae_all_iff.mpr fun i ↦ native_activity E a H i (floor i) (uncapped i)
  have hc := ae_all_iff.mpr fun i ↦ activity_constant_innovation E a H i L (hloading i)
  filter_upwards [hn,hc,linearGrid_future_allTime hB 1 s c e,E.observed.physical]
    with ω hn hc ht hp hstart hgrid i
  obtain ⟨x,w,f,hx,hw,hf,hd,_⟩ := hn i
  let cut : HorizonTime (H:ℝ) := ⟨s,s.coe_nonneg,by simp [H]⟩
  have hunit : (H:ℝ)-cut=1 := by dsimp [H,cut];ring
  have hsx : x cut ≤ R := by
    rw [hx]
    exact (Finset.single_le_sum (fun j _ ↦ (hp a s).1 j) (Finset.mem_univ i)).trans hstart
  have hforce (t : HorizonTime (H:ℝ)) :
      f t ≤ (E.observed.member a).activity.ν*(1-(E.observed.member a).activity.g) := by
    rw [hf]
    apply mul_le_mul_of_nonneg_left _ (E.observed.member a).activity.ν_pos.le
    have hh := (assembledTarget_bounds (E.observed.member a).drift
      (E.observed.input ⟨t,t.property.1⟩ ω a) (E.observed.rawMode ⟨t,t.property.1⟩ ω a)
      (E.observed.path a ⟨t,t.property.1⟩ ω) i).2.le
    change target E.observed a ⟨t,t.property.1⟩ ω i ≤ _ at hh
    exact (sub_le_self _ (hd.nonnegative t)).trans hh
  have hw' (t : HorizonTime (H:ℝ)) :
      w t=∑ j,L i j*(B j ⟨t,t.property.1⟩ ω-B j 0 ω) :=
    (hw t).trans (hc i ⟨t,t.property.1⟩ t.property.2)
  have hdriver (t : HorizonTime ((H:ℝ)-cut)) :
      w (shiftTime cut t)-w cut=
        ∑ j,L i j*(B j (s+⟨t,t.property.1⟩) ω-B j s ω) := by
    rw [hw',hw',← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change L i j*(B j (s+⟨t,t.property.1⟩) ω-B j 0 ω)-
      L i j*(B j s ω-B j 0 ω)=_
    ring
  have hh := scalar_drain_shift H.coe_nonneg x w f hd cut hunit R
    ((E.observed.member a).activity.ν*(1-(E.observed.member a).activity.g)) b hR hb hsx
    hforce (fun t ↦ by
      rw [hdriver]
      apply control _ _ _ i
      intro j
      exact ht hgrid j ⟨t,t.property.1⟩ (by
        change (t:ℝ) ≤ 1
        simpa only [hunit] using t.property.2))
  rw [hx] at hh
  exact hh

/-- Actual complete native activities enter the low box arbitrarily late.
The proof combines finite-state tightness, a right inverse on the original
sources, independent deterministic future tubes and disjoint first-success
trials. No recurrence or native restart property is supplied. -/
theorem native_empty_skeleton (a : A)
    (floor : ∀ i,(E.normal.range a).lower (.inr (.inl i))=some 0)
    (uncapped : ∀ i,(E.normal.range a).upper (.inr (.inl i))=none)
    (L : Matrix (Fin (N a)) J ℝ) (hL : (L*L.transpose).PosDef)
    (hloading : ∀ i t ω j,(E.observed.member a).amplitude
      (E.observed.path a t ω,E.observed.input t ω a,E.observed.rawMode t ω a)
        (.inr (.inl i)) j=L i j)
    (α : ℝ) (hα : 0 < α) :
    ∀ᵐ ω ∂μ,∀ M : ℕ,∃ k,M ≤ k ∧ ∀ i,mindActivity (E.observed.path a k ω) i < α := by
  let F : Filtration ℕ mΩ := ⟨fun k ↦ ℱ k,
    fun _ _ h ↦ ℱ.mono (Nat.cast_le.mpr h),fun k ↦ ℱ.le k⟩
  let V (k : ℕ) : Set Ω := {ω | ∀ i,mindActivity (E.observed.path a k ω) i < α}
  have hVm (k : ℕ) : MeasurableSet[F k] (V k) := by
    simp only [V,ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt
      (activity_adapted E.observed a i k).measurable measurable_const
  apply recurrent_trials μ F V hVm
  intro ε hε
  obtain ⟨R,hR,hRt⟩ := native_total_tight E a floor uncapped L (fullrank_rows L hL) hloading ε hε
  obtain ⟨c,e,he,hcontrol⟩ := fullrank_tube_control L hL
    (fun _ ↦ -(R+(E.observed.member a).activity.ν*(1-(E.observed.member a).activity.g)))
    (by positivity : 0 < α/4)
  let C (k : ℕ) : Set Ω := {ω | (∑ i,mindActivity (E.observed.path a k ω) i) ≤ R}
  let T (k : ℕ) : Set Ω := (BrownianFiltration.future B k) ⁻¹' linearGrid 1 c e
  let p := μ.real ((fun ω j t ↦ B j t ω) ⁻¹' linearGrid 1 c e)
  refine ⟨C,T,p,linearGrid_pos hB 1 c he (by norm_num),?_,?_,?_,?_,?_,?_⟩
  · intro k
    exact measurableSet_le (Finset.measurable_sum Finset.univ fun i _ ↦
      (activity_adapted E.observed a i k).measurable) measurable_const
  · intro k
    exact (measurableSet_linearGrid 1 c e).preimage (hB.measurable_future k)
  · intro k
    exact linearGrid_future_mass hB 1 k c e
  · intro k
    simpa only [C,compl_ofPred,not_le] using hRt k
  · intro k D hD
    rw [show μ.real (D ∩ T k)=μ.real D*μ.real (T k) from
      linearGrid_future_inter hB 1 k c e hD,linearGrid_future_mass hB 1 k c e]
  · intro k
    have hd := native_drain_block E a floor uncapped L hloading k R (α/4) e hR
      (by positivity) c (fun f t hf i ↦ by
        simpa only [neg_mul,sub_neg_eq_add] using hcontrol f t hf i)
    filter_upwards [hd] with ω hω hmem i
    have hh := hω hmem.1 hmem.2 i
    change mindActivity (E.observed.path a (k+1:ℕ) ω) i < α
    push_cast
    exact hh.trans_lt (by linarith)

end
end MindFormal.A641Awareness
