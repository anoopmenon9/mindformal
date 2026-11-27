import MindFormal.Chapters.Ch11.PageConsequences.QuietPersistence
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.PageConsequences
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators

/-- TR2's holding-time price is on the original positive-noise experiment.
The only state holds are its declared entering preparation. The holding
activity, quiet focus, relation cap and forcing bound are all conclusions. -/
theorem persistence_probability {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : PageReductions.Flat.Parameters N) (hsat : P.saturated=false)
    (B : EquationGround Ω (PageReductions.Flat.Coord N)) (hB : CompletedEquationGround B)
    (H a h : ℝ≥0) (hh : 0 < h) (hH : a+h ≤ H)
    (W : ConstructedWorld (PageReductions.Flat.mind P) B) (q p : Fin N)
    (X K0 K bx bw Q0 R0 w0 sx sw εprep : ℝ)
    (hbx : 0 < bx) (hbw : 0 < bw) (hK : 0 ≤ K)
    (hQ : 0 < Q0) (hR : 0 < R0) (hw0 : 0 ≤ w0)
    (hbar : X < P.attention) (hX : 1-P.activity.g+2*bx ≤ X)
    (hnx : ∀ i, P.noise (.inr (.inl i))=sx)
    (hnW : ∀ i j, P.noise (.inl (i,j))=sw)
    (prep : Set Ω) (hprep : MeasurableSet prep) (prepPrice : B.μ.real prepᶜ ≤ εprep)
    (input : ∀ ω ∈ prep, ∀ t ∈ Ioc (a:ℝ) (a+h),
      ∀ hist, ChronologicalHistory hist → W.world t (actionPast t hist) ω=0)
    (enter : ∀ ω ∈ prep,
      let G := (PageReductions.Flat.experimentWorld P B hB H W).supportHistory ω
      (∀ i, mindActivity (G.state a) i+2*bx ≤ X) ∧
      (∀ i, mindTrace (G.state a) i () ≤ X) ∧
      (∀ i j, |mindRelation (G.state a) i j| ≤ K0) ∧
      Q0 ≤ mindActivity (G.state a) q ∧ R0 ≤ mindTrace (G.state a) p () ∧
      w0 ≤ mindRelation (G.state a) q p ∧ G.pulse a=0)
    (close : K0+P.gain*h*PageReductions.Query.force P 0 X K+bw < K)
    (hQmin : 0 < Q0*Real.exp (-P.activity.ν*h)-4*bx)
    (hF : 0 < P.β*(Q0*Real.exp (-P.activity.ν*h)-4*bx)-(1-P.β)*(N*K*X)) :
    let E := PageReductions.Flat.experimentWorld P B hB H W
    let Fmin := P.gain*(R0*Real.exp (-P.rate*h))*
      (P.β*(Q0*Real.exp (-P.activity.ν*h)-4*bx)-(1-P.β)*(N*K*X))
    let amax := P.gain*((1-P.β)*X^2+P.β*X)
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ prep ∧
      1-εprep-min 1 (PageReductions.Flat.tubePrice N sx sw bx bw h) ≤ B.μ.real good ∧
      ∀ᵐ ω ∂B.μ, ω ∈ good → ∀ t ∈ Icc (a:ℝ) (a+h),
        (E.supportHistory ω).pulse t=0 ∧
        (∀ i j, |mindRelation ((E.supportHistory ω).state t) i j| < K) ∧
        w0*Real.exp (-amax*(t-a))+(Fmin/amax)*(1-Real.exp (-amax*(t-a)))-2*bw ≤
          mindRelation ((E.supportHistory ω).state t) q p := by
  classical
  intro E Fmin amax
  have := B.probability
  let τ : Ω → ℝ≥0 := fun _ ↦ a
  have hτ := isStoppingTime_const B.filtration a
  have hhor : ∀ᵐ ω ∂B.μ, τ ω+h ≤ E.horizon := Eventually.of_forall fun _ ↦ hH
  let bad := E.ownExcursion PageReductions.Flat.billedRow (PageReductions.Flat.billedBound bx
    bw) τ h
  have hm : MeasurableSet bad := E.ownExcursion_measurable
    (PageReductions.Flat.constantNoise P) _ _ hτ h hhor
  have hp := PageReductions.Flat.tube_probability P B hB H W hbx hbw hnx hnW hτ h hh hhor
  have hcomp := probReal_add_probReal_compl (μ := B.μ) (hprep.inter hm.compl)
  have hbad : (prep ∩ badᶜ)ᶜ=prepᶜ ∪ bad := by
    ext ω
    simp only [mem_compl_iff,mem_inter_iff,mem_union]
    tauto
  rw [hbad] at hcomp
  have hu := measureReal_union_le (μ := B.μ) prepᶜ bad
  refine ⟨prep∩badᶜ,hprep.inter hm.compl,inter_subset_left,?_,?_⟩
  · change B.μ.real bad ≤ _ at hp
    linarith
  · filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω hω hgood
    let G := E.supportHistory ω
    obtain ⟨ex,er,eW,eQ,eR,ew,eq⟩ := enter ω hgood.1
    have hn (t) (ht : t ∈ Icc (a:ℝ) (a+h)) (d : PageReductions.Flat.Billed N) :=
      E.driver_of_no_excursion PageReductions.Flat.billedRow (PageReductions.Flat.billedBound bx
        bw)
        hω hgood.2 (by simpa only [τ,NNReal.coe_add] using ht) d
    have hin : ∀ t ∈ Ioc (a:ℝ) (a+h), G.input t=0 := by
      intro t ht
      rw [PageReductions.Flat.input_from_native_history P B hB H W ω hω (a+h) t
        ⟨a.coe_nonneg.trans ht.1.le,by simpa only [NNReal.coe_add] using ht.2⟩]
      exact input ω hgood.1 t ht _ (((G.toFinite (a+h)).coupledHistory false).property)
    have path := quiet_persistence P hsat G rfl rfl a h q p X K0 K bx bw Q0 R0 w0
      hbx.le hbw.le hK hQ hR hw0 hbar hX ex er eW eQ eR ew eq hin
      (fun t ht i ↦ hn t ht (.inr i)) (fun t ht i j ↦ hn t ht (.inl (i,j))) close
    intro t ht
    exact ⟨(path.1 t ht).1,(path.1 t ht).2.2,path.2 hQmin hF t ht⟩

/-- The printed strict logarithmic cutoff is evaluated only within the
certified holding window. It supplies no count when that window is too short. -/
theorem persistence_cutoff {A Kr w0 c b t : ℝ} (hA : 0 < A)
    (h0 : w0 < c+2*b) (hK : c+2*b < Kr) :
    c < w0*Real.exp (-A*t)+Kr*(1-Real.exp (-A*t))-2*b ↔
      Real.log ((Kr-w0)/(Kr-c-2*b))/A < t := by
  have hc : 0 < Kr-c-2*b := by linarith
  have hw : 0 < Kr-w0 := by linarith
  have hr := Real.log_lt_log_iff (Real.exp_pos (-A*t))
    (div_pos hc hw)
  rw [Real.log_exp,Real.log_div hc.ne' hw.ne'] at hr
  rw [Real.log_div hw.ne' hc.ne',div_lt_iff₀ hA]
  constructor
  · intro h
    have he : Real.exp (-A*t) < (Kr-c-2*b)/(Kr-w0) := by
      rw [lt_div_iff₀ hw]; nlinarith
    have hl := hr.mpr he
    linarith
  · intro h
    have he := hr.mp (show -A*t < Real.log (Kr-c-2*b)-Real.log (Kr-w0) by linarith)
    rw [lt_div_iff₀ hw] at he
    nlinarith

end
end MindFormal.PageConsequences
