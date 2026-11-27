import MindFormal.Chapters.Ch08.ValueWriter
import MindFormal.Run.OwnLinearNoise
set_option linter.style.header false
set_option linter.style.whitespace false

/-! VF9: one declared value read of the existing native driver, its combined
state-dependent loading, and simultaneous history signs. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
open ItoFiltration

/-- The fixed fear read as a functional on the existing coordinate space. -/
def valueReadRow {N n : ℕ} {T Λ : Type*} (w : Fin N) (ℓ : T → Fin n → ℝ) :
    CoordinateIndex (Fin N) n T Λ → ℝ
  | .inr (.inr (.inl (i,b,a))) => if i=w then ℓ a b else 0
  | _ => 0

theorem valueReadRow_apply {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (w : Fin N) (ℓ : T → Fin n → ℝ) (v : CoordinateIndex (Fin N) n T Λ → ℝ) :
    ∑ c,valueReadRow w ℓ c*v c =
      ∑ a,∑ b,ℓ a b*v (.inr (.inr (.inl (w,b,a)))) := by
  classical
  simp only [Fintype.sum_sum_type]
  simp_rw [Fintype.sum_prod_type]
  simpa [valueReadRow] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (b : Fin n) (a : T) ↦ ℓ a b*v (.inr (.inr (.inl (w,b,a))))))

/-- The scalar read is formed before the loading's source norm is taken.
The loading condition is local to the complete enclosure; the tail includes
all native coordinates and arbitrary correlations, with no constant-loading hold. -/
theorem value_read_tail {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)
    (w : Fin N) (ℓ : T → Fin n → ℝ) {H : ℝ≥0} (hH : H≤E.horizon)
    {b Γ : ℝ} (hb : 0<b) :
    E.ground.μ.real {z | (∃ t≤H,b≤|E.linearNoise (valueReadRow w ℓ) t z|) ∧
      E.LinearLoadingBound (valueReadRow w ℓ) H Γ z} ≤
      (if Γ=0 then 0 else 2*Real.exp (-b^2/(2*(Γ^2*H)))) := by
  simpa [projectedNoisePrice] using E.linearNoise_tail (valueReadRow w ℓ) hH hb

/-- VF9's unstopped history certificate. E is any admitted experiment;
its whole enclosure is paid once and only the combined read's tail is paid.
Every random drift integral and its two sign implications hold on the same
measurable event. In particular they are not conditional probabilities
formed after selecting a drift sign. -/
theorem value_read_certificate {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)
    (w : Fin N) (ℓ : T → Fin n → ℝ) {H : ℝ≥0} (hH : H≤E.horizon)
    {b Γ ε : ℝ} (hb : 0<b) (enclosure : Set Ω) (hm : MeasurableSet enclosure)
    (he : 1-ε≤E.ground.μ.real enclosure)
    (hl : ∀ z∈enclosure,E.LinearLoadingBound (valueReadRow w ℓ) H Γ z) :
    ∃ good : Set Ω,MeasurableSet good ∧ good⊆enclosure ∧
      1-min 1 (ε+(if Γ=0 then 0 else 2*Real.exp (-b^2/(2*(Γ^2*H)))))≤
        E.ground.μ.real good ∧
      ∀ z∈good,∀ t∈Icc 0 (H:ℝ),
        let G := E.own.data.toPhysicalNoiseData.globalData z
        let F := fun s ↦ ∑ a,∑ b,ℓ a b*mindValue (G.state s) w b a
        let drift := ∫ s in (0:ℝ)..t,G.data.presence (mindTrace (G.state s) w)*
          ∑ a,∑ b,ℓ a b*(G.data.η b*
            G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b)
        F t-F 0∈Icc (drift-b) (drift+b) ∧
          (drift< -b → F t<F 0) ∧ (b<drift → F 0<F t) := by
  obtain ⟨good,hgm,hge,_,hprob,hnoise⟩ := E.linear_allowance_event
    (K := Unit) (fun _ ↦ valueReadRow w ℓ) hH (fun _ ↦ b) (fun _ ↦ Γ)
    (fun _ ↦ hb) enclosure hm he
  refine ⟨good,hgm,hge,?_,?_⟩
  · simpa [projectedNoisePrice] using hprob
  · intro z hz t ht G F drift
    have hn := hnoise z hz () (hl z (hge hz)) t.toNNReal
      (Real.toNNReal_le_iff_le_coe.mpr ht.2)
    rw [valueReadRow_apply] at hn
    have ha : F t-F 0=drift+
        ∑ a,∑ b,ℓ a b*G.driver t.toNNReal (.inr (.inr (.inl (w,b,a)))) :=
      actual_read_accounting G t ht.1 w ℓ
    obtain ⟨h1,h2⟩ := abs_lt.mp hn
    exact ⟨⟨by linarith,by linarith⟩,fun h ↦ by linarith,fun h ↦ by linarith⟩


/-- A zero combined loading has no read innovation at any time of the
stopped enclosure, almost surely. This includes arbitrary state dependence. -/
theorem value_read_zero_loading {Ω : Type*} [MeasurableSpace Ω]
    {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (w : Fin N) (ℓ : T → Fin n → ℝ)
    {H : ℝ≥0} (hH : H≤E.horizon) :
    ∀ᵐ z ∂E.ground.μ,E.LinearLoadingBound (valueReadRow w ℓ) H 0 z →
      ∀ t≤H,E.linearNoise (valueReadRow w ℓ) t z=0 := by
  have := E.ground.probability
  have hz (k : ℕ) : ∀ᵐ z ∂E.ground.μ,
      ¬ ((∃ t≤H,(1:ℝ)/(k+1)≤|E.linearNoise (valueReadRow w ℓ) t z|) ∧
        E.LinearLoadingBound (valueReadRow w ℓ) H 0 z) := by
    have ht := value_read_tail E w ℓ hH (b := (1:ℝ)/(k+1)) (Γ := 0) (by positivity)
    have hr : E.ground.μ.real {z |
        (∃ t≤H,(1:ℝ)/(k+1)≤|E.linearNoise (valueReadRow w ℓ) t z|) ∧
          E.LinearLoadingBound (valueReadRow w ℓ) H 0 z}=0 :=
      le_antisymm (by simpa using ht) measureReal_nonneg
    have hn := (measureReal_eq_zero_iff (μ := E.ground.μ)).mp hr
    rw [ae_iff]
    simpa only [not_not] using hn
  filter_upwards [ae_all_iff.mpr hz] with z hzs hl t htm
  by_contra hne
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (abs_pos.mpr hne)
  exact hzs k ⟨⟨t,htm,hk.le⟩,hl⟩

end
end MindFormal
