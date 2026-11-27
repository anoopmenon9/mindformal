import MindFormal.Chapters.Ch06.MovingTargetComparison
import MindFormal.Equations.ReportIllustrations
import MindFormal.Run.OwnRun
set_option linter.style.header false
set_option linter.style.whitespace false

/-! A2--A3, using full native charge enclosures and the entry's stated
scalar comparison passage bounds. No Gaussian law is assigned to an adapted row. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

private theorem complete_share_box {j l u p pl pu g : ℝ}
    (hl : 0  ≤  l) (hpl : 0<pl) (hj : l  ≤  j) (hju : j  ≤  u)
    (hp : pl  ≤  p) (hpu : p  ≤  pu) :
    max (l/(l+pu)-g) 0   ≤   max (j/(j+p)-g) 0  ∧ 
      max (j/(j+p)-g) 0   ≤   max (u/(u+pl)-g) 0 := by
  have hj0 := hl.trans hj
  have hp0 := hpl.trans_le hp
  have hpu0 := hp0.trans_le hpu
  have hu0 := hj0.trans hju
  constructor <;> apply max_le_max _ le_rfl <;> apply sub_le_sub_right
  · rw [div_le_div_iff₀ (by positivity : 0<l+pu) (by positivity : 0<j+p)]
    nlinarith [mul_le_mul_of_nonneg_left hpu hl,mul_le_mul_of_nonneg_right hj hpu0.le]
  · rw [div_le_div_iff₀ (by positivity : 0<j+p) (by positivity : 0<u+pl)]
    nlinarith [mul_le_mul_of_nonneg_left hp hu0,mul_le_mul_of_nonneg_right hju hpl.le]

/-- Conditional probability here is the joint mass divided by the owner's
subthreshold mass. Its denominator is paid by the same complete enclosure. -/
private theorem conditional_interval {joint owner lo hi ε : ℝ}
    (ha : lo  ≤  joint) (hb : joint  ≤  hi) (hj : 0  ≤  joint) (ho : owner  ≤  1)
    (hjowner : joint  ≤  owner) (howner : 1 - ε  ≤  owner) (hε : ε<1) :
    lo  ≤  joint/owner  ∧  joint/owner  ≤  min 1 (hi/(1 - ε)) := by
  have hpos : 0<owner := by linarith
  have he : 0<1 - ε := by linarith
  constructor
  · exact ha.trans ((le_div_iff₀ hpos).mpr (mul_le_of_le_one_right hj ho))
  · apply le_min ((div_le_one hpos).mpr hjowner)
    apply (div_le_div_iff₀ hpos he).mpr
    have hi0 : 0  ≤  hi := hj.trans hb
    nlinarith [mul_le_mul_of_nonneg_right hb he.le,
      mul_le_mul_of_nonneg_left howner hi0]

/-- Native A2 for one history. All charge, pool and owner envelopes concern
the original moving state; the lower and upper passage bounds concern the
same own-noise scalar comparisons. Their values are E as stated in A2,
not a supplied native probability. Constant query input is explicitly held. -/
theorem native_below_awareness_interval {Ω : Type*} [MeasurableSpace Ω]
    {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (i d : Fin N) (a : ℝ)
    (query : Fin N → ℝ)
    (acts_held : ∀ z t,(E.own.data.toPhysicalNoiseData.globalData z).input t=query)
    (good : Set Ω) (hm : MeasurableSet good) {ε : ℝ}
    (hgood : 1 - ε  ≤  E.ground.μ.real good)
    (jl ju pl pu owner : ℝ → ℝ)
    (jl0 : ∀ t  ∈  Icc 0 (H:ℝ),0  ≤  jl t)
    (pl0 : ∀ t  ∈  Icc 0 (H:ℝ),0<pl t)
    (bounds : ∀ z  ∈  good,∀ t  ∈  Icc 0 (H:ℝ),
      let G := E.own.data.toPhysicalNoiseData.globalData z
      jl t  ≤  G.J t i  ∧  G.J t i  ≤  ju t  ∧ 
      pl t  ≤  G.data.activity.σ+∑ j  ∈  Finset.univ.erase i,G.J t j  ∧ 
      G.data.activity.σ+∑ j  ∈  Finset.univ.erase i,G.J t j  ≤  pu t)
    (owner_bound : ∀ z  ∈  good,∀ t  ∈  Icc 0 (H:ℝ),
      mindActivity ((E.own.data.toPhysicalNoiseData.globalData z).state t) d  ≤  owner t)
    (subbar : ∀ t  ∈  Icc 0 (H:ℝ),owner t<a)
    (lo hi : ℝ → ℝ)
    (lo_eq : ∀ t,lo t=max (jl t/(jl t+pu t)-E.mind.activity.g) 0)
    (hi_eq : ∀ t,hi t=max (ju t/(ju t+pl t)-E.mind.activity.g) 0)
    (hlo : IntervalIntegrable lo volume 0 H) (hhi : IntervalIntegrable hi volume 0 H)
    (Flo Fhi : ℝ)
    (passage_lo : Flo  ≤  E.ground.μ.real {z | scalarHit a
      (actualScalarOUPath E.own.data.toPhysicalNoiseData H i lo hlo z)})
    (passage_hi : E.ground.μ.real {z | scalarHit a
      (actualScalarOUPath E.own.data.toPhysicalNoiseData H i hi hhi z)}  ≤  Fhi) :
    let hit := {z | ∃ t  ∈  Icc 0 (H:ℝ),a  ≤  
      mindActivity ((E.own.data.toPhysicalNoiseData.globalData z).state t) i}
    let below := {z | ∀ t  ∈  Icc 0 (H:ℝ),
      mindActivity ((E.own.data.toPhysicalNoiseData.globalData z).state t) d<a}
    let lower := max 0 (Flo-ε)
    let upper := min 1 (Fhi+ε)
    (∀ z t,(E.own.data.toPhysicalNoiseData.globalData z).input t=query)  ∧ 
    E.ground.μ.real hit  ∈  Icc lower upper  ∧ 
    E.ground.μ.real (hit∩below)  ∈  Icc lower upper  ∧ 
    1 - ε  ≤  E.ground.μ.real below  ∧ 
    (ε<1 → E.ground.μ.real (hit∩below)/E.ground.μ.real below  ∈  
      Icc lower (min 1 (upper/(1 - ε)))) := by
  intro hit below lower upper
  have := E.ground.probability
  let S := E.own.data.toPhysicalNoiseData
  let : IsProbabilityMeasure S.μ := by
    change IsProbabilityMeasure E.ground.μ
    exact E.ground.probability
  change Flo  ≤  S.μ.real {z | scalarHit a (actualScalarOUPath S H i lo hlo z)} at passage_lo
  change S.μ.real {z | scalarHit a (actualScalarOUPath S H i hi hhi z)}  ≤  Fhi at passage_hi
  have hfail : S.μ.real goodᶜ  ≤  ε := by
    change E.ground.μ.real goodᶜ  ≤  ε
    have hc := probReal_add_probReal_compl (μ := E.ground.μ) hm
    linarith
  have hen : ∀ z  ∈  good,∀ t : HorizonTime (H:ℝ),
      lo t  ≤  actualTarget S i z t  ∧  actualTarget S i z t  ≤  hi t := by
    intro z hz t
    let G := S.globalData z
    obtain ⟨hjl,hju,hpl,hpu⟩ := bounds z hz t t.property
    have hb := complete_share_box (g := E.mind.activity.g) (jl0 t t.property)
      (pl0 t t.property) hjl hju hpl hpu
    have hpool : pool G.data.activity.σ (G.J t)=
        G.J t i+(G.data.activity.σ+∑ j  ∈  Finset.univ.erase i,G.J t j) := by
      rw [pool,← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    rw [lo_eq,hi_eq]
    change max (jl t/(jl t+pu t)-E.mind.activity.g) 0  ≤ 
        max (G.J t i/pool G.data.activity.σ (G.J t)-E.mind.activity.g) 0 ∧
      max (G.J t i/pool G.data.activity.σ (G.J t)-E.mind.activity.g) 0  ≤ 
        max (ju t/(ju t+pl t)-E.mind.activity.g) 0
    rw [hpool]
    exact hb
  let low : Set Ω := {z | scalarHit a (actualScalarOUPath S H i lo hlo z)}
  let high : Set Ω := {z | scalarHit a (actualScalarOUPath S H i hi hhi z)}
  have hlow : good∩low ⊆ hit := by
    rintro z ⟨hz,t,ht⟩
    have hb := actualScalar_path_comparison S H i z hlo hhi t (fun s _ ↦ hen z hz s)
    exact ⟨t,t.property,ht.trans hb.1⟩
  have hhigh : good∩hit ⊆ high := by
    rintro z ⟨hz,t,ht,ha⟩
    exact ⟨⟨t,ht⟩,ha.trans (actualScalar_path_comparison S H i z hlo hhi ⟨t,ht⟩
      (fun s _ ↦ hen z hz s)).2⟩
  have hbelow : good ⊆ below := by
    intro z hz t ht
    exact (owner_bound z hz t ht).trans_lt (subbar t ht)
  have hjlow : good∩low ⊆ hit∩below := fun z hz ↦ ⟨hlow hz,hbelow hz.1⟩
  have hjhigh : good∩(hit∩below) ⊆ high := fun z hz ↦ hhigh ⟨hz.1,hz.2.1⟩
  have hp := criterion_probability_sandwich S.μ good low high hit hfail hlow hhigh
  have hj := criterion_probability_sandwich S.μ good low high (hit∩below) hfail hjlow hjhigh
  change Flo  ≤  S.μ.real low at passage_lo
  change S.μ.real high  ≤  Fhi at passage_hi
  change 1 - ε  ≤  S.μ.real good at hgood
  have hp' : S.μ.real hit  ∈  Icc lower upper :=
    ⟨max_le measureReal_nonneg (by linarith),le_min measureReal_le_one (by linarith)⟩
  have hj' : S.μ.real (hit∩below)  ∈  Icc lower upper :=
    ⟨max_le measureReal_nonneg (by linarith),le_min measureReal_le_one (by linarith)⟩
  have hbmass : 1 - ε  ≤  S.μ.real below := hgood.trans (measureReal_mono hbelow)
  exact ⟨acts_held,hp',hj',hbmass,fun hε ↦ conditional_interval hj'.1 hj'.2
    measureReal_nonneg measureReal_le_one (measureReal_mono inter_subset_right) hbmass hε⟩

/-- A3 uses interval subtraction for both native histories. The same
subtraction is valid for the joint event, and the charged conditional
intervals are subtracted separately; no Gaussian conditional law is used. -/
theorem native_history_awareness_contrast {Ω : Type*} [MeasurableSpace Ω]
    {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (E : Fin 2 → StateExperiment Ω N n T Λ J) (H : ℝ≥0) (i d : Fin N) (a : ℝ)
    (horizon : ∀ k,H ≤ (E k).horizon)
    (query : Fin N → ℝ)
    (acts_held : ∀ k z t,((E k).own.data.toPhysicalNoiseData.globalData z).input t=query)
    (good : Fin 2 → Set Ω) (hm : ∀ k,MeasurableSet (good k)) (ε : Fin 2 → ℝ)
    (hgood : ∀ k,1-ε k ≤ (E k).ground.μ.real (good k))
    (jl ju pl pu owner : Fin 2 → ℝ → ℝ)
    (jl0 : ∀ k,∀ t  ∈  Icc 0 (H:ℝ),0 ≤ jl k t)
    (pl0 : ∀ k,∀ t  ∈  Icc 0 (H:ℝ),0<pl k t)
    (bounds : ∀ k,∀ z  ∈  good k,∀ t  ∈  Icc 0 (H:ℝ),
      let G := (E k).own.data.toPhysicalNoiseData.globalData z
      jl k t ≤ G.J t i ∧ G.J t i ≤ ju k t ∧
      pl k t ≤ G.data.activity.σ+∑ j  ∈  Finset.univ.erase i,G.J t j ∧
      G.data.activity.σ+∑ j  ∈  Finset.univ.erase i,G.J t j ≤ pu k t)
    (owner_bound : ∀ k,∀ z  ∈  good k,∀ t  ∈  Icc 0 (H:ℝ),
      mindActivity (((E k).own.data.toPhysicalNoiseData.globalData z).state t) d ≤ owner k t)
    (subbar : ∀ k,∀ t  ∈  Icc 0 (H:ℝ),owner k t<a)
    (lo hi : Fin 2 → ℝ → ℝ)
    (lo_eq : ∀ k t,lo k t=max (jl k t/(jl k t+pu k t)-(E k).mind.activity.g) 0)
    (hi_eq : ∀ k t,hi k t=max (ju k t/(ju k t+pl k t)-(E k).mind.activity.g) 0)
    (hlo : ∀ k,IntervalIntegrable (lo k) volume 0 H)
    (hhi : ∀ k,IntervalIntegrable (hi k) volume 0 H)
    (Flo Fhi : Fin 2 → ℝ)
    (passage_lo : ∀ k,Flo k ≤ (E k).ground.μ.real {z | scalarHit a
      (actualScalarOUPath (E k).own.data.toPhysicalNoiseData H i (lo k) (hlo k) z)})
    (passage_hi : ∀ k,(E k).ground.μ.real {z | scalarHit a
      (actualScalarOUPath (E k).own.data.toPhysicalNoiseData H i (hi k) (hhi k) z)} ≤ Fhi k) :
    let hit := fun k ↦ {z | ∃ t  ∈  Icc 0 (H:ℝ),a ≤ 
      mindActivity (((E k).own.data.toPhysicalNoiseData.globalData z).state t) i}
    let below := fun k ↦ {z | ∀ t  ∈  Icc 0 (H:ℝ),
      mindActivity (((E k).own.data.toPhysicalNoiseData.globalData z).state t) d<a}
    let lower := fun k ↦ max 0 (Flo k-ε k)
    let upper := fun k ↦ min 1 (Fhi k+ε k)
    let probability := fun k ↦ (E k).ground.μ.real (hit k)
    let joint := fun k ↦ (E k).ground.μ.real (hit k∩below k)
    let conditional := fun k ↦ joint k/(E k).ground.μ.real (below k)
    (∀ k,∀ᵐ z ∂(E k).ground.μ,∀ t ≤ H,
      (((E k).own.data.toPhysicalNoiseData.globalData z).path t).val=
        (E k).bridge.globalState t z) ∧
    (∀ k,probability k ∈ Icc (lower k) (upper k) ∧
      joint k ∈ Icc (lower k) (upper k) ∧ 1-ε k ≤ (E k).ground.μ.real (below k)) ∧
    probability 1-probability 0 ∈ Icc (lower 1-upper 0) (upper 1-lower 0) ∧
    joint 1-joint 0 ∈ Icc (lower 1-upper 0) (upper 1-lower 0) ∧
    ((∀ k,ε k<1) → conditional 1-conditional 0 ∈ 
      Icc (lower 1-min 1 (upper 0/(1-ε 0))) (min 1 (upper 1/(1-ε 1))-lower 0)) ∧
    (∀ (margin : ℝ), 0 < margin → lower 0 - upper 1 ≥ margin →
      probability 0 - probability 1 ≥ margin) ∧
    (∀ (margin : ℝ), 0 < margin → lower 1 - upper 0 ≥ margin →
      probability 1 - probability 0 ≥ margin) := by
  intro hit below lower upper probability joint conditional
  refine ⟨?_,?_⟩
  · intro k
    filter_upwards [(E k).own_globalState] with z hz t ht
    exact hz t (ht.trans (horizon k))
  · have hp k := native_below_awareness_interval (E k) H i d a query (acts_held k)
      (good k) (hm k) (hgood k) (jl k) (ju k) (pl k) (pu k) (owner k)
      (jl0 k) (pl0 k) (bounds k) (owner_bound k) (subbar k)
      (lo k) (hi k) (lo_eq k) (hi_eq k) (hlo k) (hhi k)
      (Flo k) (Fhi k) (passage_lo k) (passage_hi k)
    have h0 := hp 0
    have h1 := hp 1
    refine ⟨fun k ↦ ⟨(hp k).2.1,(hp k).2.2.1,(hp k).2.2.2.1⟩,
      ⟨by linarith [h0.2.1.2,h1.2.1.1],by linarith [h1.2.1.2,h0.2.1.1]⟩,
      ⟨by linarith [h0.2.2.1.2,h1.2.2.1.1],by linarith [h1.2.2.1.2,h0.2.2.1.1]⟩,
      fun hε ↦ ?_,fun m _ hm ↦ ?_,fun m _ hm ↦ ?_⟩
    · have hc0 := h0.2.2.2.2 (hε 0)
      have hc1 := h1.2.2.2.2 (hε 1)
      exact ⟨by linarith [hc1.1,hc0.2],by linarith [hc1.2,hc0.1]⟩
    · linarith [h0.2.1.1,h1.2.1.2]
    · linarith [h1.2.1.1,h0.2.1.2]
end
end MindFormal
