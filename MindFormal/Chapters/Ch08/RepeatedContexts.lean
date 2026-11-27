import MindFormal.Chapters.Ch08.HubBank
import Mathlib
set_option linter.style.header false
set_option linter.style.whitespace false

/-! Repeated complete held-pattern phases. These are ordinary affine
maps on a value bank, not a second history or experiment interface. -/
namespace MindFormal
noncomputable section
open Set Filter
open scoped Topology BigOperators

/-- The homogeneous part of one positive-duration held identity phase. -/
def contextDamp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E) (α : ℝ) (x : E) : E := x-(α*inner ℝ F x/‖F‖^2) • F

/-- Exact energy loss, with the full phase coefficient. -/
theorem contextDamp_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F x : E) (α : ℝ) (hF : F≠0) :
    ‖contextDamp F α x‖^2=‖x‖^2-α*(2-α)*(inner ℝ F x)^2/‖F‖^2 := by
  have hn : ‖F‖≠0 := norm_ne_zero_iff.mpr hF
  rw [contextDamp,norm_sub_sq_real,real_inner_smul_right,real_inner_comm x F,
    norm_smul,Real.norm_eq_abs]
  rw [mul_pow,sq_abs]
  field_simp
  ring

/-- A phase is nonexpansive, and equality leaves the bank unchanged and
orthogonal to its own template. -/
theorem contextDamp_loss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F x : E) {α : ℝ} (hF : F≠0) (hα : 0<α) (hα2 : α<2) :
    ‖contextDamp F α x‖  ≤  ‖x‖ ∧
    (‖contextDamp F α x‖=‖x‖ ↔ inner ℝ F x=0) ∧
    (inner ℝ F x=0 → contextDamp F α x=x) := by
  have he := contextDamp_energy F x α hF
  have hc : 0<α*(2-α)/‖F‖^2 := by positivity
  have hloss : 0  ≤  α*(2-α)*(inner ℝ F x)^2/‖F‖^2 := by positivity
  have hn : ‖contextDamp F α x‖^2  ≤  ‖x‖^2 := by linarith only [he,hloss]
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn,?_,?f⟩
  · constructor
    · intro h
      rw [h] at he
      have : (inner ℝ F x)^2=0 := by
        have he' : (α*(2-α)/‖F‖^2)*(inner ℝ F x)^2=0 := by
          field_simp at he ⊢
          nlinarith only [he]
        exact (mul_eq_zero.mp he').resolve_left hc.ne'
      exact sq_eq_zero_iff.mp this
    · intro h
      simp [contextDamp,h]
  · intro h
    simp [contextDamp,h]

/-- The ordered finite product; every occurrence uses its own coefficient. -/
def contextCycle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (F : ι → E) (α : ι → ℝ) (order : List ι) (x : E) : E :=
  order.foldl (fun y i ↦ contextDamp (F i) (α i) y) x

/-- The only equality case for an entire cycle is orthogonality to every
visited template. This proves the common fixed-space rather than assuming it. -/
theorem contextCycle_loss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (F : ι → E) (α : ι → ℝ) (order : List ι)
    (hF : ∀ i  ∈  order,F i≠0) (hα : ∀ i  ∈  order,0<α i ∧ α i<2) (x : E) :
    ‖contextCycle F α order x‖  ≤  ‖x‖ ∧
    (‖contextCycle F α order x‖=‖x‖ ↔ ∀ i  ∈  order,inner ℝ (F i) x=0) := by
  induction order generalizing x with
  | nil => simp [contextCycle]
  | cons i rest ih =>
    have h0 := contextDamp_loss (F i) x (hF i (by simp))
      (hα i (by simp)).1 (hα i (by simp)).2
    have hr := ih (fun j hj ↦ hF j (by simp [hj]))
      (fun j hj ↦ hα j (by simp [hj])) (contextDamp (F i) (α i) x)
    change ‖contextCycle F α rest (contextDamp (F i) (α i) x)‖  ≤  ‖x‖ ∧ _
    refine ⟨hr.1.trans h0.1,?_⟩
    constructor
    · intro he
      have hfirst : ‖contextDamp (F i) (α i) x‖=‖x‖ := le_antisymm h0.1 (he ▸ hr.1)
      have ho := h0.2.1.mp hfirst
      have hsame := h0.2.2 ho
      have hrest : ∀ j  ∈  rest,inner ℝ (F j) x=0 := by
        have hh := (hr.2).mp (he.trans hfirst.symm)
        simpa only [hsame] using hh
      simpa only [List.mem_cons,forall_eq_or_imp] using And.intro ho hrest
    · intro ho
      have hi := ho i (by simp)
      have hsame := h0.2.2 hi
      change ‖contextCycle F α rest (contextDamp (F i) (α i) x)‖=‖x‖
      rw [hsame]
      exact (ih (fun j hj ↦ hF j (by simp [hj]))
        (fun j hj ↦ hα j (by simp [hj])) x).2.mpr (fun j hj ↦ ho j (by simp [hj]))

/-- Homogeneity needed to turn compact-sphere strict loss into a uniform rate. -/
theorem contextCycle_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (F : ι → E) (α : ι → ℝ) (order : List ι) (r : ℝ) (x : E) :
    contextCycle F α order (r • x)=r • contextCycle F α order x := by
  have hstep (i : ι) (y : E) : contextDamp (F i) (α i) (r • y)=
      r • contextDamp (F i) (α i) y := by
    simp only [contextDamp,inner_smul_right,smul_sub,smul_smul]
    congr 1
    congr 1
    ring
  induction order generalizing x with
  | nil => rfl
  | cons i rest ih =>
    simpa only [contextCycle,List.foldl_cons,hstep] using ih (contextDamp (F i) (α i) x)

/-- Every finite phase product is continuous. -/
theorem contextCycle_continuous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (F : ι → E) (α : ι → ℝ) (order : List ι) :
    Continuous (contextCycle F α order) := by
  induction order with
  | nil => exact continuous_id
  | cons i rest ih =>
    change Continuous ((contextCycle F α rest) ∘ contextDamp (F i) (α i))
    apply ih.comp
    unfold contextDamp
    fun_prop

/-- Compactness makes the strictly dissipative finite cycle uniformly
contractive when the visited templates span the bank. No rate is supplied. -/
theorem contextCycle_rate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*}
    (F : ι → E) (α : ι → ℝ) (order : List ι)
    (hF : ∀ i  ∈  order,F i≠0) (hα : ∀ i  ∈  order,0<α i ∧ α i<2)
    (spans : ∀ x : E,(∀ i  ∈  order,inner ℝ (F i) x=0) → x=0) :
    ∃ q : ℝ,0 ≤ q ∧ q<1 ∧ ∀ x : E,‖contextCycle F α order x‖ ≤ q*‖x‖ := by
  rcases subsingleton_or_nontrivial E with hs | hn
  · let := hs
    refine ⟨0,le_rfl,by norm_num,fun x ↦ ?_⟩
    simp [Subsingleton.elim (contextCycle F α order x) 0]
  · let := hn
    obtain ⟨u,hu⟩ := exists_norm_eq E (show (0:ℝ) ≤ 1 by norm_num)
    have hne : (Metric.sphere (0:E) 1).Nonempty := ⟨u,by simpa using hu⟩
    obtain ⟨v,hv,hmax⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn hne
      (contextCycle_continuous F α order).norm.continuousOn
    have hvnorm : ‖v‖=1 := by simpa using hv
    have hloss := contextCycle_loss F α order hF hα v
    have hstrict : ‖contextCycle F α order v‖<1 := by
      apply lt_of_le_of_ne (by simpa [hvnorm] using hloss.1)
      intro he
      have heq : ‖contextCycle F α order v‖=‖v‖ := he.trans hvnorm.symm
      have hv0 := spans v (hloss.2.mp heq)
      simp [hv0] at hvnorm
    refine ⟨‖contextCycle F α order v‖,norm_nonneg _,hstrict,fun x ↦ ?_⟩
    by_cases hx : x=0
    · have hzero := contextCycle_smul F α order 0 x
      have hz : contextCycle F α order 0=0 := by simpa only [zero_smul] using hzero
      simp only [hx,hz,norm_zero,mul_zero,le_refl]
    · have hnx : 0<‖x‖ := norm_pos_iff.mpr hx
      have hz : ‖(‖x‖⁻¹:ℝ) • x‖=1 := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hnx)]
        exact inv_mul_cancel₀ hnx.ne'
      have hm := hmax (by simpa using hz)
      change ‖contextCycle F α order ((‖x‖⁻¹:ℝ) • x)‖ ≤ ‖contextCycle F α order v‖ at hm
      rw [contextCycle_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hnx)] at hm
      have := mul_le_mul_of_nonneg_left hm hnx.le
      have hh : ‖contextCycle F α order x‖ ≤ ‖x‖*‖contextCycle F α order v‖ := by
        simpa only [← mul_assoc,mul_inv_cancel₀ hnx.ne',one_mul] using this
      simpa only [mul_comm] using hh

/-- The rate gives the finite geometric tail and its reference limit. -/
theorem contextCycle_geometric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (F : ι → E) (α : ι → ℝ) (order : List ι) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q<1)
    (bound : ∀ x : E,‖contextCycle F α order x‖ ≤ q*‖x‖) (x : E) :
    (∀ k : ℕ,‖(contextCycle F α order)^[k] x‖ ≤ q^k*‖x‖) ∧
      Tendsto (fun k : ℕ ↦ (contextCycle F α order)^[k] x) atTop (𝓝 0) := by
  have hb (k : ℕ) : ‖(contextCycle F α order)^[k] x‖ ≤ q^k*‖x‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      calc
        _  ≤  q*‖(contextCycle F α order)^[k] x‖ := bound _
        _  ≤  q*(q^k*‖x‖) := mul_le_mul_of_nonneg_left ih hq0
        _ = _ := by rw [pow_succ]; ring
  refine ⟨hb,?_⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hb
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖x‖)

/-- A held phase, with its actual positive duration and delivery. -/
def contextPhase {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E) (α tau K : ℝ) (x : E) : E :=
  x+((tau*K-inner ℝ F x)/‖F‖^2*α) • F

/-- Subtracting a calibrated bank gives exactly the homogeneous phase. -/
theorem contextPhase_center {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F star x : E) (α tau K : ℝ) (calibration : inner ℝ F star=tau*K) :
    contextPhase F α tau K x=star+contextDamp F α (x-star) := by
  simp only [contextPhase,contextDamp,inner_sub_right,calibration]
  have he : (tau*K-inner ℝ F x)/‖F‖^2*α= -(α*(inner ℝ F x-tau*K)/‖F‖^2) := by ring
  rw [he,neg_smul]
  abel

/-- Every finite calendar gives the explicit affine phase product about
its common calibration, without any reset between phases. -/
theorem contextPhase_product {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (F : ι → E) (α K : ι → ℝ) (tau : ℝ) (order : List ι) (star x : E)
    (calibration : ∀ i ∈ order,inner ℝ (F i) star=tau*K i) :
    order.foldl (fun y i ↦ contextPhase (F i) (α i) tau (K i) y) x=
      star+contextCycle F α order (x-star) := by
  induction order generalizing x with
  | nil => simp [contextCycle]
  | cons i rest ih =>
    rw [List.foldl_cons,ih (contextPhase (F i) (α i) tau (K i) x)
      (fun j hj ↦ calibration j (by simp [hj]))]
    rw [contextPhase_center (F i) star x (α i) tau (K i) (calibration i (by simp))]
    simp only [add_sub_cancel_left,contextCycle,List.foldl_cons]

/-- The source's separate hub/good template, with every good retained. -/
def hubTemplate {m : ℕ} (h p : ℝ) (i : Fin m) : EuclideanSpace ℝ (Option (Fin m)) :=
  WithLp.toLp 2 (fun j ↦ match j with | none => h | some k => if k=i then p else 0)

def hubSelected {m : ℕ} (h p tau jb : ℝ) (K : Fin m → ℝ) :
    EuclideanSpace ℝ (Option (Fin m)) :=
  WithLp.toLp 2 (fun j ↦ match j with
    | none => hubStar m p h tau jb K
    | some i => goodStar m p h tau jb K i)

def hubNull {m : ℕ} (h p : ℝ) (x : EuclideanSpace ℝ (Option (Fin m))) : ℝ :=
  p*x none-h*∑ i,x (some i)

theorem hubTemplate_inner {m : ℕ} (h p : ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Option (Fin m))) :
    inner ℝ (hubTemplate h p i) x=h*x none+p*x (some i) := by
  classical
  simp [PiLp.inner_apply,RCLike.inner_apply,hubTemplate,Fintype.sum_option,mul_comm]

theorem hubTemplate_nonzero {m : ℕ} {p : ℝ} (hp : 0<p) (h : ℝ) (i : Fin m) :
    hubTemplate h p i≠0 := by
  intro he
  have hh := congrArg (fun x : EuclideanSpace ℝ (Option (Fin m)) ↦ x (some i)) he
  exact hp.ne' (by simpa [hubTemplate] using hh)

/-- P2's bank and conserved contrast are solved algebraically; the
common fixed point is obtained from data rather than supplied. -/
theorem hubSelected_calibration {m : ℕ} {p h tau jb : ℝ}
    (hp : 0<p) (hh : 0<h) (K : Fin m → ℝ) :
    (∀ i,inner ℝ (hubTemplate h p i) (hubSelected h p tau jb K)=tau*K i) ∧
      hubNull h p (hubSelected h p tau jb K)=jb := by
  have hb := (hub_bank_unique hp hh K (hubStar m p h tau jb K)
    (goodStar m p h tau jb K)).mpr ⟨rfl,fun _ ↦ rfl⟩
  exact ⟨fun i ↦ by simpa only [hubTemplate_inner,hubSelected] using hb.1 i,hb.2⟩

/-- The history's null hyperplane is exactly the span of all templates. -/
theorem hub_span_of_null {m : ℕ} {p h : ℝ} (hp : 0<p)
    (x : EuclideanSpace ℝ (Option (Fin m))) (hx : hubNull h p x=0) :
    x ∈ Submodule.span ℝ (Set.range (hubTemplate h p : Fin m → _)) := by
  classical
  let S := Submodule.span ℝ (Set.range (hubTemplate h p : Fin m → _))
  have he : (∑ i : Fin m,(x (some i)/p) • hubTemplate h p i)=x := by
    ext j
    cases j with
    | none =>
      rw [WithLp.ofLp_sum]
      simp only [Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,hubTemplate]
      change (∑ i : Fin m,(x (some i)/p)*h)=x none
      rw [← Finset.sum_mul,← Finset.sum_div]
      dsimp [hubNull] at hx
      field_simp
      linarith only [hx]
    | some k => simp [WithLp.ofLp_sum,hubTemplate,Finset.sum_apply,hp.ne']
  rw [← he]
  exact Submodule.sum_mem S (fun i _ ↦ S.smul_mem _
    (Submodule.subset_span (Set.mem_range_self i)))

/-- The templates span their own finite-dimensional subspace, which is
all the coercivity needed by the cycle theorem. -/
theorem hub_span_orthogonal_zero {m : ℕ} (h p : ℝ)
    (x : Submodule.span ℝ (Set.range (hubTemplate h p : Fin m → _)))
    (hx : ∀ i,inner ℝ (hubTemplate h p i) x.val=0) : x=0 := by
  have hall : ∀ y ∈ Submodule.span ℝ (Set.range (hubTemplate h p : Fin m → _)),
      inner ℝ y x.val=0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i,rfl⟩ := hy; exact hx i
    | zero => simp
    | add y z _ _ hy hz => simp only [inner_add_left,hy,hz,add_zero]
    | smul r y _ hy => simp only [inner_smul_left,hy,mul_zero]
  apply Subtype.ext
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  simpa only [real_inner_self_eq_norm_sq] using hall x.val x.property

/-- The native positive phase duration determines a strict damping
coefficient even with an arbitrary finite calendar. -/
theorem context_dose_fraction {eta tau duration norm2 : ℝ}
    (he : 0<eta) (ht : 0<tau) (hd : 0<duration) (hn : 0<norm2) :
    0<1-Real.exp (-eta*norm2*duration/tau) ∧
      1-Real.exp (-eta*norm2*duration/tau)<1 := by
  have hex : Real.exp (-eta*norm2*duration/tau)<1 :=
    Real.exp_lt_one_iff.mpr (by
      have hpos : 0<eta*norm2*duration/tau := by positivity
      convert neg_neg_of_pos hpos using 1
      all_goals ring)
  constructor <;> linarith [Real.exp_pos (-eta*norm2*duration/tau)]

/-- Phase products centered at calibration commute with arbitrary repetition. -/
theorem contextPhase_iterate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (F : ι → E) (α K : ι → ℝ) (tau : ℝ) (order : List ι) (star x : E)
    (calibration : ∀ i ∈ order,inner ℝ (F i) star=tau*K i) (k : ℕ) :
    (fun y ↦ order.foldl (fun z i ↦ contextPhase (F i) (α i) tau (K i) z) y)^[k] x=
      star+(contextCycle F α order)^[k] (x-star) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,contextPhase_product F α K tau order star
      (star+(contextCycle F α order)^[k] (x-star)) calibration]
    simp only [add_sub_cancel_left,Function.iterate_succ_apply']

/-- Restricting a template product to its span uses the same maps. -/
theorem contextCycle_submodule {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (S : Submodule ℝ E) (F : ι → S) (α : ι → ℝ) (order : List ι) (x : S) :
    (contextCycle F α order x).val=contextCycle (fun i ↦ (F i).val) α order x.val := by
  induction order generalizing x with
  | nil => rfl
  | cons i rest ih =>
    change (contextCycle F α rest (contextDamp (F i) (α i) x)).val=_
    rw [ih]
    rfl

/-- The history-selected null contrast places the whole error in the
span on which the repeated calendar contracts. -/
theorem hub_error_in_span {m : ℕ} {p h tau : ℝ} (hp : 0<p) (hh : 0<h)
    (K : Fin m → ℝ) (x : EuclideanSpace ℝ (Option (Fin m))) :
    x-hubSelected h p tau (hubNull h p x) K ∈
      Submodule.span ℝ (Set.range (hubTemplate h p : Fin m → _)) := by
  apply hub_span_of_null hp
  have hc := (hubSelected_calibration (tau := tau) (jb := hubNull h p x) hp hh K).2
  simp only [hubNull,PiLp.sub_apply,Finset.sum_sub_distrib] at hc ⊢
  linarith only [hc]

/-- P2/H7: every positive-duration calendar visiting all templates has
its data-selected common fixed bank and a derived geometric convergence
rate. The entering null contrast selects which calibrated bank is reached. -/
theorem hub_repeated_contexts {m : ℕ} {p h eta tau : ℝ}
    (hp : 0<p) (hh : 0<h) (he : 0<eta) (ht : 0<tau)
    (duration : Fin m → ℝ) (hd : ∀ i,0<duration i)
    (order : List (Fin m)) (covers : ∀ i,i ∈ order)
    (K : Fin m → ℝ) (x : EuclideanSpace ℝ (Option (Fin m))) :
    let F := hubTemplate h p
    let α := fun i ↦ 1-Real.exp (-eta*‖F i‖^2*duration i/tau)
    let star := hubSelected h p tau (hubNull h p x) K
    let cycle := fun y ↦ order.foldl (fun z i ↦ contextPhase (F i) (α i) tau (K i) z) y
    (∀ i,inner ℝ (F i) star=tau*K i) ∧ hubNull h p star=hubNull h p x ∧
      (∃ q : ℝ,0 ≤ q ∧ q<1 ∧
        (∀ k : ℕ,‖cycle^[k] x-star‖ ≤ q^k*‖x-star‖) ∧
        Tendsto (fun k : ℕ ↦ cycle^[k] x) atTop (𝓝 star)) := by
  classical
  dsimp only
  let F := hubTemplate h p (m := m)
  let α := fun i ↦ 1-Real.exp (-eta*‖F i‖^2*duration i/tau)
  let S := Submodule.span ℝ (Set.range F)
  let FS : Fin m → S := fun i ↦ ⟨F i,Submodule.subset_span (Set.mem_range_self i)⟩
  let star := hubSelected h p tau (hubNull h p x) K
  let e : S := ⟨x-star,hub_error_in_span hp hh K x⟩
  have hc := hubSelected_calibration (tau := tau) (jb := hubNull h p x) hp hh K
  refine ⟨hc.1,hc.2,?_⟩
  have ha i : 0<α i ∧ α i<2 := by
    have hnorm : 0<‖F i‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (hubTemplate_nonzero hp h i))
    have hg := context_dose_fraction he ht (hd i) hnorm
    exact ⟨hg.1,lt_trans hg.2 (by norm_num)⟩
  have hfs i : FS i≠0 := by
    intro hz
    exact hubTemplate_nonzero hp h i (congrArg Subtype.val hz)
  have hsp : ∀ y : S,(∀ i ∈ order,inner ℝ (FS i) y=0) → y=0 := by
    intro y hy
    exact hub_span_orthogonal_zero h p y (fun i ↦ hy i (covers i))
  obtain ⟨q,hq0,hq1,hq⟩ := contextCycle_rate FS α order
    (fun i _ ↦ hfs i) (fun i _ ↦ ha i) hsp
  have hgeom := contextCycle_geometric FS α order hq0 hq1 hq e
  have hcoe (k : ℕ) : ((contextCycle FS α order)^[k] e).val=
      (contextCycle F α order)^[k] (x-star) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',contextCycle_submodule,ih,Function.iterate_succ_apply']
  refine ⟨q,hq0,hq1,?_,?_⟩
  · intro k
    rw [contextPhase_iterate F α K tau order star x (fun i _ ↦ hc.1 i) k]
    rw [add_sub_cancel_left,← hcoe]
    exact hgeom.1 k
  · have hz := continuous_subtype_val.continuousAt.tendsto.comp hgeom.2
    have hz' : Tendsto (fun k : ℕ ↦ (contextCycle F α order)^[k] (x-star))
        atTop (𝓝 0) := by
      change Tendsto (fun k : ℕ ↦ ((contextCycle FS α order)^[k] e).val) atTop (𝓝 0) at hz
      simpa only [hcoe] using hz
    have hs := hz'.const_add star
    simp only [add_zero] at hs
    convert hs using 1
    funext k
    exact contextPhase_iterate F α K tau order star x (fun i _ ↦ hc.1 i) k

/-- Every template increment preserves the entering null contrast. -/
theorem hub_phase_null {m : ℕ} (h p tau K α : ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Option (Fin m))) :
    hubNull h p (contextPhase (hubTemplate h p i) α tau K x)=hubNull h p x := by
  classical
  simp only [hubNull,contextPhase,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  simp [hubTemplate,Finset.sum_add_distrib]
  ring

/-- Finite acquisition from zero cannot create an entering null bank. -/
theorem hub_acquired_null {m : ℕ} (h p tau : ℝ) (α K : Fin m → ℝ)
    (history : List (Fin m)) :
    hubNull h p (history.foldl
      (fun x i ↦ contextPhase (hubTemplate h p i) (α i) tau (K i) x) 0)=0 := by
  have hall (history : List (Fin m)) (x : EuclideanSpace ℝ (Option (Fin m))) :
      hubNull h p (history.foldl
        (fun z i ↦ contextPhase (hubTemplate h p i) (α i) tau (K i) z) x)=hubNull h p x := by
    induction history generalizing x with
    | nil => rfl
    | cons i rest ih =>
      rw [List.foldl_cons,ih,hub_phase_null]
  rw [hall]
  simp [hubNull]

/-- In omission, the selected calibrated bank is exactly the entering
null component; if the bank was acquired from zero it is zero. -/
theorem hub_omission_selected {m : ℕ} (p h tau : ℝ) :
    hubSelected (m := m) h p tau 0 (fun _ ↦ 0)=0 := by
  ext j
  cases j <;> simp [hubSelected,hubStar,goodStar]


/-- Repeated omission erases every bank acquired from zero on these
contexts, for arbitrary finite acquisition and positive omission durations. -/
theorem hub_omission_erasure {m : ℕ} {p h eta tau : ℝ}
    (hp : 0<p) (hh : 0<h) (he : 0<eta) (ht : 0<tau)
    (duration : Fin m → ℝ) (hd : ∀ i,0<duration i)
    (order : List (Fin m)) (covers : ∀ i,i ∈ order)
    (acquisition : List (Fin m)) (acquireFraction delivery : Fin m → ℝ) :
    let F := hubTemplate h p
    let α := fun i ↦ 1-Real.exp (-eta*‖F i‖^2*duration i/tau)
    let acquired := acquisition.foldl
      (fun z i ↦ contextPhase (F i) (acquireFraction i) tau (delivery i) z) 0
    let cycle := fun y ↦ order.foldl (fun z i ↦ contextPhase (F i) (α i) tau 0 z) y
    (∃ q : ℝ,0 ≤ q ∧ q<1 ∧ ∀ k : ℕ,‖cycle^[k] acquired‖ ≤ q^k*‖acquired‖) ∧
      Tendsto (fun k : ℕ ↦ cycle^[k] acquired) atTop (𝓝 0) := by
  dsimp only
  let acquired := acquisition.foldl
    (fun z i ↦ contextPhase (hubTemplate h p i) (acquireFraction i) tau (delivery i) z) 0
  have hn : hubNull h p acquired=0 := hub_acquired_null h p tau acquireFraction delivery acquisition
  obtain ⟨q,hq0,hq1,hb,hl⟩ := (hub_repeated_contexts hp hh he ht duration hd order covers
    (fun _ ↦ 0) acquired).2.2
  simp only [hn,hub_omission_selected,sub_zero] at hb hl
  exact ⟨⟨q,hq0,hq1,hb⟩,hl⟩

/-- An entering bank invisible to every omission template is fixed by
all its phases. Such null contrasts are not erased by repetition. -/
theorem omission_null_survives {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (F : ι → E) (α : ι → ℝ) (tau : ℝ) (order : List ι) (x : E)
    (null : ∀ i ∈ order,inner ℝ (F i) x=0) :
    ∀ k : ℕ,(fun y ↦ order.foldl (fun z i ↦ contextPhase (F i) (α i) tau 0 z) y)^[k] x=x := by
  have hfixed (order : List ι) (null : ∀ i ∈ order,inner ℝ (F i) x=0) :
      order.foldl (fun z i ↦ contextPhase (F i) (α i) tau 0 z) x=x := by
    induction order with
    | nil => rfl
    | cons i rest ih =>
      have hp : contextPhase (F i) (α i) tau 0 x=x := by
        simp [contextPhase,null i (by simp)]
      simpa only [List.foldl_cons,hp] using ih (fun j hj ↦ null j (by simp [hj]))
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,hfixed order null]


end
end MindFormal
