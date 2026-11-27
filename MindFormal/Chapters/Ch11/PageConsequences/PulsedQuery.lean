import MindFormal.Chapters.Ch11.PageConsequences.PulsedWriting
import MindFormal.Example.PageReductions.QueryCertificate
set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.PageConsequences
noncomputable section
open Set MeasureTheory Page PageReductions
open scoped NNReal BigOperators

set_option maxHeartbeats 1600000 in
-- Full finite-coordinate dynamics require this elaboration budget.
/-- During a P3 query every native pulse remains live. Comparing to the
quiet matrix query pays its whole focus increment in the full normalized
pool; no next focus or silence is supplied. -/
theorem native_query_target {N : ℕ} (P : Flat.Parameters N)
    (z : MindState (Fin N) 1 Unit Unit) (p : Fin N) (q : Fin N → ℝ)
    (hq : ∀ i,q i=0 ∨ q i=1) (i : Fin N) :
    |normalizedTarget P.activity.σ P.activity.g
        (assembledInputs (canonicalPresenceData (Flat.mind P).drift)
          (fun j ↦ if j=p then P.activity.σ else 0) q z) i-
      normalizedTarget P.activity.σ P.activity.g
        (assembledInputs (canonicalPresenceData (Flat.mind P).drift)
          (fun j ↦ if j=p then P.activity.σ else 0) 0 z) i| ≤
      N*P.focus/P.activity.σ := by
  let A := assembledInputs (canonicalPresenceData (Flat.mind P).drift)
    (fun j ↦ if j=p then P.activity.σ else 0) q z
  let B := assembledInputs (canonicalPresenceData (Flat.mind P).drift)
    (fun j ↦ if j=p then P.activity.σ else 0) 0 z
  have diff (j) : |A j-B j| ≤ P.focus := by
    apply (abs_max_sub_max_le_abs _ _ 0).trans
    change |((if j=p then P.activity.σ else 0)+P.focus*q j+P.residue*mindTrace z j ()+
      (∑ k,mindRelation z j k*mindActivity z k))-
      ((if j=p then P.activity.σ else 0)+P.focus*0+P.residue*mindTrace z j ()+
      (∑ k,mindRelation z j k*mindActivity z k))| ≤ _
    have he : ((if j=p then P.activity.σ else 0)+P.focus*q j+P.residue*mindTrace z j ()+
        (∑ k,mindRelation z j k*mindActivity z k))-
        ((if j=p then P.activity.σ else 0)+P.focus*0+P.residue*mindTrace z j ()+
        (∑ k,mindRelation z j k*mindActivity z k))=P.focus*q j := by ring
    rw [he]
    rcases hq j with hj | hj
    · simpa only [hj,mul_zero,abs_zero] using P.focus_pos.le
    · simp only [hj,mul_one,abs_of_pos P.focus_pos,le_refl]
  have hs : (∑ j,|A j-B j|) ≤ N*P.focus := by
    simpa using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦ diff j)
  exact (normalizedTarget_lipschitz (g := P.activity.g) P.activity.σ_pos A B
    (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _) i).trans
      (by simpa only [one_div_mul_eq_div] using
        mul_le_mul_of_nonneg_left hs (one_div_nonneg.mpr P.activity.σ_pos.le))

set_option maxHeartbeats 1600000 in
-- Full finite-coordinate dynamics require this elaboration budget.
/-- Complete query movement with possible native focus. This uses the
imported quiet coefficient bound at the identical effective row drive;
the run, III, values and returned inputs themselves are never replaced. -/
theorem native_query_move {N : ℕ} (P : Flat.Parameters N) (hsat : P.saturated=false)
    (G : PhysicalGlobalData N 1 Unit Unit)
    (hd : G.data=canonicalPresenceData (Flat.mind P).drift)
    {a t U X K b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (caps : ∀ r ∈ Icc a t, ∀ i,mindActivity (G.state r) i ≤ X ∧ mindTrace (G.state r) i () ≤ X)
    (rows : ∀ r ∈ Icc a t, ∀ i j,|mindRelation (G.state r) i j| ≤ K)
    (input : ∀ r ∈ Ioc a t, ∀ i,G.input r i ≤ U)
    (noise : ∀ i j,|G.driver t.toNNReal (.inl (i,j))-G.driver a.toNNReal (.inl (i,j))| ≤ b)
    (i j : Fin N) :
    |mindRelation (G.state t) i j-mindRelation (G.state a) i j| ≤
      P.gain*(t-a)*Query.force P (U+P.focus) X K+b := by
  have bound (r) (hr : r ∈ Ioc a t) :
      |assembledDrift G.data (G.input r) (G.pulse r) (G.state r) (.inl (i,j))| ≤
        P.gain*Query.force P (U+P.focus) X K := by
    let u := fun k ↦ G.input r k+P.focus*G.pulse r k
    have hu (k) : 0 ≤ u k ∧ u k ≤ U+P.focus := by
      have hn : 0 ≤ G.input r k := G.input_nonneg r k
      have ht : G.input r k ≤ U := input r hr k
      rcases G.pulse_mem r k with hk | hk <;>
        dsimp [u] <;> rw [hk] <;> constructor <;>
        nlinarith [P.focus_pos]
    have hb := Query.quiet_drift P hsat (G.state r) u (G.realPath r).property
      (fun k ↦ (caps r ⟨hr.1.le,hr.2⟩ k).1)
      (fun k ↦ (caps r ⟨hr.1.le,hr.2⟩ k).2) (rows r ⟨hr.1.le,hr.2⟩) hu i j
    rw [hd]
    convert hb using 1
    congr 1
    change ((1-P.β)*(Flat.mind P).drift.presence (mindTrace (G.state r) j)*
      (G.input r i+P.focus*G.pulse r i-∑ l,mindRelation (G.state r) i l*mindActivity (G.state r)
        l)+
      P.β*mindActivity (G.state r) i*((Flat.mind P).drift.presence (mindTrace (G.state r) j)-
        mindRelation (G.state r) i j))*P.gain =
      ((1-P.β)*(Flat.mind P).drift.presence (mindTrace (G.state r) j)*
      ((G.input r i+P.focus*G.pulse r i)+P.focus*0-∑ l,mindRelation (G.state r) i l*mindActivity
        (G.state r) l)+
      P.β*mindActivity (G.state r) i*((Flat.mind P).drift.presence (mindTrace (G.state r) j)-
        mindRelation (G.state r) i j))*P.gain
    simp only [mul_zero,add_zero]
  have integral := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := t) (C := P.gain*Query.force P (U+P.focus) X K)
    (f := fun r ↦ assembledDrift G.data (G.input r) (G.pulse r) (G.state r) (.inl (i,j)))
    (by intro r hr; rw [uIoc_of_le hat] at hr; simpa only [Real.norm_eq_abs] using bound r hr)
  simp only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hat)] at integral
  change |G.state t (.inl (i,j))-G.state a (.inl (i,j))| ≤ _
  rw [physicalGlobal_increment G (.inl (i,j)) rfl ha hat]
  exact (abs_add_le _ _).trans (by nlinarith only [integral,noise i j])

set_option maxHeartbeats 1600000 in
-- Full finite-coordinate dynamics require this elaboration budget.
/-- P3's full pulsed training dose is transferred to its subsequent native
query. Focus is charged even during the query. This conservative extension
of T3 requires no quiet-read assumption; the separate quiet T3 bill remains
available when its own source conditions hold. Strict fixed-point margins
larger than the displayed error give actual awareness. -/
theorem pulsed_query {N : ℕ} (P : Flat.Parameters N)
    (hsat : P.saturated=false) (hres : P.residue=0)
    (G : PhysicalGlobalData N 1 Unit Unit)
    (hd : G.data=canonicalPresenceData (Flat.mind P).drift)
    (T h : ℝ≥0) (start : G.state 0=0)
    {C : Type*} [Fintype C] (cut : C → ℝ) (inputJump targetJump : C → Fin N → ℝ)
    (hc : ∀ k,0 ≤ cut k) (p : Fin N) (U X K bx bw M : ℝ)
    (hU : 0 ≤ U) (hK : 0 ≤ K) (hbx : 0 ≤ bx) (hbw : 0 ≤ bw) (hM : 0 ≤ M)
    (hX : 1-P.activity.g+2*bx ≤ X)
    (external : ∀ t ∈ Icc (0:ℝ) (T+h), ∀ i,G.input t i ≤ U)
    (signal : ∀ t ∈ Icc (0:ℝ) T, ∀ i,
      0 ≤ stepSignal cut inputJump t i ∧ stepSignal cut inputJump t i ≤ U+P.focus)
    (model : ∀ t ∈ Icc (0:ℝ) T, ∀ i,
      normalizedTarget P.activity.σ P.activity.g (stepSignal cut inputJump t) i=
        stepSignal cut targetJump t i)
    (calendar : ∀ᵐ t ∂volume,t ∈ Icc (0:ℝ) T →
      (fun i ↦ G.input t i+P.focus*G.pulse t i)=stepSignal cut inputJump t)
    (nx : ∀ t ∈ Icc (0:ℝ) (T+h), ∀ i,|G.driver t.toNNReal (.inr (.inl i))| ≤ bx)
    (nw : ∀ t ∈ Icc (0:ℝ) (T+h), ∀ i j,|G.driver t.toNNReal (.inl (i,j))| ≤ bw)
    (close : P.gain*((1-P.β)*X*(U+P.focus+N*K*X)+P.β*X*(X+K))*(T+h)+bw < K)
    (query : ∀ t ∈ Ioc (T:ℝ) (T+h),G.input t=fun i ↦ if i=p then P.activity.σ else 0) :
    let F := fun i j ↦ Flat.firstOrderMatrix P cut inputJump targetJump i j T
    let Δ := Flat.linkError P (U+P.focus) X K (jumpVariation cut targetJump T) bx bw T
    let DW := Δ+P.gain*h*Query.force P (P.activity.σ+P.focus) X K+2*bw
    let L := Query.rate N P.activity.σ M
    let EQ := X*Real.exp (-P.activity.ν*(1-L)*h)+
      ((N+1)*N*X*DW/P.activity.σ+N*P.focus/P.activity.σ+8*bx)/(1-L)
    (∀ i,∑ j,|F i j| ≤ M) → L < 1 →
    ∃ y,Query.field P.activity.σ P.activity.g F p y=y ∧
      (∀ i,|mindActivity (G.state (T+h)) i-y i| ≤ EQ) ∧
      ∀ i,P.awareness+EQ < y i → P.awareness < mindActivity (G.state (T+h)) i := by
  intro F Δ DW L EQ row hL
  have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
  have hh := le_add_of_nonneg_right h.coe_nonneg (a := (T:ℝ))
  have cap := flat_active_cap P hsat G hd (T+h) U X 0 K bx bw hU hbx hbw hK
    (by simpa [start,mindActivity,max_eq_right (by linarith [P.activity.g_lt_one] : 0 ≤
      1-P.activity.g)] using hX)
    (fun i ↦ by simpa [start,mindTrace] using hX0)
    (fun i j ↦ by simp [start,mindRelation])
    (by simpa only [NNReal.coe_add] using external)
    (by simpa only [NNReal.coe_add] using nx) (by simpa only [NNReal.coe_add] using nw)
    (by simpa only [zero_add,NNReal.coe_add] using close)
  have sub {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : t ∈ Icc (0:ℝ) (T+h) := ⟨ht.1,ht.2.trans hh⟩
  have f0 : 0 ≤ P.gain*((1-P.β)*X*(U+P.focus+N*K*X)+P.β*X*(X+K)) := by
    have he : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
    positivity [P.gain_pos.le,P.β_pos.le,P.focus_pos.le]
  have train := pulsed_write P hsat hres G hd T start cut inputJump targetJump hc U X K bx bw
    hU hK hbx hbw hX (fun t ht ↦ external t (sub ht)) signal model calendar
    (fun t ht ↦ nx t (sub ht)) (fun t ht ↦ nw t (sub ht))
    (by nlinarith [mul_nonneg f0 h.coe_nonneg])
  have nonnegF : ∀ i j,0 ≤ F i j := fun i j ↦
    (Flat.firstOrder_bounds P cut inputJump targetJump (t := T) (X := X) (U := U+P.focus)
      T.coe_nonneg (by linarith)
      signal model i j).1
  obtain ⟨y,hy,hyb,_,_⟩ := Query.fixed_point_margin P.activity.σ_pos P.activity.g_pos
    P.activity.g_lt_one hM F p nonnegF row hL
  have win {r : ℝ} (hr : r ∈ Icc (T:ℝ) (T+h)) : r ∈ Icc (0:ℝ) (T+h) :=
    ⟨T.coe_nonneg.trans hr.1,hr.2⟩
  have approx (r) (hr : r ∈ Icc (T:ℝ) (T+h)) (i j) :
      |mindRelation (G.state r) i j-F i j| ≤ DW := by
    have move := native_query_move P hsat G hd (U := P.activity.σ) (X := X) (K := K)
      (b := 2*bw) T.coe_nonneg hr.1
      (fun s hs ↦ (cap s (win ⟨hs.1,hs.2.trans hr.2⟩)).1)
      (fun s hs i j ↦ ((cap s (win ⟨hs.1,hs.2.trans hr.2⟩)).2 i j).le)
      (by
        intro s hs i
        rw [query s ⟨hs.1,hs.2.trans hr.2⟩]
        dsimp only
        split_ifs <;> linarith [P.activity.σ_pos])
      (by
        intro i j
        have tri := norm_sub_le (G.driver r.toNNReal (.inl (i,j))) (G.driver T (.inl (i,j)))
        simp only [Real.norm_eq_abs] at tri
        have na := nw T (sub ⟨T.coe_nonneg,le_rfl⟩) i j
        simp only [Real.toNNReal_coe] at na
        simp only [Real.toNNReal_coe]
        linarith [nw r (win hr) i j]) i j
    have fpos := Query.force_nonneg P (add_nonneg P.activity.σ_pos.le P.focus_pos.le) hX0 hK
    have time := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show r-T ≤ h by linarith [hr.2]) P.gain_pos.le) fpos
    exact (abs_sub_le _ (mindRelation (G.state T) i j) _).trans (by
      dsimp only [DW]
      linarith [train i j])
  have hDW : 0 ≤ DW := by
    exact (abs_nonneg _).trans (approx T ⟨le_rfl,hh⟩ p p)
  have d0 : 0 ≤ (N+1)*N*X*DW/P.activity.σ+N*P.focus/P.activity.σ := by
    positivity [P.activity.σ_pos,P.focus_pos]
  have bound := Query.query_enclosure G T.coe_nonneg h.coe_nonneg d0
    (show 0 ≤ L by dsimp [L,Query.rate]; positivity [P.activity.σ_pos]) hL (by positivity : 0 ≤
      2*bx) hX0 y
    (by
      intro i
      have hx := ((cap T (by simpa only [NNReal.coe_add] using sub ⟨T.coe_nonneg,le_rfl⟩)).1 i).1
      have hn : 0 ≤ mindActivity (G.state T) i := (G.realPath T).property.1 i
      exact abs_le.mpr ⟨by linarith [(hyb i).2],by linarith [(hyb i).1]⟩)
    (by
      intro r hr i
      have tri := norm_sub_le (G.driver r.toNNReal (.inr (.inl i))) (G.driver T (.inr (.inl i)))
      simp only [Real.norm_eq_abs] at tri
      have ni := nx T (sub ⟨T.coe_nonneg,le_rfl⟩) i
      simp only [Real.toNNReal_coe] at ni
      simpa only [Real.toNNReal_coe] using (show |G.driver r.toNNReal (.inr (.inl i))-G.driver T
        (.inr (.inl i))| ≤ 2*bx by
        linarith [nx r (win hr) i]))
    (by
      intro r hr i
      have caps := fun k ↦ ((cap r (by simpa only [NNReal.coe_add] using win ⟨hr.1.le,hr.2⟩)).1
        k).1
      have ce := Query.coefficient_error P hres (G.state r) F p (G.realPath r).property caps
        (approx r ⟨hr.1.le,hr.2⟩) i
      have fe := native_query_target P (G.state r) p (G.pulse r) (G.pulse_mem r) i
      have li := norm_le_pi_norm (Query.field P.activity.σ P.activity.g F p (mindActivity
        (G.state r))-y) i
      have ln := Query.field_lipschitz P.activity.σ_pos hM P.activity.g F p row (mindActivity
        (G.state r)) y
      rw [hy] at ln
      have lli : |Query.field P.activity.σ P.activity.g F p (mindActivity (G.state r)) i-y i| ≤
          L*‖fun j ↦ mindActivity (G.state r) j-y j‖ := by exact li.trans ln
      have tg : G.target i r=normalizedTarget P.activity.σ P.activity.g
          (assembledInputs (canonicalPresenceData (Flat.mind P).drift)
            (fun j ↦ if j=p then P.activity.σ else 0) (G.pulse r) (G.state r)) i := by
        unfold PhysicalGlobalData.target
        rw [hd,query r hr]
        rfl
      rw [tg]
      linarith [abs_sub_le
        (normalizedTarget P.activity.σ P.activity.g (assembledInputs (canonicalPresenceData
          (Flat.mind P).drift)
          (fun j ↦ if j=p then P.activity.σ else 0) (G.pulse r) (G.state r)) i)
        (normalizedTarget P.activity.σ P.activity.g (assembledInputs (canonicalPresenceData
          (Flat.mind P).drift)
          (fun j ↦ if j=p then P.activity.σ else 0) 0 (G.state r)) i)
        (Query.field P.activity.σ P.activity.g F p (mindActivity (G.state r)) i),
        abs_sub_le
          (normalizedTarget P.activity.σ P.activity.g (assembledInputs (canonicalPresenceData
            (Flat.mind P).drift)
            (fun j ↦ if j=p then P.activity.σ else 0) (G.pulse r) (G.state r)) i)
          (Query.field P.activity.σ P.activity.g F p (mindActivity (G.state r)) i) (y i)])
  have herr (i) : |mindActivity (G.state (T+h)) i-y i| ≤ EQ := by
    have hv : G.data.activity.ν=P.activity.ν := by rw [hd]; rfl
    simpa only [EQ,hv,show 4*(2*bx)=8*bx by ring] using bound h ⟨h.coe_nonneg,le_rfl⟩ i
  exact ⟨y,hy,herr,fun i hi ↦ by linarith [(abs_le.mp (herr i)).1]⟩

end
end MindFormal.PageConsequences
