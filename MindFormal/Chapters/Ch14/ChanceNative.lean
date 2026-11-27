import MindFormal.Run.PendingComparison
import MindFormal.Equations.FiniteRaceTransfer
import MindFormal.Run.SupportRecords
import MindFormal.Run.ComparisonRace
import MindFormal.Tools.SequentialEvents
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.ChanceCycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- PC1.7 on the full moving mind: the complete-pool convolution,
full vector writers and original own-noise bill imply the native first choice.
Only the independently computed reference has held coefficients. -/
theorem complete_moving_race
    (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0)
    (hH : H ≤ E.horizon)
    (stream : Set Ω)
    (hstream : MeasurableSet stream)
    (failure : ℝ)
    (hmass : 1-failure ≤ E.ground.μ.real stream)
    (X Xr rw rv KW Kv bx bW bv lam : ℝ)
    (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : ∀ c, 0 < allowance c)
    (hax : ∀ i, allowance (.inr (.inl i)) ≤ bx)
    (haW : ∀ i j, allowance (.inl (i,j)) ≤ bW)
    (hav : ∀ i b a, allowance (.inr (.inr (.inl (i,b,a)))) ≤ bv)
    (htrace : X ≤ Xr)
    (htrace0 : ∀ ω ∈ stream, ∀ i l, mindTrace (E.start.state ω).val i l ≤ Xr)
    (hrate : ∀ l, E.mind.drift.rate l ≤ lam)
    (hKW : 0 ≤ KW)
    (hKv : 0 ≤ Kv)
    (relation : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ s,
      InCorridorBox (E.start.state ω).val X Xr rw rv s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t) q s (.inl (i,j))| ≤ KW)
    (value : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ s,
      InCorridorBox (E.start.state ω).val X Xr rw rv s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t) q s
        (.inr (.inr (.inl (i,b,a))))| ≤ Kv)
    (amplitude : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ s,
      PhysicalMindState s → InCorridorBox (E.start.state ω).val X Xr rw rv s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, (E.mind.amplitude (s,(E.supportHistory ω).input t,q) c j)^2 ≤ loading c^2)
    (hcloseW : KW*H+bW < rw)
    (hclosev : Kv*H+bv < rv)
    (hclosex : ∀ ω ∈ stream, ∀ i,
      max (mindActivity (E.start.state ω).val i) (1-E.mind.drift.activity.g)+2*bx ≤ X)
    (start startError : Fin N → ℝ)
    (initial : ∀ ω ∈ stream, ∀ i,
      |mindActivity (E.start.state ω).val i-start i| ≤ startError i)
    (Z d : ℝ → Fin N → ℝ)
    (hZ : ∀ t ∈ Icc (0:ℝ) H, ∀ i, 0 ≤ Z t i)
    (reference_integrable : ∀ i, IntervalIntegrable
      (fun t ↦ normalizedTarget E.mind.activity.σ E.mind.activity.g (Z t) i) volume 0 H)
    (error_integrable : ∀ i, IntervalIntegrable
      (fun t ↦ comparisonTargetError E.mind.activity.σ (Z t) (d t) i) volume 0 H)
    (support : ∀ ω ∈ stream, ∀ t ∈ Icc (0:ℝ) H,
      ∀ s, InCorridorBox (E.start.state ω).val X Xr rw rv s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1}:Set ℝ)) → ∀ i,
        |assembledInputs E.mind.drift ((E.supportHistory ω).input t) q s i-Z t i| ≤ d t i)
    (vstart valueError : Fin N → Fin n → T → ℝ)
    (initial_value : ∀ ω ∈ stream, ∀ i b a,
      |mindValue (E.start.state ω).val i b a-vstart i b a| ≤ valueError i b a)
    (Lx : Fin N → ℝ)
    (Lv : Fin N → Fin n → T → ℝ)
    (hLx : ∀ i, 0 ≤ Lx i)
    (hLv : ∀ i b a, 0 ≤ Lv i b a)
    (score : ℝ → Fin N → ℝ)
    (read : ∀ ω ∈ stream, ∀ t ∈ Icc (0:ℝ) H,
      ∀ s : PhysicalState N n T Λ, InCorridorBox (E.start.state ω).val X Xr rw rv s.val → ∀ i,
      |E.mind.reads.output (physicalReadState i s)-score t i| ≤
        Lx i*|mindActivity s.val i-pendingReference E start Z i t|+
          ∑ b, ∑ a, Lv i b a*|mindValue s.val i b a-vstart i b a|)
    (error : ℝ) (error_nonneg : 0 ≤ error)
    (target need : Fin N → ℝ)
    (requirement : ∀ i, error < need i)
    (held_score : ∀ t ∈ Icc (0:ℝ) H, ∀ i,
      score t i=referenceActivity E.mind.activity.ν (target i) 0 t+E.mind.reads.actionBar-need i)
    (computed_bill : ∀ t ∈ Icc (0:ℝ) H, ∀ i,
      pendingScoreBill E startError Z d allowance valueError Kv Lx Lv i t ≤ error)
    (w : Fin N) (output : E.mind.reads.outputs w=true)
    (deadline : need w+error < referenceActivity E.mind.activity.ν (target w) 0 H)
    (pairs : ∀ j, j ≠ w → E.mind.reads.outputs j=true → 0 < target j →
      (need w+error)*target j<(need j-error)*target w) :
    1-min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
      2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) ≤ E.ground.μ.real
      {ω | ∃ t ∈ Icc (0:ℝ) H, E.supportRecord H false 0 ω=(t,Sum.inl w)} := by
  obtain ⟨good,_,_,mass,comparison⟩ := pending_score_transfer E H hH (fun _ ↦ H) (fun _ ↦ le_rfl) stream hstream failure hmass X Xr rw rv KW Kv bx bW bv lam allowance loading ha hax haW hav htrace htrace0 hrate hKW hKv relation value amplitude hcloseW hclosev hclosex start startError initial Z d hZ reference_integrable error_integrable support vstart valueError initial_value Lx Lv hLx hLv score read
  let : IsProbabilityMeasure E.ground.μ := E.ground.probability
  apply mass.trans (measureReal_mono (fun ω hω ↦ ?_))
  let S := ((E.supportHistory ω).native H false).search 0
  have released : ((E.supportHistory ω).native H false).release 0=0 :=
    NativeSchedule.initial_release _
  have bound (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) (i : Fin N) :
      |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i-
        (referenceActivity E.mind.activity.ν (target i) 0 t+E.mind.reads.actionBar-need i)| ≤ error := by
    rw [← held_score t ht i]
    exact ((comparison ω hω).2 t ht i).trans (computed_bill t ht i)
  obtain ⟨t,ht,hit⟩ := native_finite_inner E.mind.reads.outputs E.mind.reads.actionBar
    E.mind.activity.ν H error target need _ (S.reindex rfl rfl released)
    E.mind.activity.ν_pos H.coe_nonneg error_nonneg requirement bound w output deadline.le pairs
  exact ⟨t,ht,(E.support_record_event_iff H false 0 ω t w).mpr
    ((S.reindex_event rfl rfl released).symm.trans hit)⟩

/-- Three PC1.7 races have their own original bills and one union-bound
joint cycle. Native histories may be dependent. Each bill below one half
also gives the corresponding population majority without asserting equality
to the held reference or an empirical finite-sample majority. -/
theorem complete_cycle
    (E : (q : Fin 3) → StateExperiment Ω N n T Λ J)
    (H : (q : Fin 3) → ℝ≥0)
    (hH : (q : Fin 3) → (H q) ≤ (E q).horizon)
    (stream : (q : Fin 3) → Set Ω)
    (hstream : (q : Fin 3) → MeasurableSet (stream q))
    (failure : (q : Fin 3) → ℝ)
    (hmass : (q : Fin 3) → 1-(failure q) ≤ (E q).ground.μ.real (stream q))
    (X Xr rw rv KW Kv bx bW bv lam : (q : Fin 3) → ℝ)
    (allowance loading : (q : Fin 3) → CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : (q : Fin 3) → ∀ c, 0 < (allowance q) c)
    (hax : (q : Fin 3) → ∀ i, (allowance q) (.inr (.inl i)) ≤ (bx q))
    (haW : (q : Fin 3) → ∀ i j, (allowance q) (.inl (i,j)) ≤ (bW q))
    (hav : (q : Fin 3) → ∀ i b a, (allowance q) (.inr (.inr (.inl (i,b,a)))) ≤ (bv q))
    (htrace : (q : Fin 3) → (X q) ≤ (Xr q))
    (htrace0 : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ i l, mindTrace ((E q).start.state ω).val i l ≤ (Xr q))
    (hrate : (q : Fin 3) → ∀ l, (E q).mind.drift.rate l ≤ (lam q))
    (hKW : (q : Fin 3) → 0 ≤ (KW q))
    (hKv : (q : Fin 3) → 0 ≤ (Kv q))
    (relation : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ t ∈ Icc (0 : ℝ) (H q), ∀ s,
      InCorridorBox ((E q).start.state ω).val (X q) (Xr q) (rw q) (rv q) s → ∀ mode : Fin N → ℝ,
      (∀ i, mode i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift (E q).mind.drift (((E q).supportHistory ω).input t) mode s (.inl (i,j))| ≤ (KW q))
    (value : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ t ∈ Icc (0 : ℝ) (H q), ∀ s,
      InCorridorBox ((E q).start.state ω).val (X q) (Xr q) (rw q) (rv q) s → ∀ mode : Fin N → ℝ,
      (∀ i, mode i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift (E q).mind.drift (((E q).supportHistory ω).input t) mode s
        (.inr (.inr (.inl (i,b,a))))| ≤ (Kv q))
    (amplitude : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ t ∈ Icc (0 : ℝ) (H q), ∀ s,
      PhysicalMindState s → InCorridorBox ((E q).start.state ω).val (X q) (Xr q) (rw q) (rv q) s →
      ∀ mode : Fin N → ℝ, (∀ i, mode i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, ((E q).mind.amplitude (s,((E q).supportHistory ω).input t,mode) c j)^2 ≤ (loading q) c^2)
    (hcloseW : (q : Fin 3) → (KW q)*(H q)+(bW q) < (rw q))
    (hclosev : (q : Fin 3) → (Kv q)*(H q)+(bv q) < (rv q))
    (hclosex : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ i,
      max (mindActivity ((E q).start.state ω).val i) (1-(E q).mind.drift.activity.g)+2*(bx q) ≤ (X q))
    (start startError : (q : Fin 3) → Fin N → ℝ)
    (initial : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ i,
      |mindActivity ((E q).start.state ω).val i-(start q) i| ≤ (startError q) i)
    (Z d : (q : Fin 3) → ℝ → Fin N → ℝ)
    (hZ : (q : Fin 3) → ∀ t ∈ Icc (0:ℝ) (H q), ∀ i, 0 ≤ (Z q) t i)
    (reference_integrable : (q : Fin 3) → ∀ i, IntervalIntegrable
      (fun t ↦ normalizedTarget (E q).mind.activity.σ (E q).mind.activity.g ((Z q) t) i) volume 0 (H q))
    (error_integrable : (q : Fin 3) → ∀ i, IntervalIntegrable
      (fun t ↦ comparisonTargetError (E q).mind.activity.σ ((Z q) t) ((d q) t) i) volume 0 (H q))
    (support : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ t ∈ Icc (0:ℝ) (H q),
      ∀ s, InCorridorBox ((E q).start.state ω).val (X q) (Xr q) (rw q) (rv q) s →
      ∀ mode : Fin N → ℝ, (∀ i, mode i ∈ ({0,1}:Set ℝ)) → ∀ i,
        |assembledInputs (E q).mind.drift (((E q).supportHistory ω).input t) mode s i-(Z q) t i| ≤ (d q) t i)
    (vstart valueError : (q : Fin 3) → Fin N → Fin n → T → ℝ)
    (initial_value : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ i b a,
      |mindValue ((E q).start.state ω).val i b a-(vstart q) i b a| ≤ (valueError q) i b a)
    (Lx : (q : Fin 3) → Fin N → ℝ)
    (Lv : (q : Fin 3) → Fin N → Fin n → T → ℝ)
    (hLx : (q : Fin 3) → ∀ i, 0 ≤ (Lx q) i)
    (hLv : (q : Fin 3) → ∀ i b a, 0 ≤ (Lv q) i b a)
    (score : (q : Fin 3) → ℝ → Fin N → ℝ)
    (read : (q : Fin 3) → ∀ ω ∈ (stream q), ∀ t ∈ Icc (0:ℝ) (H q),
      ∀ s : PhysicalState N n T Λ, InCorridorBox ((E q).start.state ω).val (X q) (Xr q) (rw q) (rv q) s.val → ∀ i,
      |(E q).mind.reads.output (physicalReadState i s)-(score q) t i| ≤
        (Lx q) i*|mindActivity s.val i-pendingReference (E q) (start q) (Z q) i t|+
          ∑ b, ∑ a, (Lv q) i b a*|mindValue s.val i b a-(vstart q) i b a|)
    (error : (q : Fin 3) → ℝ)
    (error_nonneg : (q : Fin 3) → 0 ≤ (error q))
    (target need : (q : Fin 3) → Fin N → ℝ)
    (requirement : (q : Fin 3) → ∀ i, (error q) < (need q) i)
    (held_score : (q : Fin 3) → ∀ t ∈ Icc (0:ℝ) (H q), ∀ i,
      (score q) t i=referenceActivity (E q).mind.activity.ν ((target q) i) 0 t+(E q).mind.reads.actionBar-(need q) i)
    (computed_bill : (q : Fin 3) → ∀ t ∈ Icc (0:ℝ) (H q), ∀ i,
      pendingScoreBill (E q) (startError q) (Z q) (d q) (allowance q) (valueError q) (Kv q) (Lx q) (Lv q) i t ≤ (error q))
    (w : (q : Fin 3) → Fin N)
    (output : (q : Fin 3) → (E q).mind.reads.outputs (w q)=true)
    (deadline : (q : Fin 3) → (need q) (w q)+(error q) < referenceActivity (E q).mind.activity.ν ((target q) (w q)) 0 (H q))
    (pairs : (q : Fin 3) → ∀ j, j ≠ (w q) → (E q).mind.reads.outputs j=true → 0 < (target q) j →
      ((need q) (w q)+(error q))*(target q) j<((need q) j-(error q))*(target q) (w q))
    (sameGround : ∀ q, (E q).ground.μ=(E 0).ground.μ) :
    (∀ q, 1-min 1 ((failure q)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading q) c ≠ 0), 2*Real.exp (-((allowance q) c^2/(2*(loading q) c^2*(H q))))) ≤ (E q).ground.μ.real {ω | ∃ t ∈ Icc (0:ℝ) (H q), (E q).supportRecord (H q) false 0 ω=(t,Sum.inl (w q))}) ∧
    (1-∑ q, min 1 ((failure q)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading q) c ≠ 0), 2*Real.exp (-((allowance q) c^2/(2*(loading q) c^2*(H q))))) ≤ (E 0).ground.μ.real
      {ω | ∀ q, ∃ t ∈ Icc (0:ℝ) (H q),
        (E q).supportRecord (H q) false 0 ω=(t,Sum.inl (w q))}) ∧
    (∀ q, min 1 ((failure q)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading q) c ≠ 0), 2*Real.exp (-((allowance q) c^2/(2*(loading q) c^2*(H q))))) < 1/2 → 1/2 < (E q).ground.μ.real {ω | ∃ t ∈ Icc (0:ℝ) (H q), (E q).supportRecord (H q) false 0 ω=(t,Sum.inl (w q))}) := by
  have individual (q : Fin 3) := complete_moving_race (E q) (H q) (hH q) (stream q) (hstream q) (failure q) (hmass q) (X q) (Xr q) (rw q) (rv q) (KW q) (Kv q) (bx q) (bW q) (bv q) (lam q) (allowance q) (loading q) (ha q) (hax q) (haW q) (hav q) (htrace q) (htrace0 q) (hrate q) (hKW q) (hKv q) (relation q) (value q) (amplitude q) (hcloseW q) (hclosev q) (hclosex q) (start q) (startError q) (initial q) (Z q) (d q) (hZ q) (reference_integrable q) (error_integrable q) (support q) (vstart q) (valueError q) (initial_value q) (Lx q) (Lv q) (hLx q) (hLv q) (score q) (read q) (error q) (error_nonneg q) (target q) (need q) (requirement q) (held_score q) (computed_bill q) (w q) (output q) (deadline q) (pairs q)
  let event : Fin 3 → Set Ω := fun q ↦ {ω | ∃ t ∈ Icc (0:ℝ) (H q), (E q).supportRecord (H q) false 0 ω=(t,Sum.inl (w q))}
  let ε : Fin 3 → ℝ := fun q ↦ min 1 ((failure q)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading q) c ≠ 0), 2*Real.exp (-((allowance q) c^2/(2*(loading q) c^2*(H q)))))
  let : IsProbabilityMeasure (E 0).ground.μ := (E 0).ground.probability
  have hm (q : Fin 3) : MeasurableSet (event q) :=
    OutputComparison.window_measurable (E := E q) (H := H q) 0 (w q) 0 (H q)
  have hc (q : Fin 3) : (E 0).ground.μ.real (event q)ᶜ ≤ ε q := by
    have hh := probReal_add_probReal_compl (μ := (E 0).ground.μ) (hm q)
    have hi := individual q
    rw [sameGround q] at hi
    change 1-ε q ≤ (E 0).ground.μ.real (event q) at hi
    linarith
  refine ⟨individual,?_,fun q hq ↦ by have hi := individual q; linarith⟩
  rw [show {ω | ∀ q, ∃ t ∈ Icc (0:ℝ) (H q),
    (E q).supportRecord (H q) false 0 ω=(t,Sum.inl (w q))} = ⋂ q, event q by
      ext ω; simp [event]]
  change 1-∑ q, ε q ≤ (E 0).ground.μ.real (⋂ q, event q)
  have hi := probReal_add_probReal_compl (μ := (E 0).ground.μ) (MeasurableSet.iInter hm)
  rw [compl_iInter] at hi
  have hu := measureReal_iUnion_fintype_le (μ := (E 0).ground.μ) (fun q ↦ (event q)ᶜ)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun q _ ↦ hc q)
  linarith

end
end MindFormal.ChanceCycle
