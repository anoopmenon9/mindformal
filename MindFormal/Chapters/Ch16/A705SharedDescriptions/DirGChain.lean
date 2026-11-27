import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirGain

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.29.38: soundness of the gain family's training chain on a mind's actual sharp path. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory CountableContinuationRepair PairChain
open scoped NNReal

/-- The rate index of kind `b` in mind `k`: the first mind's kinds have rates `λ, 2λ`, the
second's `2λ, λ`. -/
def rateIdx (k : Bool) (b : Fin 2) : Bool := if k then b = 0 else b = 1

theorem dir_eta_idx (Pm : DirParams) (k : Bool) (h : (dirData Pm k).Admissible) (b : Fin 2) :
    ((dirData Pm k).drift h).η b = (if rateIdx k b then 2 * Pm.lam else Pm.lam : ℚ) := by
  rw [dir_eta]
  unfold rateIdx
  fin_cases b <;> cases k <;> simp <;> ring

/-- The family's mind matches the chain's constants. -/
structure GMatch (Pm : DirParams) (K : GConst) : Prop where
  tau : Pm.tau = K.tau
  lam : Pm.lam = K.lam
  gF : Pm.gF = K.gF
  gW : Pm.gW = K.gW
  gC : Pm.gC = K.gC
  gW0 : 0 ≤ K.gW
  gC0 : 0 ≤ K.gC

/-- The two value kinds' bands of mind `k` from the two rates' bands. -/
def KindBands (G : SharpPath 3 2 Unit Unit) (k : Bool) (E0 E1 : YBand) (t : ℝ) : Prop :=
  ∀ b : Fin 2, YBandAt G b (if rateIdx k b then E1 else E0) t

variable {Pm : DirParams} {k : Bool} {hk : (dirData Pm k).Admissible} {K : GConst}

set_option maxHeartbeats 1000000 in
-- the step assembles the crude phase, two value sums, the gain and the tight links
/-- One training phase is sound on the mind's sharp path. -/
theorem tstep_sound (hK : GMatch Pm K) (G : SharpPath 3 2 Unit Unit) (hG : G.data = (dirData Pm k).drift hk)
    {H : ℝ} (S : PairBands) (E0 E1 : YBand) (st : TStep) (hc : TCheck K S E0 E1 st)
    (hbH : (st.P.b : ℝ) ≤ H) (ha0 : (0 : ℝ) ≤ st.P.a)
    (hξx : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, |G.driver t.toNNReal (.inr (.inl i))| ≤ 1 / 10 ^ 6)
    (hξW : ∀ t ∈ Icc (0 : ℝ) H, ∀ i j, |G.driver t.toNNReal (.inl (i, j))| ≤ 1 / 10 ^ 6)
    (hξv : ∀ t ∈ Icc (0 : ℝ) H, ∀ j b, |G.driver t.toNNReal (.inr (.inr (.inl (j, b, ()))))| ≤ K.pv)
    (hu : ∀ s ∈ Ico (st.P.a : ℝ) st.P.b, ∀ i, G.input s i = 1 / 40)
    (hS : BandsAt G S st.P.a) (hY : KindBands G k E0 E1 st.P.a) :
    BandsAt G st.Sr st.P.b ∧ KindBands G k st.E0 st.E1 st.P.b ∧
    ∀ t ∈ Icc (st.P.a : ℝ) st.P.b, ∀ i, mindActivity (G.state t) i < st.P.Xh i := by
  obtain ⟨hlen, hel, heh, hul, hGc, hY0, hY1, hM0, hMl, hMh, hsub⟩ := hc
  have hd := pairLike_dir Pm k hk
  have hab' : (st.P.a : ℝ) ≤ st.P.b := by
    have := (Rat.cast_le (K := ℝ)).mpr hGc.2.1; exact this
  have hlen' : (st.P.b : ℝ) - st.P.a = 1 / 4 := by
    have := congrArg (fun q : ℚ ↦ (q : ℝ)) hlen; push_cast at this; exact this
  have he : (st.P.el : ℝ) ≤ Real.exp (-4 * ((st.P.b : ℝ) - st.P.a)) ∧
      Real.exp (-4 * ((st.P.b : ℝ) - st.P.a)) ≤ st.P.eh := by
    rw [hlen', hel, heh, show (-4 : ℝ) * (1 / 4) = -1 by norm_num]; exact exp_e1
  have hu' : ∀ s ∈ Ico (st.P.a : ℝ) st.P.b, ∀ i, (st.P.ul i : ℝ) ≤ G.input s i ∧ G.input s i ≤ st.P.uh i := by
    intro s hs i
    rw [hu s hs i, (hul i).1, (hul i).2]; norm_num
  have hW0 : 0 ≤ Pm.gW := by rw [hK.gW]; exact hK.gW0
  have hC0 : 0 ≤ Pm.gC := by rw [hK.gC]; exact hK.gC0
  have hcrude : ∀ s ∈ Ico (st.P.a : ℝ) st.P.b, ((K.gF : ℚ) : ℝ) ≤ ((dirData Pm k).drift hk).gain
      (fun a b ↦ |assembledResidual ((dirData Pm k).drift hk) (G.input s) (G.state s) a b|) ∧
      ((dirData Pm k).drift hk).gain (fun a b ↦ |assembledResidual ((dirData Pm k).drift hk) (G.input s) (G.state s) a b|) ≤
        ((K.gF + 2 * K.gW * K.gC : ℚ) : ℝ) := by
    intro s _
    have := dir_gain_range Pm k hk hW0 hC0
      (fun a b ↦ |assembledResidual ((dirData Pm k).drift hk) (G.input s) (G.state s) a b|)
      (fun a b ↦ abs_nonneg _)
    rw [hK.gF, hK.gW, hK.gC] at this
    push_cast; exact this
  obtain ⟨hend, hbox, hwbox, htr, -⟩ := like_phase_sound hd G hG S st.P _ _ hGc hbH hξx hξW he hu' hcrude hS
  -- the two kinds' value sums
  have hx' : ∀ s ∈ Icc (st.P.a : ℝ) st.P.b, ∀ j, ((PairPhase.X0 st.P j : ℚ) : ℝ) ≤ mindActivity (G.state s) j ∧
      mindActivity (G.state s) j ≤ (st.P.Xh j : ℝ) := fun s hs j ↦
    ⟨by simp only [PairPhase.X0]; push_cast; exact max_le (hbox s hs j).1.le ((G.physical s).1 j),
      (hbox s hs j).2.le⟩
  have hkind (b : Fin 2) : (rateIdx k b ∧ YBandAt G b st.E1 st.P.b ∧
      ∀ s ∈ Ico (st.P.a : ℝ) st.P.b, (st.d1l : ℝ) ≤ assembledResidual G.data (G.input s) (G.state s) () b ∧
        assembledResidual G.data (G.input s) (G.state s) () b ≤ st.d1h) ∨
      (¬ rateIdx k b ∧ YBandAt G b st.E0 st.P.b ∧
      ∀ s ∈ Ico (st.P.a : ℝ) st.P.b, (st.d0l : ℝ) ≤ assembledResidual G.data (G.input s) (G.state s) () b ∧
        assembledResidual G.data (G.input s) (G.state s) () b ≤ st.d0h) := by
    have hD := hY b
    have hη := dir_eta_idx Pm k hk b
    by_cases hb : rateIdx k b
    · simp only [hb, ite_true] at hη hD
      have h := ystep_sound G hG S st.P b K.tau (2 * K.lam) (1 / 400) K.pv st.Y1 E1 st.E1 st.d1l st.d1h hY1
        (by rw [hK.tau]) (by rw [hη, hK.lam]) ha0 hx' htr
        (fun s hs ↦ by rw [hu s hs]; norm_num)
        (fun s hs j ↦ hξv s ⟨hs.1, hs.2.trans hbH⟩ j b) hD
      exact Or.inl ⟨hb, h⟩
    · simp only [hb, ite_false, Bool.false_eq_true] at hη hD
      have h := ystep_sound G hG S st.P b K.tau K.lam (1 / 400) K.pv st.Y0 E0 st.E0 st.d0l st.d0h hY0
        (by rw [hK.tau]) (by rw [hη, hK.lam]) ha0 hx' htr
        (fun s hs ↦ by rw [hu s hs]; norm_num)
        (fun s hs j ↦ hξv s ⟨hs.1, hs.2.trans hbH⟩ j b) hD
      exact Or.inr ⟨hb, h⟩
  -- the tight gain
  have hgain : ∀ s ∈ Ico (st.P.a : ℝ) st.P.b, ((st.Ml : ℚ) : ℝ) ≤ ((dirData Pm k).drift hk).gain
      (fun a b ↦ |assembledResidual ((dirData Pm k).drift hk) (G.input s) (G.state s) a b|) ∧
      ((dirData Pm k).drift hk).gain (fun a b ↦ |assembledResidual ((dirData Pm k).drift hk) (G.input s) (G.state s) a b|) ≤
        ((st.Mh : ℚ) : ℝ) := by
    intro s hs
    have hres (b : Fin 2) : assembledResidual G.data (G.input s) (G.state s) () b =
        assembledResidual ((dirData Pm k).drift hk) (G.input s) (G.state s) () b := by rw [hG]
    have hMl' : ((st.Ml : ℚ) : ℝ) ≤ ((K.gF + K.gW * (min (absLo st.d0l st.d0h) K.gC +
        min (absLo st.d1l st.d1h) K.gC) : ℚ) : ℝ) := by exact_mod_cast hMl
    have hMh' : ((K.gF + K.gW * (min (absHi st.d0l st.d0h) K.gC + min (absHi st.d1l st.d1h) K.gC) : ℚ) : ℝ) ≤
        ((st.Mh : ℚ) : ℝ) := by exact_mod_cast hMh
    rw [← hK.gF, ← hK.gW, ← hK.gC] at hMl' hMh'
    rcases hkind 0 with ⟨hb0, -, h0⟩ | ⟨hb0, -, h0⟩ <;> rcases hkind 1 with ⟨hb1, -, h1⟩ | ⟨hb1, -, h1⟩
    · exact absurd hb1 (by unfold rateIdx at hb0 ⊢; cases k <;> simp_all)
    · have h0' := h0 s hs; have h1' := h1 s hs
      rw [hres] at h0' h1'
      have g := gain_of_deltas Pm k hk hC0 hW0 (G.input s) (G.state s) h0' h1'
      push_cast at g hMl' hMh' ⊢
      constructor <;> linarith [g.1, g.2]
    · have h0' := h0 s hs; have h1' := h1 s hs
      rw [hres] at h0' h1'
      have g := gain_of_deltas Pm k hk hC0 hW0 (G.input s) (G.state s) h0' h1'
      push_cast at g hMl' hMh' ⊢
      constructor <;> linarith [g.1, g.2]
    · exact absurd hb1 (by unfold rateIdx at hb0 ⊢; cases k <;> simp_all)
  have htight := like_links_tight hd G hG S st.P st.Ml st.Mh hM0 hab' ha0 hbox hwbox htr hu' hgain hS
    (fun i ↦ hend.1 i)
  refine ⟨bandsAt_mono hsub htight, fun b ↦ ?_, fun t ht i ↦ (hbox t ht i).2⟩
  rcases hkind b with ⟨hb, h, -⟩ | ⟨hb, h, -⟩
  · simp only [hb, ite_true]; exact h
  · simp only [hb, ite_false, Bool.false_eq_true]; exact h

/-- The chain's end time from a start time. -/
def TChain.lastB : ℚ → List TStep → ℚ
  | a, [] => a
  | _, st :: rest => TChain.lastB st.P.b rest

/-- The training chain is sound on the mind's sharp path. -/
theorem tchain_sound (hK : GMatch Pm K) (G : SharpPath 3 2 Unit Unit) (hG : G.data = (dirData Pm k).drift hk)
    {H : ℝ}
    (hξx : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, |G.driver t.toNNReal (.inr (.inl i))| ≤ 1 / 10 ^ 6)
    (hξW : ∀ t ∈ Icc (0 : ℝ) H, ∀ i j, |G.driver t.toNNReal (.inl (i, j))| ≤ 1 / 10 ^ 6)
    (hξv : ∀ t ∈ Icc (0 : ℝ) H, ∀ j b, |G.driver t.toNNReal (.inr (.inr (.inl (j, b, ()))))| ≤ K.pv) :
    ∀ (L : List TStep) (S : PairBands) (E0 E1 : YBand) (a : ℚ),
      TChain K S E0 E1 L → (∀ st ∈ L, (0 : ℚ) ≤ st.P.a ∧ (st.P.b : ℝ) ≤ H ∧
        ∀ s ∈ Ico (st.P.a : ℝ) st.P.b, ∀ i, G.input s i = 1 / 40) →
      (match L with | [] => True | st :: _ => st.P.a = a) →
      BandsAt G S a → KindBands G k E0 E1 a →
      BandsAt G (TChain.last S E0 E1 L).1 (TChain.lastB a L) ∧
      KindBands G k (TChain.last S E0 E1 L).2.1 (TChain.last S E0 E1 L).2.2 (TChain.lastB a L) ∧
      ∀ st ∈ L, ∀ t ∈ Icc (st.P.a : ℝ) st.P.b, ∀ i, mindActivity (G.state t) i < st.P.Xh i
  | [], S, E0, E1, a, _, _, _, hS, hY => ⟨hS, hY, fun _ h ↦ absurd h List.not_mem_nil⟩
  | st :: rest, S, E0, E1, a, hc, hL, ha, hS, hY => by
      obtain ⟨hcs, hcons, hrest⟩ := hc
      have ha' : st.P.a = a := ha
      subst ha'
      obtain ⟨hst0, hstH, hstu⟩ := hL st List.mem_cons_self
      obtain ⟨hS', hY', hbox⟩ := tstep_sound hK G hG S E0 E1 st hcs hstH
        (by exact_mod_cast hst0) hξx hξW hξv hstu hS hY
      have hrec := tchain_sound hK G hG hξx hξW hξv rest st.Sr st.E0 st.E1 st.P.b hrest
        (fun st' h ↦ hL st' (List.mem_cons_of_mem _ h))
        (by cases rest with | nil => trivial | cons st' _ => exact hcons) hS' hY'
      refine ⟨hrec.1, hrec.2.1, ?_⟩
      intro st'' hmem
      rcases List.mem_cons.mp hmem with h | h
      · subst h; exact hbox
      · exact hrec.2.2 st'' h

end
end MindFormal.A705SharedDescriptions
