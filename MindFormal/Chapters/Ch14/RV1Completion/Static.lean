import MindFormal.Chapters.Ch14.Ranking
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! RV1.13: the explicitly named noiseless h_static comparison.
Fixed scores at one known released race, an action-insensitive menu,
common preparation, no innovations and no learning/attention change to
the scores. This comparison is not an admitted C2 trajectory. -/
namespace MindFormal.RV1Completion
noncomputable section
open Set RevealedChoice
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {N : ℕ} {F M : Type*} [Fintype F]

def linearScore (θ : F → ℝ) (φ : Fin N → F → ℝ) (i : Fin N) : ℝ := ∑ f, θ f * φ i f

def augmentedScore (s : Fin N → ℝ) (bar : ℝ) : Fin (N+1) → ℝ := Fin.lastCases bar s

/-- Evaluation of V's qualifying maximum and earlier-priority tie rule
in h_static. The last outside label loses a tie to every qualifying act. -/
def staticCode (menu : Finset (Fin N)) (s : Fin N → ℝ) (bar : ℝ) : Fin (N+1) :=
  letI : Nonempty {i // i ∈ menuWithOutside menu} :=
    ⟨⟨Fin.last N,by simp [menuWithOutside]⟩⟩
  (Quantal.winner (fun i : {i // i ∈ menuWithOutside menu} ↦ augmentedScore s bar i.val)).val

theorem static_code_iff (menu : Finset (Fin N)) (s : Fin N → ℝ) (bar : ℝ)
    (w : Fin (N+1)) (hw : w ∈ menuWithOutside menu) :
    staticCode menu s bar = w ↔
      (∀ j ∈ menuWithOutside menu, augmentedScore s bar j ≤ augmentedScore s bar w) ∧
      (∀ j ∈ menuWithOutside menu, j<w → augmentedScore s bar j < augmentedScore s bar w) := by
  have h := FiniteOrder.winner_iff (menuWithOutside menu) w hw (augmentedScore s bar)
  simpa only [staticCode,Subtype.ext_iff] using h

theorem selected_iff (menu : Finset (Fin N)) (s : Fin N → ℝ) (bar : ℝ)
    (a : Fin N) (ha : a ∈ menu) :
    staticCode menu s bar = a.castSucc ↔
      bar ≤ s a ∧ (∀ j ∈ menu, s j ≤ s a) ∧ (∀ j ∈ menu, j<a → s j<s a) := by
  have hm : a.castSucc ∈ menuWithOutside menu := by simp [menuWithOutside,ha]
  rw [static_code_iff _ _ _ _ hm]
  constructor
  · rintro ⟨hw,hs⟩
    refine ⟨?_,?_,?_⟩
    · simpa [augmentedScore] using hw (Fin.last N) (by simp [menuWithOutside])
    · intro j hj
      simpa [augmentedScore] using hw j.castSucc (by simp [menuWithOutside,hj])
    · intro j hj hja
      have hh := hs j.castSucc (by simp [menuWithOutside,hj]) (by simpa using hja)
      simpa [augmentedScore] using hh
  · rintro ⟨hq,hw,hs⟩
    constructor
    · intro j hj
      simp only [menuWithOutside,Finset.mem_insert,Finset.mem_image] at hj
      rcases hj with rfl | ⟨b,hb,rfl⟩
      · simpa [augmentedScore] using hq
      · simpa [augmentedScore] using hw b hb
    · intro j hj hja
      simp only [menuWithOutside,Finset.mem_insert,Finset.mem_image] at hj
      rcases hj with rfl | ⟨b,hb,rfl⟩
      · exact (not_lt_of_ge (Fin.castSucc_lt_last a).le hja).elim
      · simpa [augmentedScore] using hs b hb (by simpa using hja)

theorem deferral_iff (menu : Finset (Fin N)) (s : Fin N → ℝ) (bar : ℝ) :
    staticCode menu s bar = Fin.last N ↔ ∀ j ∈ menu, s j < bar := by
  rw [static_code_iff _ _ _ _ (by simp [menuWithOutside])]
  constructor
  · rintro ⟨_,hs⟩ j hj
    simpa [augmentedScore] using hs j.castSucc (by simp [menuWithOutside,hj])
      (Fin.castSucc_lt_last j)
  · intro hs
    constructor
    · intro j hj
      simp only [menuWithOutside,Finset.mem_insert,Finset.mem_image] at hj
      rcases hj with rfl | ⟨b,hb,rfl⟩
      · exact le_rfl
      · simpa [augmentedScore] using (hs b hb).le
    · intro j hj hjl
      simp only [menuWithOutside,Finset.mem_insert,Finset.mem_image] at hj
      rcases hj with rfl | ⟨b,hb,rfl⟩
      · exact (lt_irrefl _ hjl).elim
      · simpa [augmentedScore] using hs b hb

/-- The common coefficient vector lies in K and fits every h_static
menu/report, including deferral. This is an exact identified intersection,
with strict dominance against every earlier-priority offered rival. -/
theorem coefficient_set (A : Set (F → ℝ)) (menu : M → Finset (Fin N))
    (φ : M → Fin N → F → ℝ) (bar : ℝ) (report : M → Option (Fin N))
    (valid : ∀ m a, report m = some a → a ∈ menu m) :
    {θ ∈ A | ∀ m, staticCode (menu m) (linearScore θ (φ m)) bar = reportCode (report m)} =
    {θ ∈ A | ∀ m, match report m with
      | none => ∀ j ∈ menu m, linearScore θ (φ m) j < bar
      | some a => bar ≤ linearScore θ (φ m) a ∧
        (∀ j ∈ menu m, 0 ≤ ∑ f, θ f * (φ m a f - φ m j f)) ∧
        (∀ j ∈ menu m, j<a → 0 < ∑ f, θ f * (φ m a f - φ m j f))} := by
  ext θ
  simp only [Set.mem_ofPred_eq]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro m
  cases hr : report m with
  | none => simpa only [reportCode,Option.elim_none] using deferral_iff (menu m) (linearScore θ (φ m)) bar
  | some a =>
    have hd (j) : (∑ f, θ f * (φ m a f - φ m j f)) =
        linearScore θ (φ m) a - linearScore θ (φ m) j := by
      simp [linearScore,mul_sub,Finset.sum_sub_distrib]
    simpa only [reportCode,Option.elim_some,hd,sub_nonneg,sub_pos] using
      selected_iff (menu m) (linearScore θ (φ m)) bar a (valid m a hr)

end
end MindFormal.RV1Completion
