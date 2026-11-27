import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.MeasurableSpace.Prod
set_option linter.style.header false

/-!
GW1.7: a jointly measurable raw stream factors pointwise through a countable
auxiliary code. Neither quotienting by almost-everywhere equality in time nor
adding the code to the information available at entry is part of this result.
-/

namespace MindFormal.GroupsWorld
noncomputable section
open Set MeasurableSpace MeasureTheory

variable {T Ω R : Type*} [mT : MeasurableSpace T] [mΩ : MeasurableSpace Ω]
  [mR : MeasurableSpace R]

/-- Each product-measurable set uses only countably many measurable sets in
its second coordinate. No countability hypothesis on that coordinate is used. -/
theorem measurableSet_countable_right {s : Set (T × Ω)} (hs : MeasurableSet s) :
    ∃ E : Set (Set Ω), E.Countable ∧ (∀ e ∈ E, MeasurableSet e) ∧
      MeasurableSet[mT.prod (generateFrom E)] s := by
  classical
  rw [← generateFrom_prod] at hs
  induction s, hs using generateFrom_induction with
  | hC s hs _ =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hs
    refine ⟨{b}, countable_singleton b, ?_, ?_⟩
    · simpa using hb
    · exact @MeasurableSet.prod T Ω mT (generateFrom {b}) a b ha
        (measurableSet_generateFrom (by simp))
  | empty => exact ⟨∅, countable_empty, by simp,
      @MeasurableSet.empty (T × Ω) (mT.prod (generateFrom ∅))⟩
  | compl s _ ih =>
    obtain ⟨E, hE, hmE, hsE⟩ := ih
    exact ⟨E, hE, hmE, hsE.compl⟩
  | iUnion s _ ih =>
    choose E hE hmE hsE using ih
    refine ⟨⋃ n, E n, countable_iUnion hE, ?_, ?_⟩
    · intro e he
      obtain ⟨n, hn⟩ := mem_iUnion.mp he
      exact hmE n e hn
    · apply MeasurableSet.iUnion
      intro n
      have hle : mT.prod (generateFrom (E n)) ≤
          mT.prod (generateFrom (⋃ k, E k)) :=
        sup_le_sup le_rfl (comap_mono (generateFrom_mono (subset_iUnion E n)))
      exact hle _ (hsE n)

/-- A measurable map into a countably generated target uses a countably
generated subfield of its original external randomness, jointly in time. -/
theorem measurable_countable_right [CountablyGenerated R]
    {F : T × Ω → R} (hF : Measurable F) :
    ∃ E : Set (Set Ω), E.Countable ∧ (∀ e ∈ E, MeasurableSet e) ∧
      @Measurable (T × Ω) R (mT.prod (generateFrom E)) mR F := by
  classical
  have hpre := fun n ↦ measurableSet_countable_right
    (hF (measurableSet_natGeneratingSequence (α := R) n))
  choose E hE hmE hsE using hpre
  refine ⟨⋃ n, E n, countable_iUnion hE, ?_, ?_⟩
  · intro e he
    obtain ⟨n, hn⟩ := mem_iUnion.mp he
    exact hmE n e hn
  · let : MeasurableSpace (T × Ω) := mT.prod (generateFrom (⋃ n, E n))
    change Measurable F
    rw [← generateFrom_natGeneratingSequence R]
    apply measurable_generateFrom
    rintro _ ⟨n, rfl⟩
    have hle : mT.prod (generateFrom (E n)) ≤
        mT.prod (generateFrom (⋃ k, E k)) :=
      sup_le_sup le_rfl (comap_mono (generateFrom_mono (subset_iUnion E n)))
    exact hle _ (hsE n)

/-- GW1.7, with a countable index type rather than a chosen enumeration of it.
The decoder is defined and measurable on the whole code space. In particular
no Borel-image assumption on the represented subset is made. -/
theorem rawInput_code [Nonempty R] [StandardBorelSpace R]
    {F : T × Ω → R} (hF : Measurable F) :
    ∃ (E : Set (Set Ω)) (_ : Countable E) (V : Ω → (E → Bool))
      (decode : T × (E → Bool) → R),
      Measurable V ∧ Measurable decode ∧
      ∀ t ω, F (t, ω) = decode (t, V ω) := by
  classical
  obtain ⟨E, hE, hmE, hFE⟩ := measurable_countable_right hF
  let D := E
  have : Countable D := hE.to_subtype
  let V : Ω → (D → Bool) := fun ω e ↦ decide (ω ∈ e.val)
  have hV : Measurable V := by
    apply measurable_pi_iff.mpr
    intro e
    apply measurable_to_bool
    convert hmE e.val e.property using 1
    ext ω
    simp [V]
  have hEc : generateFrom E ≤ (inferInstance : MeasurableSpace (D → Bool)).comap V := by
    apply generateFrom_le
    intro e he
    refine ⟨{v | v (⟨e, he⟩ : D) = true}, ?_, ?_⟩
    · change MeasurableSet ((fun v : D → Bool ↦ v (⟨e, he⟩ : D)) ⁻¹' {true})
      exact (measurable_pi_apply (⟨e, he⟩ : D)) (measurableSet_singleton true)
    · ext ω
      simp [V]
  have hsmall : mT.prod (generateFrom E) ≤
      (inferInstance : MeasurableSpace (T × (D → Bool))).comap
        (fun p : T × Ω ↦ (p.1, V p.2)) := by
    change mT.prod (generateFrom E) ≤
      (mT.prod (inferInstance : MeasurableSpace (D → Bool))).comap
        (fun p : T × Ω ↦ (p.1, V p.2))
    rw [show (fun p : T × Ω ↦ (p.1, V p.2)) = Prod.map id V from rfl,
      MeasurableSpace.comap_prodMap, comap_id]
    exact sup_le_sup le_rfl (comap_mono hEc)
  obtain ⟨decode, hd, heq⟩ := (hFE.mono hsmall le_rfl).exists_eq_measurable_comp
  exact ⟨E, inferInstance, V, decode, hV, hd, fun t ω ↦ congrFun heq (t, ω)⟩

/-- The auxiliary code can have exactly the Cantor-space coordinates of
GW1.7. Empty or finite generating collections are padded with false bits. -/
theorem rawInput_nat_code [Nonempty R] [StandardBorelSpace R]
    {F : T × Ω → R} (hF : Measurable F) :
    ∃ (V : Ω → (ℕ → Bool)) (decode : T × (ℕ → Bool) → R),
      Measurable V ∧ Measurable decode ∧
      ∀ t ω, F (t, ω) = decode (t, V ω) := by
  classical
  obtain ⟨E, hE, V, decode, hV, hd, heq⟩ := rawInput_code hF
  let : Countable E := hE
  let : Encodable E := Encodable.ofCountable E
  let pad : (E → Bool) → (ℕ → Bool) := fun v n ↦
    match Encodable.decode (α := E) n with
    | none => false
    | some e => v e
  have hpad : Measurable pad := by
    apply measurable_pi_iff.mpr
    intro n
    cases hn : Encodable.decode (α := E) n with
    | none =>
      simpa only [pad, hn] using
        (measurable_const : Measurable (fun _ : E → Bool ↦ false))
    | some e =>
      simpa only [pad, hn] using
        (measurable_pi_apply e : Measurable (fun v : E → Bool ↦ v e))
  let unpad : (ℕ → Bool) → (E → Bool) := fun v e ↦ v (Encodable.encode e)
  have hunpad : Measurable unpad :=
    measurable_pi_iff.mpr fun e ↦ measurable_pi_apply (Encodable.encode e)
  have hleft (v : E → Bool) : unpad (pad v) = v := by
    funext e
    simp only [unpad, pad, Encodable.encodek]
  refine ⟨pad ∘ V, fun p ↦ decode (p.1, unpad p.2), hpad.comp hV,
    hd.comp (measurable_fst.prodMk (hunpad.comp measurable_snd)), ?_⟩
  intro t ω
  simpa only [Function.comp_apply, hleft] using heq t ω

/-- Point evaluation at a measurable random time is retained by the code.
This is pointwise equality, including isolated times, rather than time-a.e.
equality. Entry-field measurability of a stopping-time sample additionally
uses progressivity and the stopping-time property. -/
theorem rawInput_sample {D : Type*} {F : T × Ω → R}
    {V : Ω → (D → Bool)} {decode : T × (D → Bool) → R}
    (hV : Measurable V) (hd : Measurable decode)
    (heq : ∀ t ω, F (t, ω) = decode (t, V ω))
    {τ : Ω → T} (hτ : Measurable τ) :
    Measurable (fun ω ↦ F (τ ω, ω)) ∧
      ∀ ω, F (τ ω, ω) = decode (τ ω, V ω) := by
  refine ⟨?_, fun ω ↦ heq (τ ω) ω⟩
  convert hd.comp (hτ.prodMk hV) using 1
  funext ω
  exact heq (τ ω) ω

end
end MindFormal.GroupsWorld
