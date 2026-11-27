import MindFormal.Example.InspectionTiming.Streams

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! SF1.18: coefficient bounds for both complete writers, on the original
box and every binary native attention mode. No trajectory bound is supplied. -/
namespace MindFormal.InspectionTiming
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

theorem utility_bounds (i : Fin 4) : 0 ≤ (utility i : ℝ) ∧ (utility i : ℝ) ≤ 1 := by
  fin_cases i <;> norm_num [utility]

theorem box_value {s : MindState (Fin 4) 2 Unit Unit}
    (hs : InCorridorBox start.val 1 1 1 1 s) (i : Fin 4) (b : Fin 2) :
    |mindValue s i b ()| ≤ 2 := by
  have hv : |mindValue start.val i b ()| ≤ 1 := by
    rw [start_v]; split_ifs
    · rw [abs_of_nonneg (utility_bounds i).1]; exact (utility_bounds i).2
    · norm_num
  have ht := abs_add_le (mindValue s i b ()-mindValue start.val i b ())
    (mindValue start.val i b ())
  rw [sub_add_cancel] at ht
  linarith [hs.2.2.2 i b ()]

theorem presence_rate (s : MindState (Fin 4) 2 Unit Unit)
    (hr : ∀ i, 0 ≤ mindTrace s i ()) (i : Fin 4) :
    assembledPresenceRate mind.drift s i = mindActivity s i-mindTrace s i () := by
  have hd := data.presenceDerivative_eq data_admissible (mindTrace s i)
    (fun l ↦ by cases l; exact hr i) ()
  have hd' : mind.drift.presenceDerivative (mindTrace s i) () = 1 := by
    simpa only [RationalMind.drift,EquationInstance.drift,mind,
      RationalMind.toInstance,data,Rat.cast_one] using hd
  simp only [assembledPresenceRate,Fintype.sum_unique,EquationInstance.drift]
  rw [show canonicalPresenceGradient mind.presence (mindTrace s i) () = 1 from hd']
  norm_num [mind,data,RationalMind.toInstance]

theorem reward (u : Fin 4 → ℝ) (b : Fin 2) :
    mind.drift.reward u b = (if b = 0 then 1 else 1/2)*u 3 := by
  change (∑ i : {i // i ∈ data.primary}, (data.delivery b i.val : ℝ)*u i.val) = _
  rw [Finset.sum_eq_single (⟨3,by simp [data]⟩ : {i // i ∈ data.primary})]
  · fin_cases b <;> norm_num [data]
  · intro j _ hj
    exfalso; apply hj
    apply Subtype.ext
    have hjp := j.property
    change j.val ∈ ({3} : Finset (Fin 4)) at hjp
    exact Finset.mem_singleton.mp hjp
  · simp

theorem residual (u : Fin 4 → ℝ) (s : MindState (Fin 4) 2 Unit Unit)
    (hr : ∀ i, 0 ≤ mindTrace s i ()) (b : Fin 2) :
    assembledResidual mind.drift u s () b = (if b = 0 then 1 else 1/2)*u 3 +
      ∑ i, (mindActivity s i-2*mindTrace s i ())*mindValue s i b () := by
  rw [assembledResidual,reward]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [presence_rate s hr i]
  have hp := (writers (mindTrace s i) 0).1
  change (_-mind.presence (mindTrace s i)/mind.τ ())*_ = _
  rw [hp]
  have hτ : mind.τ () = 1 := by norm_num [mind,data,RationalMind.toInstance]
  rw [hτ,div_one]
  ring

/-- The 17 bound includes the complete presence derivative, predictions
from all four contents and both delivered value elements. -/
theorem residual_bound {s : MindState (Fin 4) 2 Unit Unit}
    (hs : InCorridorBox start.val 1 1 1 1 s) (u : Fin 4 → ℝ)
    (hp : 0 ≤ u 3 ∧ u 3 ≤ 1) (b : Fin 2) :
    |assembledResidual mind.drift u s () b| ≤ 17 := by
  rw [residual u s (fun i ↦ (hs.2.1 i ()).1)]
  have hrew : |(if b = 0 then (1:ℝ) else 1/2)*u 3| ≤ 1 := by
    have hnn := hp.1
    split_ifs <;> rw [abs_of_nonneg (by positivity)] <;> nlinarith [hp.1,hp.2]
  have hi (i : Fin 4) : |(mindActivity s i-2*mindTrace s i ())*mindValue s i b ()| ≤ 4 := by
    have hx := hs.1 i
    have hr := hs.2.1 i ()
    have hv := box_value hs i b
    rw [abs_mul]
    have hc : |mindActivity s i-2*mindTrace s i ()| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
    nlinarith [mul_le_mul hc hv (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ |(if b = 0 then (1:ℝ) else 1/2)*u 3| +
        ∑ i, |(mindActivity s i-2*mindTrace s i ())*mindValue s i b ()| :=
      (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ 1 + ∑ _ : Fin 4, (4:ℝ) := add_le_add hrew (Finset.sum_le_sum fun i _ ↦ hi i)
    _ = 17 := by norm_num

/-- Complete Equation III, including the second rate 2 epsilon. -/
theorem value_drift_bound {s : MindState (Fin 4) 2 Unit Unit}
    (hs : InCorridorBox start.val 1 1 1 1 s) (u q : Fin 4 → ℝ)
    (hp : 0 ≤ u 3 ∧ u 3 ≤ 1) (i : Fin 4) (b : Fin 2) (t : Unit) :
    |assembledDrift mind.drift u q s (.inr (.inr (.inl (i,b,t))))| ≤ 34*epsilon := by
  cases t
  change |mind.presence (mindTrace s i)*mind.η b*
    mind.response (assembledResidual mind.drift u s ()) b| ≤ _
  rw [(writers (mindTrace s i) (assembledResidual mind.drift u s ())).1,
    (writers (mindTrace s i) (assembledResidual mind.drift u s ())).2.2.1]
  rw [abs_mul,abs_mul,abs_of_nonneg (hs.2.1 i ()).1]
  have he : |mind.η b| ≤ 2*epsilon := by
    fin_cases b <;> norm_num [mind,data,RationalMind.toInstance,epsilon]
  have hd := residual_bound hs u hp b
  calc
    _ ≤ 1*(2*epsilon)*17 :=
      mul_le_mul (mul_le_mul (hs.2.1 i ()).2 he (abs_nonneg _) (by norm_num)) hd
        (abs_nonneg _) (by have := epsilon_pos; positivity)
    _ = _ := by ring

/-- Full prediction against all four activity coordinates, including the
diagonal relation. This bound also applies with the smaller learned radius. -/
theorem prediction_bound {s : MindState (Fin 4) 2 Unit Unit} {d : ℝ}
    (hx : ∀ i, 0 ≤ mindActivity s i ∧ mindActivity s i ≤ 1)
    (hW : ∀ i j, |mindRelation s i j| ≤ d) (hd : 0 ≤ d) (i : Fin 4) :
    |∑ j, mindRelation s i j*mindActivity s j| ≤ 4*d := by
  calc
    _ ≤ ∑ j, |mindRelation s i j*mindActivity s j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 4, d := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul,abs_of_nonneg (hx j).1]
      exact (mul_le_mul (hW i j) (hx j).2 (hx j).1 hd).trans_eq (mul_one d)
    _ = _ := by norm_num

/-- Both II writers are present: error correction is bounded by six,
binding by two, before multiplication by M at most 2 epsilon. -/
theorem relation_drift_bound {s : MindState (Fin 4) 2 Unit Unit}
    (hs : InCorridorBox start.val 1 1 1 1 s) (u q : Fin 4 → ℝ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 4/3) (hq : ∀ i, q i ∈ ({0,1} : Set ℝ))
    (i j : Fin 4) : |assembledDrift mind.drift u q s (.inl (i,j))| ≤ 8*epsilon := by
  have hW (i j : Fin 4) : |mindRelation s i j| ≤ 1 := by simpa using hs.2.2.1 i j
  have hp := prediction_bound hs.1 hW (by norm_num) i
  have he := drive_reference_error (hu i).1 (hu i).2 (hq i) (mindValue s i)
  have hd := drive_bounds (hu i).1 (hq i) (mindValue s i)
  have hd2 : |drive (u i) (q i) (mindValue s i)| ≤ 2 := by
    rw [abs_of_nonneg ((hu i).1.trans hd.1)]
    have hε : 4*epsilon ≤ 2/3 := by norm_num [epsilon]
    have he' := (abs_le.mp he).2
    linarith [(hu i).2]
  have herror : |drive (u i) (q i) (mindValue s i)-
      ∑ l, mindRelation s i l*mindActivity s l| ≤ 6 :=
    (abs_sub _ _).trans (by linarith)
  have hbind : |mindTrace s j ()-mindRelation s i j| ≤ 2 :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg (hs.2.1 j ()).1]; linarith [(hs.2.1 j ()).2,hW i j])
  have hm := PageFamily.gain_bounds epsilon_pos
    (fun a b ↦ |assembledResidual mind.drift u s a b|) (fun _ _ ↦ abs_nonneg _)
  change |((1-mind.β)*mind.presence (mindTrace s j)*(drive (u i) (q i) (mindValue s i)-
      ∑ l, mindRelation s i l*mindActivity s l)+
      mind.β*mindActivity s i*(mind.presence (mindTrace s j)-mindRelation s i j))*
      PageFamily.gain epsilon (fun a b ↦ |assembledResidual mind.drift u s a b|)| ≤ _
  rw [(writers (mindTrace s j) 0).1]
  have hβ : mind.β = 1/2 := by norm_num [mind,data,RationalMind.toInstance]
  rw [hβ,abs_mul,abs_of_pos (epsilon_pos.trans_le hm.1)]
  have hleft : |(1-(1/2:ℝ))*mindTrace s j ()*(drive (u i) (q i) (mindValue s i)-
      ∑ l, mindRelation s i l*mindActivity s l)| ≤ 3 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (hs.2.1 j ()).1]
    norm_num
    nlinarith [mul_le_mul (hs.2.1 j ()).2 herror (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)]
  have hright : |(1/2:ℝ)*mindActivity s i*(mindTrace s j ()-mindRelation s i j)| ≤ 1 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (hs.1 i).1]
    norm_num
    nlinarith [mul_le_mul (hs.1 i).2 hbind (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)]
  have hsum := (abs_add_le _ _).trans (add_le_add hleft hright)
  nlinarith [mul_le_mul hsum hm.2.le (epsilon_pos.trans_le hm.1).le
    (by norm_num : (0:ℝ) ≤ 3+1)]

/-- The complete transformed input differs from the epsilon-free reference
by drive, residue and all four incoming newly written links. -/
theorem input_error {s : MindState (Fin 4) 2 Unit Unit}
    (hs : InCorridorBox start.val 1 1 1 1 s) (u q : Fin 4 → ℝ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 4/3) (hq : ∀ i, q i ∈ ({0,1} : Set ℝ))
    {d : ℝ} (hd : 0 ≤ d) (hW : ∀ i j, |mindRelation s i j| ≤ d) (i : Fin 4) :
    |assembledInputs mind.drift u q s i-u i| ≤ 5*epsilon+4*d := by
  have he := drive_reference_error (hu i).1 (hu i).2 (hq i) (mindValue s i)
  have hw := prediction_bound hs.1 hW hd i
  have hr : |epsilon*mindTrace s i ()| ≤ epsilon := by
    rw [abs_mul,abs_of_pos epsilon_pos,abs_of_nonneg (hs.2.1 i ()).1]
    simpa using mul_le_mul_of_nonneg_left (hs.2.1 i ()).2 epsilon_pos.le
  have hraw : |drive (u i) (q i) (mindValue s i)+epsilon*mindTrace s i ()+
      (∑ j, mindRelation s i j*mindActivity s j)-u i| ≤ 5*epsilon+4*d := by
    calc
      _ = |(drive (u i) (q i) (mindValue s i)-u i)+epsilon*mindTrace s i ()+
          ∑ j, mindRelation s i j*mindActivity s j| := by congr 1; ring
      _ ≤ (|drive (u i) (q i) (mindValue s i)-u i|+|epsilon*mindTrace s i ()|)+
          |∑ j, mindRelation s i j*mindActivity s j| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by linarith
  have hclip := abs_max_sub_max_le_abs
    (drive (u i) (q i) (mindValue s i)+epsilon*mindTrace s i ()+
      ∑ j, mindRelation s i j*mindActivity s j) (u i) 0
  rw [max_eq_left (hu i).1] at hclip
  change |max (drive (u i) (q i) (mindValue s i)+mind.residue (mindTrace s i)+
    ∑ j, mindRelation s i j*mindActivity s j) 0-u i| ≤ _
  rw [(writers (mindTrace s i) 0).2.1]
  exact hclip.trans hraw

theorem target_error {s : MindState (Fin 4) 2 Unit Unit}
    (hs : InCorridorBox start.val 1 1 1 1 s) (u q : Fin 4 → ℝ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 4/3) (hq : ∀ i, q i ∈ ({0,1} : Set ℝ))
    {d : ℝ} (hd : 0 ≤ d) (hW : ∀ i j, |mindRelation s i j| ≤ d) (i : Fin 4) :
    |normalizedTarget 1 (1/10) (assembledInputs mind.drift u q s) i-
      normalizedTarget 1 (1/10) u i| ≤ 4*(5*epsilon+4*d) := by
  have h := normalizedTarget_lipschitz (σ := 1) (g := 1/10) (by norm_num)
    (assembledInputs mind.drift u q s) u
    (fun j ↦ mind.transform.nonneg _) (fun j ↦ (hu j).1) i
  have hb := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦ input_error hs u q hu hq hd hW j)
  norm_num at hb h
  exact h.trans (by linarith [hb])

end
end MindFormal.InspectionTiming
