import MindFormal.Run.A908NativePairs.ResponsiveData
set_option linter.style.header false

/-! 04.30's responsive pair at the state level. Both starts have the
receiver at x=r=1/2, the cue at x=r=1/4, W₀₁=1 and every other link zero,
the cue's value zero; they differ only in the receiver's value, 1 (low) or
2 (high). Within sup distance 1/1000 of its start, the attended receiver's
complete writer per unit gain stays within 1/500 of -87/400, the high
state's surprise within 1/100 of -1 and the low state's of -1/2; hence the
high state's surprise and gain are strictly larger, and its complete
writer for W₀₁ is lower by at least 1/50. -/

namespace MindFormal.A908NativePairs
noncomputable section
open MindFormal.CompanionNoisePilot

/-- The paired starts; only the receiver's value v differs. -/
def respStart (v : ℝ) : RespState := fun c ↦ match c with
  | .inl (a, b) => if a = 0 ∧ b = 1 then 1 else 0
  | .inr (.inl a) => if a = 0 then 1 / 2 else 1 / 4
  | .inr (.inr (.inl (a, _, _))) => if a = 0 then v else 0
  | .inr (.inr (.inr (a, _))) => if a = 0 then 1 / 2 else 1 / 4

theorem respStart_physical (v : ℝ) : PhysicalMindState (respStart v) := by
  constructor
  · intro i; fin_cases i <;> norm_num [respStart, mindActivity]
  · intro i l; fin_cases i <;> norm_num [respStart, mindTrace]

/-- The two starts agree on every relation, activity and trace. -/
theorem respStart_match (v v' : ℝ) (c : RespIndex) (hc : ∀ a k u, c ≠ .inr (.inr (.inl (a, k,
    u)))) :
    respStart v c = respStart v' c := by
  rcases c with _ | _ | ⟨a, k, u⟩ | _
  · rfl
  · rfl
  · exact absurd rfl (hc a k u)
  · rfl

/-- The attended receiver pulse. -/
def respPulse : Fin 2 → ℝ := fun a ↦ if a = 0 then 1 else 0

theorem mul_near {a b a₀ b₀ ea eb : ℝ} (ha : |a - a₀| ≤ ea) (hb : |b - b₀| ≤ eb) :
    |a * b - a₀ * b₀| ≤ |a₀| * eb + |b₀| * ea + ea * eb := by
  have e : a * b - a₀ * b₀ = a₀ * (b - b₀) + b₀ * (a - a₀) + (a - a₀) * (b - b₀) := by ring
  rw [e]
  have h1 := abs_add_three (a₀ * (b - b₀)) (b₀ * (a - a₀)) ((a - a₀) * (b - b₀))
  rw [abs_mul, abs_mul, abs_mul] at h1
  have hea : 0 ≤ ea := (abs_nonneg _).trans ha
  have h2 := mul_le_mul_of_nonneg_left hb (abs_nonneg a₀)
  have h3 := mul_le_mul_of_nonneg_left ha (abs_nonneg b₀)
  have h4 := mul_le_mul ha hb (abs_nonneg _) hea
  linarith

/-- Coordinates of a state within sup distance e of a start. -/
theorem resp_coord_near {s s₀ : RespState} {e : ℝ} (h : ‖s - s₀‖ ≤ e) (c : RespIndex) :
    |s c - s₀ c| ≤ e := by
  have := norm_le_pi_norm (s - s₀) c
  rw [Pi.sub_apply, Real.norm_eq_abs] at this
  exact this.trans h

theorem resp_coarse_of_near {s : RespState} {v : ℝ} (hv : 1 ≤ v) (hv2 : v ≤ 2)
    (h : ‖s - respStart v‖ ≤ 1 / 1000) : RespCoarse s := by
  have hc := resp_coord_near h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    have := abs_le.mp (hc (.inl (a, b)))
    have h01 : respStart v (.inl (a, b)) = 0 ∨ respStart v (.inl (a, b)) = 1 := by
      simp only [respStart]; split_ifs <;> simp
    simp only [mindRelation]
    rw [abs_le]; rcases h01 with h0 | h0 <;> rw [h0] at this <;> constructor <;> linarith
  · intro a
    have := abs_le.mp (hc (.inr (.inl a)))
    have hs : 1 / 4 ≤ respStart v (.inr (.inl a)) ∧ respStart v (.inr (.inl a)) ≤ 1 / 2 := by
      simp only [respStart]; split_ifs <;> norm_num
    simp only [mindActivity]
    constructor <;> linarith
  · intro a
    have := abs_le.mp (hc (.inr (.inr (.inr (a, ())))))
    have hs : 1 / 4 ≤ respStart v (.inr (.inr (.inr (a, ())))) ∧
        respStart v (.inr (.inr (.inr (a, ())))) ≤ 1 / 2 := by
      simp only [respStart]; split_ifs <;> norm_num
    simp only [mindTrace]
    constructor <;> linarith
  · intro a
    have := abs_le.mp (hc (.inr (.inr (.inl (a, 0, ())))))
    have hs : -2 ≤ respStart v (.inr (.inr (.inl (a, 0, ())))) ∧
        respStart v (.inr (.inr (.inl (a, 0, ())))) ≤ 2 := by
      simp only [respStart]; split_ifs <;> constructor <;> linarith
    simp only [mindValue]
    rw [abs_le]
    constructor <;> linarith

/-- The attended receiver's writer for W₀₁ per unit gain near either start. -/
theorem respG_near {s : RespState} {v : ℝ} (h : ‖s - respStart v‖ ≤ 1 / 1000) :
    |respG s respPulse 0 1 - (-(87 / 400))| ≤ 1 / 500 := by
  have hc := resp_coord_near h
  have h1 : |mindTrace s 1 () - 1 / 4| ≤ 1 / 1000 := by
    simpa [respStart, mindTrace, mindRelation, mindActivity, mindValue] using
      hc (.inr (.inr (.inr (1, ()))))
  have h2 : |mindRelation s 0 0 - 0| ≤ 1 / 1000 := by
    simpa [respStart, mindTrace, mindRelation, mindActivity, mindValue] using
      hc (.inl (0, 0))
  have h3 : |mindActivity s 0 - 1 / 2| ≤ 1 / 1000 := by
    simpa [respStart, mindTrace, mindRelation, mindActivity, mindValue] using
      hc (.inr (.inl 0))
  have h4 : |mindRelation s 0 1 - 1| ≤ 1 / 1000 := by
    simpa [respStart, mindTrace, mindRelation, mindActivity, mindValue] using
      hc (.inl (0, 1))
  have h5 : |mindActivity s 1 - 1 / 4| ≤ 1 / 1000 := by
    simpa [respStart, mindTrace, mindRelation, mindActivity, mindValue] using
      hc (.inr (.inl 1))
  have hq : mindRelation s 0 0 * mindActivity s 0 - 0 * (1 / 2) = mindRelation s 0 0
      * mindActivity s 0 := by ring
  have p1 : |mindRelation s 0 0 * mindActivity s 0| ≤ 501 / 1000000 := by
    rw [abs_mul]
    have hx : |mindActivity s 0| ≤ 501 / 1000 := by rw [abs_le] at h3 ⊢; constructor <;> linarith
    have := mul_le_mul (by simpa using h2) hx (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    linarith
  have p2 := mul_near h4 h5
  norm_num at p2
  have hu : |(1 / 100 * respPulse 0 - (mindRelation s 0 0 * mindActivity s 0 +
      mindRelation s 0 1 * mindActivity s 1)) - (-(6 / 25))| ≤ 1 / 500 := by
    have e : (1 / 100 * respPulse 0 - (mindRelation s 0 0 * mindActivity s 0 +
        mindRelation s 0 1 * mindActivity s 1)) - (-(6 / 25)) =
        -(mindRelation s 0 0 * mindActivity s 0) - (mindRelation s 0 1 * mindActivity s 1
            - 1 / 4) := by
      simp [respPulse]; ring
    rw [e]
    have := abs_sub (-(mindRelation s 0 0 * mindActivity s 0))
      (mindRelation s 0 1 * mindActivity s 1 - 1 / 4)
    rw [abs_neg] at this
    linarith
  have hw : |(mindTrace s 1 () - mindRelation s 0 1) - (-(3 / 4))| ≤ 1 / 500 := by
    have e : (mindTrace s 1 () - mindRelation s 0 1) - (-(3 / 4)) =
        (mindTrace s 1 () - 1 / 4) - (mindRelation s 0 1 - 1) := by ring
    rw [e]
    have := abs_sub (mindTrace s 1 () - 1 / 4) (mindRelation s 0 1 - 1)
    linarith
  have t1 : |mindTrace s 1 () * (1 / 100 * respPulse 0 - (mindRelation s 0 0 * mindActivity s 0 +
      mindRelation s 0 1 * mindActivity s 1)) - 1 / 4 * (-(6 / 25))| ≤ 1 / 1000 := by
    have := mul_near h1 hu; norm_num at this ⊢; linarith
  have t2 : |mindActivity s 0 * (mindTrace s 1 () - mindRelation s 0 1) - 1 / 2 * (-(3 / 4))| ≤
      1 / 500 := by
    have := mul_near h3 hw; norm_num at this ⊢; linarith
  have e : respG s respPulse 0 1 - (-(87 / 400)) =
      1 / 2 * (mindTrace s 1 () * (1 / 100 * respPulse 0 - (mindRelation s 0 0 * mindActivity s 0 +
        mindRelation s 0 1 * mindActivity s 1)) - 1 / 4 * (-(6 / 25))) +
      1 / 2 * (mindActivity s 0 * (mindTrace s 1 () - mindRelation s 0 1) - 1 / 2
          * (-(3 / 4))) := by
    unfold respG; ring
  rw [e]
  calc _ ≤ |1 / 2 * (mindTrace s 1 () * (1 / 100 * respPulse 0 - (mindRelation s 0 0 *
          mindActivity s 0 + mindRelation s 0 1 * mindActivity s 1)) - 1 / 4 * (-(6 / 25)))| +
        |1 / 2 * (mindActivity s 0 * (mindTrace s 1 () - mindRelation s 0 1) - 1 / 2
            * (-(3 / 4)))| :=
        abs_add_le _ _
    _ ≤ 1 / 2 * (1 / 1000) + 1 / 2 * (1 / 500) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact add_le_add (mul_le_mul_of_nonneg_left t1 (by norm_num))
          (mul_le_mul_of_nonneg_left t2 (by norm_num))
    _ ≤ 1 / 500 := by norm_num

/-- The complete surprise near a start with receiver value v ∈ [1,2]. -/
theorem respDelta_near {s : RespState} {v : ℝ} (hv : 1 ≤ v) (hv2 : v ≤ 2)
    (h : ‖s - respStart v‖ ≤ 1 / 1000) : |respDelta s - (-(v / 2))| ≤ 1 / 100 := by
  have hc := resp_coord_near h
  have hx0 : |mindActivity s 0 - 1 / 2| ≤ 1 / 1000 := by
    simpa [respStart, mindTrace, mindRelation, mindActivity, mindValue] using
      hc (.inr (.inl 0))
  have hr0 : |mindTrace s 0 () - 1 / 2| ≤ 1 / 1000 := by
    simpa [respStart, mindTrace, mindRelation, mindActivity, mindValue]
        using hc (.inr (.inr (.inr (0, ()))))
  have hx1 : |mindActivity s 1 - 1 / 4| ≤ 1 / 1000 := by
    simpa [respStart, mindTrace, mindRelation, mindActivity, mindValue] using
      hc (.inr (.inl 1))
  have hr1 : |mindTrace s 1 () - 1 / 4| ≤ 1 / 1000 := by
    simpa [respStart, mindTrace, mindRelation, mindActivity, mindValue]
        using hc (.inr (.inr (.inr (1, ()))))
  have hv0 : |mindValue s 0 0 () - v| ≤ 1 / 1000 := by
    simpa [respStart, mindTrace, mindRelation, mindActivity, mindValue]
        using hc (.inr (.inr (.inl (0, 0, ()))))
  have hv1 : |mindValue s 1 0 () - 0| ≤ 1 / 1000 := by
    simpa [respStart, mindTrace, mindRelation, mindActivity, mindValue]
        using hc (.inr (.inr (.inl (1, 0, ()))))
  have ha : |(mindActivity s 0 - 2 * mindTrace s 0 ()) - (-(1 / 2))| ≤ 3 / 1000 := by
    have e : (mindActivity s 0 - 2 * mindTrace s 0 ()) - (-(1 / 2)) =
        (mindActivity s 0 - 1 / 2) - 2 * (mindTrace s 0 () - 1 / 2) := by ring
    rw [e]
    have := abs_sub (mindActivity s 0 - 1 / 2) (2 * (mindTrace s 0 () - 1 / 2))
    rw [abs_mul, abs_two] at this
    linarith
  have hb : |(mindActivity s 1 - 2 * mindTrace s 1 ()) - (-(1 / 4))| ≤ 3 / 1000 := by
    have e : (mindActivity s 1 - 2 * mindTrace s 1 ()) - (-(1 / 4)) =
        (mindActivity s 1 - 1 / 4) - 2 * (mindTrace s 1 () - 1 / 4) := by ring
    rw [e]
    have := abs_sub (mindActivity s 1 - 1 / 4) (2 * (mindTrace s 1 () - 1 / 4))
    rw [abs_mul, abs_two] at this
    linarith
  have t1 : |(mindActivity s 0 - 2 * mindTrace s 0 ()) * mindValue s 0 0 () - (-(1 / 2)) * v| ≤
      7 / 1000 := by
    have := mul_near ha hv0
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (by linarith : (0 : ℝ) < v)] at this
    linarith
  have t2 : |(mindActivity s 1 - 2 * mindTrace s 1 ()) * mindValue s 1 0 () - (-(1 / 4)) * 0| ≤
      1 / 1000 := by
    have := mul_near hb hv1
    rw [abs_neg, abs_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at this
    linarith
  have e : respDelta s - (-(v / 2)) =
      ((mindActivity s 0 - 2 * mindTrace s 0 ()) * mindValue s 0 0 () - (-(1 / 2)) * v) +
      ((mindActivity s 1 - 2 * mindTrace s 1 ()) * mindValue s 1 0 () - (-(1 / 4)) * 0) := by
    unfold respDelta; ring
  rw [e]
  have := abs_add_le ((mindActivity s 0 - 2 * mindTrace s 0 ()) * mindValue s 0 0 () - (-(1 / 2))
      * v)
    ((mindActivity s 1 - 2 * mindTrace s 1 ()) * mindValue s 1 0 () - (-(1 / 4)) * 0)
  linarith

theorem frac_ge {z c : ℝ} (hc : 0 ≤ c) (hz : c ≤ z) : c / (1 + c) ≤ z / (1 + z) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- The high state has strictly larger absolute surprise and gain, and its
complete attended writer for W₀₁ is lower by at least 1/50. -/
theorem resp_pair_compare {sH sL : RespState} (hH : ‖sH - respStart 2‖ ≤ 1 / 1000)
    (hL : ‖sL - respStart 1‖ ≤ 1 / 1000) :
    |respDelta sL| < |respDelta sH| ∧
      1 + |respDelta sL| / (1 + |respDelta sL|) < 1 + |respDelta sH| / (1 + |respDelta sH|) ∧
      assembledDrift respData 0 respPulse sH (.inl (0, 1)) -
        assembledDrift respData 0 respPulse sL (.inl (0, 1)) ≤ -(1 / 50) := by
  have dH := abs_le.mp (respDelta_near (by norm_num) (by norm_num) hH)
  have dL := abs_le.mp (respDelta_near (by norm_num) (by norm_num) hL)
  have zH : 99 / 100 ≤ |respDelta sH| ∧ |respDelta sH| ≤ 101 / 100 := by
    rw [abs_of_neg (by linarith)]; constructor <;> linarith
  have zL : 49 / 100 ≤ |respDelta sL| ∧ |respDelta sL| ≤ 51 / 100 := by
    rw [abs_of_neg (by linarith)]; constructor <;> linarith
  have mH : 99 / 199 ≤ |respDelta sH| / (1 + |respDelta sH|) := by
    have := frac_ge (c := 99 / 100) (by norm_num) zH.1; norm_num at this ⊢; linarith
  have mL : |respDelta sL| / (1 + |respDelta sL|) ≤ 51 / 151 := by
    have := frac_ge (c := |respDelta sL|) (abs_nonneg _) zL.2; norm_num at this ⊢; linarith
  refine ⟨by linarith, by linarith, ?_⟩
  rw [resp_writer, resp_writer]
  have gH := abs_le.mp (respG_near hH)
  have gL := abs_le.mp (respG_near hL)
  have hMH0 : 0 ≤ |respDelta sH| / (1 + |respDelta sH|) := by positivity
  have hML0 : 0 ≤ |respDelta sL| / (1 + |respDelta sL|) := by positivity
  nlinarith

end
end MindFormal.A908NativePairs
