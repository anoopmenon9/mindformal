import MindFormal.Example.LeadConfidence.FamilyBounds
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.LeadConfidence
noncomputable section
open Set
open scoped BigOperators NNReal

/-- Full vector surprise, including the changing presence and the discounted
whole value bank, is uniformly small with the auxiliary parameter. -/
theorem family_residual_bound {υ ρ : ℚ} (hυ : 0<υ) (hρ : 0<ρ)
    {d W v : ℝ}
    (s : MindState (Fin 6) 2 Unit Unit) (box : InCorridorBox 0 2 2 W v s)
    (t : ℝ) (history : FiniteActionHistory (Fin 6)) (b : Fin 2) :
    |assembledResidual (familyMind hυ hρ).drift (input d ρ t history) s () b| ≤
      2*(ρ:ℝ)+24*(ρ:ℝ)*v := by
  have hρr : 0<(ρ:ℝ) := by exact_mod_cast hρ
  have hp (i : Fin 6) := family_presence hυ hρ (mindTrace s i) (fun l ↦ (box.2.1 i l).1)
  have hpres (i : Fin 6) : |(familyMind hυ hρ).drift.presence (mindTrace s i)| ≤ 2*(ρ:ℝ) := by
    rw [(hp i).1,abs_mul,abs_of_pos hρr,abs_of_nonneg (box.2.1 i ()).1]
    nlinarith [(box.2.1 i ()).2]
  have hrate (i : Fin 6) : |assembledPresenceRate (familyMind hυ hρ).drift s i| ≤ 2*(ρ:ℝ) := by
    simp only [assembledPresenceRate,Fintype.sum_unique,(hp i).2.2]
    have hone : (familyMind hυ hρ).drift.rate ()=1 := by
      norm_num [familyMind,nonlinearMind,RationalMind.toInstance,table,EquationInstance.drift]
    rw [hone]
    change |(ρ:ℝ)*1*(mindActivity s i-mindTrace s i ())| ≤ _
    rw [mul_one,abs_mul,abs_of_pos hρr]
    have hh : |mindActivity s i-mindTrace s i ()| ≤ 2 := abs_le.mpr
      ⟨by linarith [(box.1 i).1,(box.2.1 i ()).2],by linarith [(box.1 i).2,(box.2.1 i ()).1]⟩
    nlinarith
  have hr : |(familyMind hυ hρ).drift.reward (input d ρ t history) b| ≤ 2*(ρ:ℝ) := by
    rw [family_reward]
    have hh := input_difference hρr.le d t history (if b=0 then 4 else 5)
    have hz : baseline d (if b=0 then (4:Fin 6) else 5)=0 := by split_ifs <;> norm_num [baseline]
    simpa only [hz,sub_zero] using hh
  have hs := TaskPreparations.sum_bound
    (fun i ↦ (assembledPresenceRate (familyMind hυ hρ).drift s i-
      (familyMind hυ hρ).drift.presence (mindTrace s i)/(familyMind hυ hρ).drift.τ ()) * mindValue s i b ())
    (A := 4*(ρ:ℝ)*v) (fun i ↦ by
      have htau : (familyMind hυ hρ).drift.τ ()=1 := by
        norm_num [familyMind,nonlinearMind,RationalMind.toInstance,table,TaskPreparations.data,EquationInstance.drift]
      rw [htau,div_one,abs_mul]
      have hh := (abs_sub _ _).trans (add_le_add (hrate i) (hpres i))
      have hv' : |mindValue s i b ()| ≤ v := by simpa [mindValue] using box.2.2.2 i b ()
      apply (mul_le_mul hh hv' (abs_nonneg _) (by positivity)).trans
      ring_nf; rfl)
  have hh := (abs_add_le _ _).trans (add_le_add hr hs)
  change |assembledResidual (familyMind hυ hρ).drift (input d ρ t history) s () b| ≤ _ at hh
  norm_num only [Nat.cast_ofNat] at hh
  nlinarith

/-- The source structural coefficient formula evaluated on the entire box. -/
theorem family_relation_bound {υ ρ : ℚ} (hυ : 0<υ) (hρ : 0<ρ)
    {d W v : ℝ} (hd : |d|<3/5) (hW : 0 ≤ W)
    (s : MindState (Fin 6) 2 Unit Unit) (box : InCorridorBox 0 2 2 W v s)
    (t : ℝ) (history : FiniteActionHistory (Fin 6)) (q : Fin 6 → ℝ)
    (hq : ∀ i, q i ∈ ({0,1}:Set ℝ)) (i j : Fin 6) :
    |assembledDrift (familyMind hυ hρ).drift (input d ρ t history) q s (.inl (i,j))| ≤
      2*(ρ:ℝ)*(5*(ρ:ℝ)+7*(ρ:ℝ)^2+12*(ρ:ℝ)*W+W) := by
  have hρr : 0<(ρ:ℝ) := by exact_mod_cast hρ
  have hp (i : Fin 6) : |(familyMind hυ hρ).drift.presence (mindTrace s i)| ≤ 2*(ρ:ℝ) := by
    rw [(family_presence hυ hρ _ (fun l ↦ (box.2.1 i l).1)).1,abs_mul,abs_of_pos hρr,
      abs_of_nonneg (box.2.1 i ()).1]
    nlinarith [(box.2.1 i ()).2]
  have hh := structural_writer_bound (e := 3+7*(ρ:ℝ)) (M := 2*(ρ:ℝ))
    (familyMind hυ hρ).drift s (input d ρ t history) q
    (by positivity : 0 ≤ 2*(ρ:ℝ)) hW (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num [familyMind,nonlinearMind,RationalMind.toInstance,table,TaskPreparations.data,EquationInstance.drift]) hp
    (fun k ↦ by rw [abs_of_nonneg (box.1 k).1]; exact (box.1 k).2)
    (fun i j ↦ by simpa [mindRelation] using box.2.2.1 i j)
    (fun k ↦ by
      have hu := input_bounds hd hρr.le t history k
      have hd' := PageFamily.drive_bounds hρr.le hu.1 (hq k) (mindValue s k)
      change |PageFamily.drive _ _ _ _| ≤ 3+7*(ρ:ℝ)
      rw [abs_of_nonneg (hu.1.trans hd'.1)]
      linarith [hd'.2,hu.2])
    (by
      have hg := PageFamily.gain_bounds hρr (fun τ b ↦ |assembledResidual (familyMind hυ hρ).drift
        (input d ρ t history) s τ b|) (fun _ _ ↦ abs_nonneg _)
      change |PageFamily.gain (ρ:ℝ) (fun τ b ↦ |assembledResidual (familyMind hυ hρ).drift
        (input d ρ t history) s τ b|)| ≤ 2*(ρ:ℝ)
      rw [abs_of_pos (hρr.trans_le hg.1)]
      exact hg.2.le) i j
  have hβ : (familyMind hυ hρ).drift.β=1/2 := by
    norm_num [familyMind,nonlinearMind,RationalMind.toInstance,table,TaskPreparations.data,EquationInstance.drift]
  rw [hβ] at hh
  convert hh using 1 ; push_cast ; ring

/-- Both value kinds retain their own unequal rate and the whole response. -/
theorem family_value_bound {υ ρ : ℚ} (hυ : 0<υ) (hρ : 0<ρ)
    {d W v : ℝ}
    (s : MindState (Fin 6) 2 Unit Unit) (box : InCorridorBox 0 2 2 W v s)
    (t : ℝ) (history : FiniteActionHistory (Fin 6)) (q : Fin 6 → ℝ)
    (i : Fin 6) (b : Fin 2) :
    |assembledDrift (familyMind hυ hρ).drift (input d ρ t history) q s (.inr (.inr (.inl (i,b,()))))| ≤
      8*(ρ:ℝ)^3+96*(ρ:ℝ)^3*v := by
  have hρr : 0<(ρ:ℝ) := by exact_mod_cast hρ
  have hp : |(familyMind hυ hρ).drift.presence (mindTrace s i)| ≤ 2*(ρ:ℝ) := by
    rw [(family_presence hυ hρ _ (fun l ↦ (box.2.1 i l).1)).1,abs_mul,abs_of_pos hρr,
      abs_of_nonneg (box.2.1 i ()).1]
    nlinarith [(box.2.1 i ()).2]
  have heta : |(familyMind hυ hρ).drift.η b| ≤ 2*(ρ:ℝ) := by
    change |((if b=0 then ρ else 2*ρ : ℚ):ℝ)| ≤ _
    split_ifs <;> push_cast <;> rw [abs_of_nonneg (by positivity)] ; linarith
  have hresponse : ∀ z, (familyMind hυ hρ).drift.response z b=z b := by
    intro z
    change (∑ k : Fin 2,((if b=k then 1 else 0 : ℚ):ℝ)*z k)=z b
    fin_cases b <;> simp
  change |(_ * _)*_| ≤ _
  rw [abs_mul,abs_mul,hresponse]
  have hh := mul_le_mul (mul_le_mul hp heta (abs_nonneg _) (by positivity))
    (family_residual_bound (d := d) hυ hρ s box t history b) (abs_nonneg _) (by positivity)
  convert hh using 1 ; ring

end
end MindFormal.LeadConfidence
