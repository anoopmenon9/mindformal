import MindFormal.Tools.A695LogicPaper.StableScalarCost
import MindFormal.Run.NativeWriterKernel
import MindFormal.Run.A695LogicPaper.TC7WriteEnvelope

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def columnWeight (j k : Fin N) : ℝ := if k=j then 1 else 0

def columnForcing (G : PhysicalGlobalData N n T Λ) (i j : Fin N) (t : ℝ) : ℝ :=
  ProjectedHistory.forcing G i (columnWeight j) t

@[simp] theorem column_row (G : PhysicalGlobalData N n T Λ) (i j : Fin N) (t : ℝ) :
    ProjectedHistory.row G i (columnWeight j) t=G.W t i j := by
  simp [ProjectedHistory.row,columnWeight,ite_mul]

@[simp] theorem column_noise (G : PhysicalGlobalData N n T Λ) (i j : Fin N) (t : ℝ) :
    ProjectedHistory.noise G i (columnWeight j) t=G.driver t.toNNReal (.inl (i,j)) := by
  simp [ProjectedHistory.noise,columnWeight,ite_mul]

theorem columnForcing_eq (G : PhysicalGlobalData N n T Λ) (i j : Fin N) (t : ℝ) :
    columnForcing G i j t=G.gain t*((1-G.data.β)*actualError G i t+G.data.β*G.x t i)*
      G.p t j := by
  simp [columnForcing,ProjectedHistory.forcing,columnWeight,ite_mul]

private theorem shifted_integrable {f : ℝ → ℝ} {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 (a+t)) :
    IntervalIntegrable (fun s ↦ f (a+s)) volume 0 t := by
  have hsub : IntervalIntegrable f volume a (a+t) := hf.mono_set (by
    rw [uIcc_of_le (le_add_of_nonneg_right ht),uIcc_of_le (add_nonneg ha ht)]
    exact Icc_subset_Icc ha le_rfl)
  simpa only [sub_self,add_sub_cancel_left] using hsub.comp_add_left a

/-- The later phase has the same coefficient row and original innovation;
its stable loss is the binding loss of the complete projected writer. -/
theorem native_column_kernel (G : PhysicalGlobalData N n T Λ) (i j : Fin N)
    {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    let μ := fun s ↦ ProjectedHistory.loss G i (a+s)
    let F := fun s ↦ columnForcing G i j (a+s)
    let ξ := fun s ↦ G.driver (a+s).toNNReal (.inl (i,j))-
      G.driver a.toNNReal (.inl (i,j))
    G.W (a+t) i j=doseRetention μ t*G.W a i j+
      (∫ s in (0 : ℝ)..t,doseKernel μ t s*F s)+
        (ξ t-∫ s in (0 : ℝ)..t,doseKernel μ t s*μ s*ξ s) := by
  simpa only [columnForcing,column_row,column_noise] using
    ProjectedHistory.exposure_history_between G i (columnWeight j) ha ht

/-- All prediction and binding forcing terms are retained in the column
bill; the high instruction load enters only its receiver's own row. -/
theorem native_column_forcing_bound (G : PhysicalGlobalData 6 n T Λ)
    (i j : Fin 6) (l : Λ) {s m E M : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hβ : G.data.β=(1/2 : ℝ)) (hgain : G.gain s=m)
    (hpresence : G.p s j=mindTrace (G.state s) j l)
    (hx : ∀ k,G.x s k ≤ 2) (hW : ∀ k,|G.W s i k| ≤ M)
    (he : |G.data.drive (G.input s i) (G.pulse s i) (mindValue (G.state s) i)| ≤ E) :
    |columnForcing G i j s| ≤ m*(E+12*M+2)*mindTrace (G.state s) j l := by
  have hx0 : ∀ k,0 ≤ G.x s k := (G.realPath s).property.1
  have hr0 : 0 ≤ mindTrace (G.state s) j l := (G.realPath s).property.2 j l
  have hsum : ∑ k,G.x s k ≤ (12 : ℝ) := calc
    _ ≤ ∑ _ : Fin 6,(2 : ℝ) := Finset.sum_le_sum fun k _ ↦ hx k
    _ = _ := by norm_num
  have hp := row_prediction_bound (G.W s i) (G.x s) hM hW hx0 hsum
  have hE : 0 ≤ E := (abs_nonneg _).trans he
  have herr : |actualError G i s| ≤ E+12*M := by
    unfold actualError
    change |G.data.drive (G.input s i) (G.pulse s i) (mindValue (G.state s) i)-
      ∑ k,G.W s i k*G.x s k| ≤ E+12*M
    exact (abs_sub _ _).trans (by linarith [add_le_add he hp])
  have hmid : |(1-(1/2 : ℝ))*actualError G i s+(1/2 : ℝ)*G.x s i| ≤ E+12*M+2 := by
    have ht := abs_add_le ((1-(1/2 : ℝ))*actualError G i s) ((1/2 : ℝ)*G.x s i)
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ 1-(1/2 : ℝ)),
      abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ)),abs_of_nonneg (hx0 i)] at ht
    nlinarith [hx i]
  rw [columnForcing_eq,hgain,hβ,hpresence,abs_mul,abs_mul,abs_of_nonneg hm,
    abs_of_nonneg hr0]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid hm) hr0

/-- The undamped full forcing occupation bounds a later native column.
There is no restarted source, frozen coefficient, or assumed noisy mean. -/
theorem native_column_absolute_bill (G : PhysicalGlobalData N n T Λ)
    (i j : Fin N) {a t m b : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hm : 0 ≤ m)
    (hβ : 0 ≤ G.data.β) (hgain : ∀ s,G.gain s=m)
    (hnoise : ∀ s∈Icc (0 : ℝ) (a+t),|G.driver s.toNNReal (.inl (i,j))| ≤ b) :
    |G.W (a+t) i j| ≤ |G.W a i j|+
      (∫ s in a..(a+t),|columnForcing G i j s|)+4*b := by
  let μ := fun s ↦ ProjectedHistory.loss G i (a+s)
  let F := fun s ↦ columnForcing G i j (a+s)
  let ξ := fun s ↦ G.driver (a+s).toNNReal (.inl (i,j))-
    G.driver a.toNNReal (.inl (i,j))
  have hμ := shifted_integrable ha ht (ProjectedHistory.loss_integrable G i (add_nonneg ha ht))
  have hF := shifted_integrable ha ht
    (ProjectedHistory.forcing_integrable G i (columnWeight j) (add_nonneg ha ht))
  have hμ0 (s : ℝ) (_ : s∈Icc (0 : ℝ) t) : 0 ≤ μ s := by
    have hx := (G.realPath (a+s)).property.1 i
    change 0 ≤ G.gain (a+s)*(G.data.β*G.x (a+s) i)
    rw [hgain]
    exact mul_nonneg hm (mul_nonneg hβ hx)
  have hξ : Continuous ξ := by dsimp only [ξ]; fun_prop
  have hn (s : ℝ) (hs : s∈Icc (0 : ℝ) t) : |ξ s| ≤ 2*b := by
    exact (abs_sub _ _).trans (by
      linarith [hnoise (a+s) ⟨by linarith [hs.1],by linarith [hs.2]⟩,
        hnoise a ⟨ha,by linarith⟩])
  have h := stable_scalar_bound ht hμ hμ0 hF hξ.continuousOn hn
    (native_column_kernel G i j ha ht)
  have hshift := intervalIntegral.integral_comp_add_left
    (fun s ↦ |columnForcing G i j s|) a (a:=0) (b:=t)
  simp only [add_zero] at hshift
  change |G.W (a+t) i j| ≤ |G.W a i j|+
    (∫ s in (0 : ℝ)..t,|columnForcing G i j (a+s)|)+2*(2*b) at h
  rw [hshift] at h
  convert h using 1
  ring

/-- A coefficient movement pays both the complete projected forcing and
the loss of its entering coefficient, with its original noise increment. -/
theorem native_column_movement_bill (G : PhysicalGlobalData N n T Λ)
    (i j : Fin N) {a t m b : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hm : 0 ≤ m)
    (hβ : 0 ≤ G.data.β) (hgain : ∀ s,G.gain s=m)
    (hnoise : ∀ s∈Icc (0 : ℝ) (a+t),|G.driver s.toNNReal (.inl (i,j))| ≤ b) :
    |G.W (a+t) i j-G.W a i j| ≤ 
      (∫ s in a..(a+t),|columnForcing G i j s-ProjectedHistory.loss G i s*G.W a i j|)+
        4*b := by
  let μ := fun s ↦ ProjectedHistory.loss G i (a+s)
  let F := fun s ↦ columnForcing G i j (a+s)
  let ξ := fun s ↦ G.driver (a+s).toNNReal (.inl (i,j))-
    G.driver a.toNNReal (.inl (i,j))
  have hμ := shifted_integrable ha ht (ProjectedHistory.loss_integrable G i (add_nonneg ha ht))
  have hF := shifted_integrable ha ht
    (ProjectedHistory.forcing_integrable G i (columnWeight j) (add_nonneg ha ht))
  have hμ0 (s : ℝ) (_ : s∈Icc (0 : ℝ) t) : 0 ≤ μ s := by
    have hx := (G.realPath (a+s)).property.1 i
    change 0 ≤ G.gain (a+s)*(G.data.β*G.x (a+s) i)
    rw [hgain]
    exact mul_nonneg hm (mul_nonneg hβ hx)
  have hξ : Continuous ξ := by dsimp only [ξ]; fun_prop
  have hn (s : ℝ) (hs : s∈Icc (0 : ℝ) t) : |ξ s| ≤ 2*b := by
    exact (abs_sub _ _).trans (by
      linarith [hnoise (a+s) ⟨by linarith [hs.1],by linarith [hs.2]⟩,
        hnoise a ⟨ha,by linarith⟩])
  have h := stable_scalar_movement ht hμ hμ0 hF hξ.continuousOn hn
    (native_column_kernel G i j ha ht)
  have hshift := intervalIntegral.integral_comp_add_left
    (fun s ↦ |columnForcing G i j s-ProjectedHistory.loss G i s*G.W a i j|)
    a (a:=0) (b:=t)
  simp only [add_zero] at hshift
  change |G.W (a+t) i j-G.W a i j| ≤
    (∫ s in (0 : ℝ)..t,|columnForcing G i j (a+s)-
      ProjectedHistory.loss G i (a+s)*G.W a i j|)+2*(2*b) at h
  rw [hshift] at h
  convert h using 1
  ring

end
end MindFormal.A695LogicPaper.TC7
