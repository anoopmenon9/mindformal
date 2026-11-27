import MindFormal.Chapters.Ch11.A630PaperPrograms.TM2.RowCoefficients
import MindFormal.Tools.A595Paper.RowComparison
import MindFormal.Run.RestartedActivity

set_option linter.style.header false

/-!
CR0's complete incoming-row comparison on the actual continuing path.
The only provisional state bounds below are the activity bounds. There is
no supplied relation-row enclosure. The cumulative innovation is subtracted
before comparison and added back exactly once; neither values nor gain are
held fixed, and no relation boundary regulator is introduced.
-/
namespace MindFormal.A630TM2
noncomputable section
open Set MeasureTheory A595Paper
open scoped BigOperators
open Logic.L82.Paper

/-- Under the provisional activity box, every entry of an actual row has
the printed CR0.4 envelope. Its own complete operator and innovation appear
in the integral equation used by the comparison. -/
theorem actual_row_envelope_from {N : ℕ} (P : Parameters N)
    (G : PhysicalGlobalData N 2 Unit Unit) (hdata : G.data = P.mind.drift)
    {a H K : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H) (hK : 0 < K)
    (hχ : P.χ ≤ 1 / (1024 * (N : ℝ)))
    (hc : P.c ≤ activityRoom N / (16 * N))
    (hforcing : P.c ≤ K * rowDecayRoom N / (256 * N))
    (hinput : ∀ t ∈ Icc 0 H, ∀ i, G.input (a + t) i ∈ Icc (0 : ℝ) 1)
    (hx : ∀ t ∈ Icc 0 H, ∀ i, G.x (a + t) i ∈ Icc (activityRoom N) 2)
    (hstart : ∀ i j, |G.W a i j| ≤ K)
    (hnoise : ∀ t ∈ Icc 0 H, ∀ i j,
      |G.driver (a + t).toNNReal (.inl (i, j)) - G.driver a.toNNReal (.inl (i, j))| ≤
        relationNoiseRoom N K) :
    ∀ t ∈ Icc 0 H, ∀ i j, |G.W (a + t) i j| ≤ rowEnvelope K (rowDecayRoom N) t := by
  have hN : (4 : ℝ) ≤ N := by exact_mod_cast P.size
  let : NeZero N := ⟨by have := P.size; omega⟩
  have hb := relation_noise_room_positive hN hK
  have hd := (decay_room_bounds hN).1
  have hcoeff := actual_row_coefficients P G hdata hχ hc
  intro t ht i
  let ξ : ℝ → Fin N → ℝ := fun s j ↦
    G.driver (a + s).toNNReal (.inl (i, j)) - G.driver a.toNNReal (.inl (i, j))
  let z : ℝ → Fin N → ℝ := fun s j ↦ G.W (a + s) i j - ξ s j
  let f : ℝ → Fin N → ℝ := fun s j ↦
    assembledDrift G.data (G.input (a + s)) (G.pulse (a + s)) (G.state (a + s)) (.inl (i, j))
  let A : ℝ → Fin N → Fin N → ℝ := fun s ↦
    rowEntry (actualGain G (a + s)) (G.x (a + s) i)
      (fun k ↦ actualPresence G k (a + s)) (G.x (a + s))
  let b : ℝ → Fin N → ℝ := fun s j ↦
    rowSource (actualGain G (a + s)) (G.x (a + s) i)
      (G.data.drive (G.input (a + s) i) (G.pulse (a + s) i) (mindValue (G.state (a + s)) i))
      (fun k ↦ actualPresence G k (a + s)) j - (∑ k, A s j k * ξ s k)
  let F := 6 * P.c * N + 3 * relationNoiseRoom N K
  have hF : 0 ≤ F := add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) P.c_pos.le) (Nat.cast_nonneg N))
    (mul_nonneg (by norm_num) hb.le)
  have hf : IntervalIntegrable f volume 0 H := by
    have hwhole : IntervalIntegrable (fun u j ↦
        assembledDrift G.data (G.input u) (G.pulse u) (G.state u) (.inl (i, j)))
        volume a (a + H) := by
      constructor
      · exact integrable_pi_iff.mpr fun j ↦
          (physicalGlobal_drift_coordinate_integrable G (.inl (i, j)) ha
            (by linarith : a ≤ a + H)).1
      · exact integrable_pi_iff.mpr fun j ↦
          (physicalGlobal_drift_coordinate_integrable G (.inl (i, j)) ha
            (by linarith : a ≤ a + H)).2
    simpa only [sub_self, add_sub_cancel_left] using hwhole.comp_add_left a
  have hz : ∀ s ∈ Icc 0 H, z s = z 0 + ∫ u in (0 : ℝ)..s, f u := by
    intro s hs
    have hfs := hf.mono_set (show uIcc 0 s ⊆ uIcc 0 H by
      rw [uIcc_of_le hs.1, uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl hs.2)
    funext j
    have hi := (ContinuousLinearMap.proj j : (Fin N → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm hfs
    change (∫ u in (0 : ℝ)..s, f u j) = (∫ u in (0 : ℝ)..s, f u) j at hi
    have he := physicalGlobal_increment G (.inl (i, j)) rfl ha
      (by linarith [hs.1] : a ≤ a + s)
    change G.W (a + s) i j - G.W a i j =
      (∫ u in a..(a + s),
        assembledDrift G.data (G.input u) (G.pulse u) (G.state u) (.inl (i, j))) +
      (G.driver (a + s).toNNReal (.inl (i, j)) - G.driver a.toNNReal (.inl (i, j))) at he
    change z s j = z 0 j + (∫ u in (0 : ℝ)..s, f u) j
    rw [← hi]
    dsimp only [f]
    rw [intervalIntegral.integral_comp_add_left (fun u ↦
      assembledDrift G.data (G.input u) (G.pulse u) (G.state u) (.inl (i, j))), add_zero]
    dsimp only [z, ξ, add_zero]
    simp only [add_zero, sub_self, sub_zero]
    linarith
  have hrhs : ∀ s ∈ Icc 0 H, ∀ j, f s j = b s j - ∑ k, A s j k * z s k := by
    intro s _ j
    dsimp [f]
    rw [actual_full_row_operator P G hdata]
    dsimp [b, A, z]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hsource : ∀ s ∈ Icc 0 H, ‖b s‖ ≤ F := by
    intro s hs
    have hξ : ‖ξ s‖ ≤ relationNoiseRoom N K :=
      (pi_norm_le_iff_of_nonneg hb.le).mpr fun j ↦ by
        simpa only [ξ, Real.norm_eq_abs] using hnoise s hs i j
    have hA : ‖fun j ↦ ∑ k, A s j k * ξ s k‖ ≤ 3 * relationNoiseRoom N K :=
      (row_operator_bound (A s) (ξ s) (by norm_num)
        (fun j ↦ (hcoeff (a + s) (hinput s hs) (hx s hs) i j).2.1.le)).trans
        (mul_le_mul_of_nonneg_left hξ (by norm_num))
    apply (pi_norm_le_iff_of_nonneg hF).mpr
    intro j
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add
      (hcoeff (a + s) (hinput s hs) (hx s hs) i j).1
      (by simpa only [Real.norm_eq_abs] using
        (norm_le_pi_norm (fun j ↦ ∑ k, A s j k * ξ s k) j).trans hA))
  have hrows : ∀ s ∈ Icc 0 H, ∀ j, (∑ k, |A s j k|) ≤ 3 := by
    intro s hs j
    exact (hcoeff (a + s) (hinput s hs) (hx s hs) i j).2.1.le
  have hupper : ∀ s ∈ Icc 0 H, ∀ j, A s j j ≤ 3 := by
    intro s hs j
    exact (le_abs_self _).trans ((Finset.single_le_sum (fun k _ ↦ abs_nonneg (A s j k))
      (Finset.mem_univ j)).trans (hrows s hs j))
  have hdiag : ∀ s ∈ Icc 0 H, ∀ j,
      rowDecayRoom N ≤ A s j j - ∑ k ∈ Finset.univ.erase j, |A s j k| := by
    intro s hs j
    exact (hcoeff (a + s) (hinput s hs) (hx s hs) i j).2.2.le
  have hzc : Continuous z := by
    change Continuous (fun s j ↦ G.W (a + s) i j -
      (G.driver (a + s).toNNReal (.inl (i, j)) - G.driver a.toNNReal (.inl (i, j))))
    unfold PhysicalGlobalData.W mindRelation
    fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hzc.continuousOn
  have hM : ∀ s ∈ Icc 0 H, ‖f s‖ ≤ F + 3 * C := by
    intro s hs
    have he : f s = b s - (fun j ↦ ∑ k, A s j k * z s k) := funext (hrhs s hs)
    rw [he]
    calc
      _ ≤ ‖b s‖ + ‖fun j ↦ ∑ k, A s j k * z s k‖ := norm_sub_le _ _
      _ ≤ F + 3 * ‖z s‖ := add_le_add (hsource s hs)
        (row_operator_bound (A s) (z s) (by norm_num) (hrows s hs))
      _ ≤ _ := by linarith [hC s hs]
  have hz0 : ‖z 0‖ ≤ K := by
    apply (pi_norm_le_iff_of_nonneg hK.le).mpr
    intro j
    simpa [z, ξ, Real.norm_eq_abs] using hstart i j
  have hgr := row_integral_comparison hH z f hf hz hM A b hrhs hsource hupper hdiag hz0 t ht
  have hformula : gronwallBound K (-rowDecayRoom N) F t =
      K * Real.exp (-rowDecayRoom N * t) +
        F / rowDecayRoom N * (1 - Real.exp (-rowDecayRoom N * t)) := by
    rw [gronwallBound_of_K_ne_0 (neg_ne_zero.mpr hd.ne')]
    rw [div_neg]
    ring
  rw [hformula] at hgr
  have hratio : F / rowDecayRoom N ≤ 9 * K / 128 := full_forcing_ratio hN hK hforcing
  have hexp : 0 ≤ 1 - Real.exp (-rowDecayRoom N * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
  intro j
  have hzj : |z t j| ≤ ‖z t‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (z t) j
  have hadd : |G.W (a + t) i j| ≤ |z t j| + |ξ t j| := by
    have he : G.W (a + t) i j = z t j + ξ t j := by dsimp [z]; ring
    rw [he]
    exact abs_add_le _ _
  have hratio' := mul_le_mul_of_nonneg_right hratio hexp
  dsimp [rowEnvelope, relationNoiseRoom] at *
  have hnt := hnoise t ht i j
  change |ξ t j| ≤ _ at hnt
  linarith

/-- The single fixed CR0 parameter choice works after every nonnegative
cut of the original run. Its entering state and driver increments are carried. -/
theorem fixed_row_envelope_from (n : ℕ) (G : PhysicalGlobalData (n + 4) 2 Unit Unit)
    (hdata : G.data = (fixedParameters n).mind.drift)
    {a H : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H)
    (hinput : ∀ t ∈ Icc 0 H, ∀ i, G.input (a + t) i ∈ Icc (0 : ℝ) 1)
    (hx : ∀ t ∈ Icc 0 H, ∀ i, G.x (a + t) i ∈ Icc (activityRoom (n + 4)) 2)
    (hstart : ∀ i j, |G.W a i j| ≤ preparedRowRadius n)
    (hnoise : ∀ t ∈ Icc 0 H, ∀ i j,
      |G.driver (a + t).toNNReal (.inl (i, j)) - G.driver a.toNNReal (.inl (i, j))| ≤
        relationNoiseRoom (n + 4) (preparedRowRadius n)) :
    ∀ t ∈ Icc 0 H, ∀ i j,
      |G.W (a + t) i j| ≤ rowEnvelope (preparedRowRadius n) (rowDecayRoom (n + 4)) t := by
  have hχ : (fixedParameters n).χ ≤ 1 / (1024 * (↑(n + 4) : ℝ)) := by
    simpa only [fixedParameters, Nat.cast_add, Nat.cast_ofNat] using
      (prepared_read_scale_bounds n).2
  have hc : (fixedParameters n).c ≤ activityRoom ↑(n + 4) / (16 * ↑(n + 4)) := by
    simpa only [fixedParameters, Nat.cast_add, Nat.cast_ofNat] using
      (prepared_presence_bounds n).2.1
  have hf : (fixedParameters n).c ≤
      preparedRowRadius n * rowDecayRoom ↑(n + 4) / (256 * ↑(n + 4)) := by
    simpa only [fixedParameters, Nat.cast_add, Nat.cast_ofNat] using
      (prepared_presence_bounds n).2.2
  simpa only [Nat.cast_add, Nat.cast_ofNat] using actual_row_envelope_from (fixedParameters n)
    G hdata ha hH (prepared_radius_positive n) hχ hc hf hinput
    (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hx) hstart
    (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hnoise)

end
end MindFormal.A630TM2
