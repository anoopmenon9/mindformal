import MindFormal.Tools.A595Carried.OmissionScale
import MindFormal.Tools.A595Carried.OmissionBlocks

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.OmissionScale
noncomputable section
open Set Filter Topology

structure SmallChoice (N : ℕ) (κ c R : ℝ) : Prop where
  R_pos : 0 < R
  m_lt_one : gain R < 1
  K_small : relation (11*N) R < 1/8
  target_small : 4*relation (11*N) R+(gain R)^2 < 1/12
  loss_small : 3*relation (11*N) R*horizon (11*N) R < κ/2
  tail_small : tail R/gain R < κ/64
  read_small : readPoly (gain R) (relation (11*N) R) (tail R) (gap N R) (11*N)/gain R < κ/64
  write_small : writePoly (gain R) (relation (11*N) R) (tail R) (gap N R) (11*N)/(gain R)^2 <
    κ*c/(64*(11*N))
  blocks : ∀ k : Fin N,
    c/2 < -OmissionLeading.blockNet (1/2) k ((gain R)^2) ∧
      c/2 < OmissionLeading.blockNet (9/10) k ((gain R)^2)

/-- Finitely many strict leading margins and the distinct read/write
scales can be met by one finite, strictly positive gain and gap choice. -/
theorem exists_small_choice (N : ℕ) (hN : 0 < N) {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hblock : ∀ k : Fin N,
      c ≤ -OmissionLeading.blockNet (1/2) k 0 ∧ c ≤ OmissionLeading.blockNet (9/10) k 0) :
    ∃ R : ℝ, SmallChoice N κ c R := by
  have hNR : (0 : ℝ)<N := by exact_mod_cast hN
  have hγ := gain_limit.pow 2
  simp only [zero_pow (by decide : 2≠0)] at hγ
  have hb : ∀ᶠ R : ℝ in atTop, ∀ k : Fin N,
      c/2 < -OmissionLeading.blockNet (1/2) k ((gain R)^2) ∧
        c/2 < OmissionLeading.blockNet (9/10) k ((gain R)^2) := by
    apply eventually_all.mpr
    intro k
    have h0 := (((OmissionLeading.block_continuous (1/2) k).tendsto 0).comp hγ).neg
    have h1 := ((OmissionLeading.block_continuous (9/10) k).tendsto 0).comp hγ
    have hh0 : c/2 < -OmissionLeading.blockNet (1/2) k 0 := by linarith [(hblock k).1]
    have hh1 : c/2 < OmissionLeading.blockNet (9/10) k 0 := by linarith [(hblock k).2]
    exact (h0.eventually (Ioi_mem_nhds hh0)).and (h1.eventually (Ioi_mem_nhds hh1))
  have hK := relation_limit (11*N)
  have htarg := (hK.const_mul 4).add hγ
  simp only [mul_zero,add_zero] at htarg
  have hloss := (relation_horizon_limit (11*N)).const_mul 3
  simp only [mul_zero] at hloss
  have hpoly : (0 : ℝ)<κ*c/(64*(11*N)) := by positivity
  have he : ∀ᶠ R : ℝ in atTop, SmallChoice N κ c R := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      gain_limit.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ)<1)),
      hK.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ)<1/8)),
      htarg.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ)<1/12)),
      hloss.eventually (Iio_mem_nhds (by linarith : (0 : ℝ)<κ/2)),
      tail_ratio_limit.eventually (Iio_mem_nhds (by linarith : (0 : ℝ)<κ/64)),
      (read_ratio_limit N (11*N)).eventually (Iio_mem_nhds (by linarith : (0 : ℝ)<κ/64)),
      (write_ratio_limit N (11*N)).eventually (Iio_mem_nhds hpoly),hb]
      with R hR hm hKs ht hl hd hr hw hbs
    refine ⟨hR,hm,hKs,ht,?_,hd,hr,hw,hbs⟩
    simpa only [mul_assoc] using hl
  exact he.exists

end
end MindFormal.A595Carried.OmissionScale
