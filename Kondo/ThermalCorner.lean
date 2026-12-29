module

public import Kondo.ThermalJoint
public import Kondo.ThermalMixture
public import Kondo.HotTc

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Tiling

variable {g u T : ℝ}

theorem stripe_differentiable (hd :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => freeBulk g u p.1 p.2) (T,0)) :
    DifferentiableAt ℝ (freeBulk g u T) 0 :=
  hd.comp (f:=fun h : ℝ => (T,h)) 0 (differentiableAt_const _ |>.prodMk differentiableAt_id)

theorem cusp_near (hg : 0 ≤ g) (hu : 0 ≤ u)
    (ht : T ∈ closure {t : ℝ | 0 < t ∧ 0 < cubeMagnetization g u t}) :
    ∃ᶠ t in 𝓝 T, ¬ DifferentiableAt ℝ (freeBulk g u t) 0 :=
  (mem_closure_iff_frequently.mp ht).mono fun _ h => (cusp hg hu h.1).mpr h.2

theorem no_smooth_patch
    (hx : ∃ᶠ t in 𝓝 T, ¬ DifferentiableAt ℝ (freeBulk g u t) 0) :
    ¬ ∀ᶠ p in 𝓝 ((T,0) : ℝ × ℝ),
      DifferentiableAt ℝ (fun x : ℝ × ℝ => freeBulk g u x.1 x.2) p := by
  intro he
  have ht : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 T) (𝓝 (T,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  obtain ⟨t,hh,hd⟩ := (hx.and_eventually (ht.eventually he)).exists
  exact hh (stripe_differentiable hd)

theorem singularity
    (hx : ∃ᶠ t in 𝓝 T, ¬ DifferentiableAt ℝ (freeBulk g u t) 0) :
    let F := fun p : ℝ × ℝ => freeBulk g u p.1 p.2
    (¬ ContDiffAt ℝ 1 F (T,0)) ∧ (¬ AnalyticAt ℝ F (T,0)) := by
  intro F
  have hp := no_smooth_patch hx
  constructor
  · intro hc
    exact hp ((hc.eventually (by simp)).mono (fun _ h => h.differentiableAt one_ne_zero))
  intro ha
  exact hp (ha.eventually_analyticAt.mono (fun _ h => h.differentiableAt))

theorem magnetic_at_boundary (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (hf : T ∈ frontier {t : ℝ | 0 < t ∧ 0 < cubeMagnetization g u t}) :
    ContinuousAt (cubeMagnetization g u) T ↔ cubeMagnetization g u T = 0 := by
  refine ⟨fun hc => ?_,magnetic_continuous hg hu ht⟩
  by_contra hn
  have he := hc.eventually (lt_mem_nhds (lt_of_le_of_ne (interval hg hu ht).1 (Ne.symm hn)))
  exact hf.2 (mem_interior_iff_mem_nhds.mpr (inter_mem (lt_mem_nhds ht) he))

end Tiling

end Kondo
