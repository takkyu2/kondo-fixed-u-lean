module

public import Kondo.CubeFreeEnergy
public import Kondo.ThermalFront
public import Kondo.FixedWindow

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

/-- All positive boundary points of the ordered set, including the onset
of zeros and the upper endpoint, are singularities of the joint free
energy. This does not require ordering to be monotone in temperature. -/
theorem cube_fixed_u_transition (g u : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) :
    let O := {t : ℝ | 0 < t ∧ 0 < cubeMagnetization g u t}
    let Z := {t : ℝ | 0 < t ∧ cubeMagnetization g u t = 0}
    let B := {t : ℝ | 0 < t ∧ t ∈ frontier O}
    let F := fun p : ℝ × ℝ => freeBulk g u p.1 p.2
    B ⊆ Set.Icc (g^2/160) (2^59*g^2) ∧ IsCompact B ∧
    IsLeast B (sInf Z) ∧ IsGreatest B (cubeTc g u) ∧
    (∀ t : ℝ, 0 < t → t < sInf Z → 0 < cubeMagnetization g u t) ∧
    (∀ t : ℝ, cubeTc g u < t → cubeMagnetization g u t = 0) ∧
    ∀ t ∈ B, (¬ ContDiffAt ℝ 1 F (t,0)) ∧ (¬ AnalyticAt ℝ F (t,0)) ∧
      (ContinuousAt (cubeMagnetization g u) t ↔ cubeMagnetization g u t = 0) := by
  intro O Z B F
  obtain ⟨_,hx,hy,_⟩ := cube_fixed_u_window u hu hu' g ⟨hg,hl⟩
  have hm : ∀ t : ℝ, 0 < t → t ≤ g^2/160 → 0 < cubeMagnetization g u t :=
    fun t ht ht' => lt_of_lt_of_le (by norm_num) (hx t ht ht')
  obtain ⟨hb,hc,hi,hs,hlo,hhi⟩ := Tiling.thermal_frontier
    (by positivity) (by positivity) (fun _ ht => (Tiling.interval hg.le hu ht).1) hm hy
  refine ⟨hb,hc,hi,hs,hlo,hhi,?_⟩
  intro t ht
  have hh := Tiling.singularity (Tiling.cusp_near hg.le hu ht.2.1)
  exact ⟨hh.1,hh.2,Tiling.magnetic_at_boundary hg.le hu ht.1 ht.2⟩

end Kondo
