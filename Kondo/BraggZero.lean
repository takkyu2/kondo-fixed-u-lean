module

public import Kondo.BraggSector
public import Kondo.BraggMass
public import Kondo.FixedWindow

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bragg

open Kondo.Cubic Kondo.DOS

variable {m : ℕ} {s : Finset (Cube m)} {d a g u T : ℝ}

variable {ω : Op (Cube m) →ₗ[ℝ] ℝ}

theorem cool_cube (hg : 0 < g) (hu : 0 ≤ u)
    (hw : Ground (H (ordering _) (cubeJ m) g u) ω) (X : Op (Cube m)) :
    Tendsto (fun t => state m g u t X) (𝓝[>] (0:ℝ)) (𝓝 (ω X)) :=
  cool (H_trans _ _ _ _ cube_symm) (cube_finite m g u hg hu) hw X

theorem mass_limit (hg : 0 < g) (hu : 0 ≤ u)
    (hw : Ground (H (ordering _) (cubeJ m) g u) ω) :
    Tendsto (fun t => mass (state m g u t)) (𝓝[>] (0:ℝ)) (𝓝 (mass ω)) :=
  (cool_cube hg hu hw (M cubeColor * M cubeColor)).div_const _

theorem column_limit (hg : 0 < g) (hu : 0 ≤ u)
    (hw : Ground (H (ordering _) (cubeJ m) g u) ω) (i j : Cube m) :
    Tendsto (fun t => column (state m g u t) j i) (𝓝[>] (0:ℝ)) (𝓝 (column ω j i)) := by
  have he {V : Type} [Fintype V] {σ : ℝ → Op V →ₗ[ℝ] ℝ} {ρ : Op V →ₗ[ℝ] ℝ}
      (h : ∀ X, Tendsto (fun t => σ t X) (𝓝[>] (0:ℝ)) (𝓝 (ρ X))) (x y : V) :
      Tendsto (fun t => zz (σ t) x y) (𝓝[>] (0:ℝ)) (𝓝 (zz ρ x y)) :=
    h (atSite x locZ * atSite y locZ)
  exact (he (σ:=state m g u) (cool_cube hg hu hw) i j).const_mul _

theorem ground_order (hg : 0 < g) (hu : 0 ≤ u)
    (hc : ∀ t : ℝ, 0 < t → t ≤ g^2/160 → 0.0004 ≤ mass (state m g u t))
    (hw : Ground (H (ordering _) (cubeJ m) g u) ω) :
    0.0004 ≤ mass ω := by
  apply ge_of_tendsto (mass_limit hg hu hw)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < g^2/160 by positivity))] with t ht hs
  exact hc t ht (le_of_lt hs)

theorem ground_distance {ε : ℝ} (hg : 0 < g) (hu : 0 ≤ u)
    (hw : Ground (H (ordering _) (cubeJ m) g u) ω)
    (j : Cube m) (hh : ∀ t : ℝ, 0 < t → t ≤ 1 →
      |(∑ i ∈ s, column (state m g u t) j i) - s.card*mass (state m g u t)| ≤ ε*s.card) :
    |(∑ i ∈ s, column ω j i) - s.card*mass ω| ≤ ε*s.card := by
  apply le_of_tendsto ((tendsto_finsetSum s fun i _ => column_limit hg hu hw i j).sub
    ((mass_limit hg hu hw).const_mul (s.card:ℝ))).abs
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht hs
  exact hh t ht (le_of_lt hs)

end Bragg

end Kondo
