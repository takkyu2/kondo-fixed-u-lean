module

public import Kondo.FluctCompare
public import Kondo.CubicSym

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Fluct

open OrderingField Thermo Reduction.SectorField Tiling

variable {V : Type} [Fintype V] {A B D : Op V} {c : Bool} {T : ℝ}

variable {m : ℕ} {g u a h : ℝ}

def second (g u T : ℝ) (c : Bool) (m : ℕ) :=
  gibbs (H (ordering _) (cubeJ m) g u) T c (M cubeColor*M cubeColor) /
    (Fintype.card (Cube m):ℝ)^2

theorem zero_pos (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (c : Bool) (m : ℕ) :
    0 < partitionQ (H (ordering _) (cubeJ m) g u) T c := by
  simpa only [magnetic,zero_smul,sub_zero] using Reduction.SectorField.positive hg hu ht 0 c m

theorem package {x g n h a F G : ℝ} (hn : 0 < n) (hh : 0 < h)
    (he : h*(2*a*n⁻¹*x) ≤ (a^2+x/n^2)*(F-G) + g/4*n⁻¹^2*n + T*(a+1/4-x/n^2)) :
    2*a*(x/n^2) ≤ (a^2+x/n^2)*((F/n-G/n)/h) + (g/(4*n)+T*(a+1/4-x/n^2))/(n*h) := by
  apply le_of_mul_le_mul_left _ (mul_pos hn hh)
  convert he using 1 <;> field_simp
  ring

theorem finite (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (hh : 0 < h)
    (c : Bool) (m : ℕ) (ha : 0 ≤ a) :
    let n := (Fintype.card (Cube m):ℝ)
    let b := second g u T c m
    2*a*b ≤ (a^2+b)*Reduction.SectorField.slope g u T h c m + (g/(4*n)+T*(a+1/4-b))/(n*h) := by
  have he := test cube_symm (cube_bip m).1 hg ht ha (zero_pos hg hu ht c m)
    (Reduction.SectorField.positive hg hu ht h c m)
  have hp := package (Cubic.volume m) hh he
  simp only [Reduction.SectorField.slope,freeBox,zero_smul,sub_zero,second]
  unfold energyQ at hp
  exact hp

end Fluct

end Kondo
