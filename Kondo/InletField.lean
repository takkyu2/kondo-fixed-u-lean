module

public import Kondo.InletGrid

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Curie

variable {κ : ℝ}

open Kondo.Gas Kondo.Gas.Hub Kondo.DOS

open Tied

variable {m n : ℕ} {g u T h : ℝ} {η : Cube m → ℝ} {o : Cube m → ℕ}
  {E : Levels (oneBody (cubeJ m))}

theorem grid_estimate (d : FixedRange g u) (hc : Curie.Accuracy g T κ)
    (ho : Function.Injective o) (ht : 0 < T) (hη : ∀ j, |η j| ≤ 1)
    (hh : 0 < h) (hhg : h ≤ 2^23*g*T) (i : Cube m) :
    ∀ᶠ n in atTop, |(Tied.approxMean o (cubeJ m) η g u T h (Gas.packet (probe i)) n -
      Tied.approxMean o (cubeJ m) η g u T 0 (Gas.packet (probe i)) n)/2 - h*η i/(4*T)| ≤ h/T*((h + κ*g^2)/T) := by
  obtain ⟨E⟩ := Levels.exists_of_symm (A:=oneBody (cubeJ m)) (by
    ext i j; exact congrArg Neg.neg (cube_symm j i))
  let D := selectModes (to_free E)
  filter_upwards [detailed_grid E ht,eventual_value o cube_symm ho ht D η g u h,
    eventual_value o cube_symm ho ht D η g u 0] with n z ha hb
  rw [← value_mean ho cube_symm ht z.npos D,← value_mean ho cube_symm ht z.npos D]
  exact Curie.field_estimate d hc z hη hh hhg i ha hb

end Curie

end Reduction

end Kondo
