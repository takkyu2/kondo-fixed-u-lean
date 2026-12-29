module

public import Kondo.BreakGrand

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Impulse

variable {κ : ℝ}

open Kondo.Gas Kondo.DOS

variable {m n : ℕ} {o : Cube m → ℕ} {w : Cube m → ℝ}
  {g u T a : ℝ} {E : Levels (oneBody (cubeJ m))}

set_option exponentiation.threshold 650

theorem perturbed (d : FixedRange g u) (hc : Curie.Accuracy g T κ)
    (ho : Function.Injective o) (ht : 0 < T)
    (hw : ∀ i, |w i| ≤ 1) (ha : 0 < a) (hl : a ≤ 2^23*g)
    (hm : gibbs (H o (cubeJ m) g u) T false (twist w a) ≠ 0) (i : Cube m) :
    |read (gibbs (H o (cubeJ m) g u) T false) w a i - a*w i/4| ≤
      a*(a + κ*g^2/T) := by
  obtain ⟨E⟩ := Levels.exists_of_symm (A:=oneBody (cubeJ m)) (by
    ext i j; exact congrArg Neg.neg (cube_symm j i))
  let D := selectModes (to_free E)
  have hω := FilterSpin.grand_state (H_trans o (cubeJ m) g u cube_symm) ht
  have hz : gibbs (H o (cubeJ m) g u) T false (twist w 0) ≠ 0 := by
    rw [twist_zero,hω.1];norm_num
  have hx := ((reading_limit ho cube_symm ht D hm i).sub
    (reading_limit ho cube_symm ht D hz i)).sub_const (a*w i/4)
  rw [read_zero,sub_zero] at hx
  apply le_of_tendsto hx.abs
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (detailed_grid E ht),
    value_ne ho cube_symm ht D hm,value_ne ho cube_symm ht D hz] with n hn h₁ h₀
  exact compare d hc hw ha hl hn i h₁ h₀

end Impulse

end Reduction

end Kondo
