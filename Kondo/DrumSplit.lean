module

public import Kondo.DrumKondo

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open Slab

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y S : Op V} {a b p q r T g u : ℝ} {i j : V} {d t : Bool}
  {k n : ℕ} {F ω : Op V →ₗ[ℝ] ℝ} {x : Gas.Field V} {W U : List (Gas.Field V)}

theorem cold_slope (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hd : ∀ i, J i i = 0) (hw : ∀ i, ∑ l, |J i l| ≤ 6)
    (hg : 0 < g) (hu : 0 ≤ u) (hv : u ≤ 1/2^253)
    (hb : 2*6 + (3*g/4+u/2) ≤ 12.1) (ha : 0 ≤ a) (hl : a*12.1 < 1)
    (hs : MixedControl ω o (0.094*g)) (h : Measured ω o j (2^51*g)) (i : V) :
    |ω (slab (H o J g u) o a i * atSite j locZ) -
      ((1-a*u/4)*crossed ω i j + (a*g/8)*zz ω i j)| ≤
        mixFee a 12.1 6 g (g/8) (0.094*g) := by
  obtain ⟨L⟩ := Levels.exists_of_symm (H_trans o J g u hj)
  have hh := cold_remainder ho hj hd hw hg hu hv hb ha hl hs h i
  rw [Slab.remainder,term_zero ho,term_one ho hj,sub_mul,add_mul,smul_mul_assoc,sub_mul,
    smul_mul_assoc,smul_mul_assoc,map_sub,map_add,map_smul,map_sub,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul] at hh
  rw [slab_eq L (pure_costs ho hj hd hw hg.le hu hb).2.2 ho ha hl,crossed,zz]
  refine le_trans (le_of_eq ?_) hh
  congr 1
  ring

end Chrono

end Reduction

end Kondo
