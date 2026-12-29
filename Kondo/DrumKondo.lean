module

public import Kondo.DrumTail
public import Kondo.RepFee
public import Kondo.BandOff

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

theorem cold_remainder (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hd : ∀ i, J i i = 0) (hw : ∀ i, ∑ l, |J i l| ≤ 6)
    (hg : 0 < g) (hu : 0 ≤ u) (hv : u ≤ 1/2^253)
    (hb : 2*6 + (3*g/4+u/2) ≤ 12.1) (ha : 0 ≤ a) (hl : a*12.1 < 1)
    (hs : MixedControl ω o (0.094*g)) (h : Measured ω o j (2^51*g)) (i : V) :
    |ω (Slab.remainder (H o J g u) o a i * atSite j locZ)| ≤
      mixFee a 12.1 6 g (g/8) (0.094*g) := by
  have hx := backward_shift ho hj hd hw hg hu hv hb ha hl hs.1 h i
  have hk := (pure_costs ho hj hd hw hg.le hu hb).1
  have ht := free_tail ho hw (by norm_num) hk ha hl
    ((mul_le_mul_of_nonneg_left (by norm_num : (6:ℝ)/2 ≤ 12.1) ha).trans_lt hl)
    j (by positivity : 0 ≤ 0.094*g) (hs.2.1 j) (hs.2.2 j) i
  rw [sub_mul,map_sub] at hx
  have he := (abs_add_le _ _).trans (add_le_add hx ht)
  rw [sub_add_cancel] at he
  exact he

end Chrono

end Reduction

end Kondo
