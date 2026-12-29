module

public import Kondo.FluctFinite
public import Kondo.BraggLimit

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

theorem miss {b x n : ℝ} (hn : 1 ≤ n) (hh : 0 < h) (ht : 0 < T)
    (hg : 0 ≤ g) (ha : 0 ≤ a) (hb : a^2 ≤ b) (hx : x ≤ a)
    (he : 2*a*b ≤ (a^2+b)*x + (g/(4*n)+T*(a+1/4-b))/(n*h)) :
    2*a^2*(a-x) ≤ (g/4+T*(a+1/4))/(n*h) := by
  have hi := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 2*a-x by linarith only [hx,ha])
  have hn' := mul_pos (lt_of_lt_of_le zero_lt_one hn) hh
  have hq : g/(4*n) ≤ g/4 := div_le_div_of_nonneg_left hg (by norm_num) (by linarith only [hn])
  apply le_trans _ (div_le_div_of_nonneg_right
    (add_le_add hq (mul_le_mul_of_nonneg_left (sub_le_self _ ((sq_nonneg a).trans hb)) ht.le)) hn'.le)
  linarith only [he,hi]

theorem second_nonneg (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (c : Bool) (m : ℕ) :
    0 ≤ second g u T c m := by
  have hw := active (H_trans _ _ _ _ cube_symm) (zero_pos hg hu ht c m)
  exact (Bragg.bounds hw).1

theorem under (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (hh : 0 < h) (ha : 0 < a)
    (hs : Reduction.SectorField.slope g u T h c m < a)
    (he : (g/4+T*(a+1/4))/((Fintype.card (Cube m):ℝ)*h) <
      2*a^2*(a-Reduction.SectorField.slope g u T h c m)) :
    second g u T c m < a^2 := by
  have hn : 1 ≤ (Fintype.card (Cube m):ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card (Cube m) from Fintype.card_pos)
  exact lt_of_not_ge (fun hn' => he.not_ge (miss hn hh ht hg ha.le hn' hs.le
    (finite hg hu ht hh c m ha.le)))

end Fluct

end Kondo
