module

public import Kondo.DrumFee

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

set_option exponentiation.threshold 2048 in
theorem backward_shift (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hd : ∀ i, J i i = 0) (hw : ∀ i, ∑ l, |J i l| ≤ 6)
    (hg : 0 < g) (hu : 0 ≤ u) (hv : u ≤ 1/2^253)
    (hb : 2*6 + (3*g/4+u/2) ≤ 12.1) (ha : 0 ≤ a) (hl : a*12.1 < 1)
    (hs : State ω) (h : Measured ω o j (2^51*g)) (i : V) :
    |ω ((Slab.remainder (H o J g u) o a i - Slab.remainder (kinetic o J) o a i) *
      atSite j locZ)| ≤ tailFee a 12.1 g (g/8)/2 := by
  obtain ⟨hk,hc,ht⟩ := pure_costs ho hj hd hw hg.le hu hb
  have hr := rates ho hj hw hu
    ((mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ 2^20)).trans (by norm_num))
  have he := ((shift_kondo ho hg.le hc ht ha hl i).mul (cap_z j)).mean hs
  rw [← div_eq_mul_one_div] at he
  have hm := measured_tail ho hr hk hc ha hl h (by positivity) i
  have hh := ((abs_add_le _ _).trans (add_le_add he hm)).trans (fit_fee hg hv ha hl)
  rw [← map_add,← add_mul,← split_zero,sub_add_sub_cancel] at hh
  exact hh

end Chrono

end Reduction

end Kondo
