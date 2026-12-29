module

public import Kondo.PortLow

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace SectorField

open Tiling OrderingField

variable {m : ℕ} {g u T h s : ℝ} {c : Bool}

set_option exponentiation.threshold 650

theorem grand_price (hg : 0 < g) (hl : g ≤ 1/2^72) (hu : 0 ≤ u) (hu' : u ≤ 1/2^253)
    (hc : 2^59*g^2 ≤ T) (hh : 0 < h) (hh' : h ≤ 2^23*g*T) (m : ℕ) :
    Tiling.density g u T 0 m - Tiling.density g u T h m ≤ 256*h/T*h := by
  have ht := lt_of_lt_of_le (by positivity) hc
  by_cases hs : g ≤ 1/2^128
  · have d : FixedRange g u := ⟨hg,hs.trans (by norm_num),hu,hu'.trans (by norm_num)⟩
    have he := (abs_le.mp (Curie.finite d (Curie.edge hs hc) ht hh hh' m)).2
    have hr : (h + 2^59*g^2)/T ≤ 2 := by
      rw [div_le_iff₀ ht]
      linarith only [hh',hc,mul_le_mul_of_nonneg_right hl ht.le,ht]
    have hv := he.trans (mul_le_mul_of_nonneg_left hr (by positivity))
    field_simp at hv ⊢
    linarith only [hv,sq_pos_of_pos hh]
  have d : Fluctuation.Region g u T := Or.inr
    ⟨hg,hl,hu,by linarith only [hs,hu'],
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg g)).trans hc⟩
  rw [Tiling.density,Tiling.density,← sub_div,div_le_iff₀ (Cubic.volume m)]
  simp only [magnetic,zero_smul,sub_zero]
  exact d.field (cube_bip m).1 hh hh'

end SectorField

end Reduction

end Kondo
