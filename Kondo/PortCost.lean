module

public import Kondo.PortSize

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

theorem surface_bound {L r : ℝ} (hg : 0 < g) (hL : 10^6 ≤ L)
    (hx : 100 ≤ L*g) (ht : 0 < T) (ht' : T ≤ g^2/160) (hr : r ≤ 4*L)
    (hh : 2^12*g^2/L^2 ≤ h) :
    3*T*r + 5*T + g ≤ 0.00004*h*L^3 := by
  have hp : 0 < L := by linarith only [hL]
  have hc := (div_le_iff₀ (sq_pos_of_pos hp)).mp hh
  linarith only [mul_le_mul_of_nonneg_left hr ht.le,ht',
    mul_le_mul_of_nonneg_right ht' hp.le,mul_le_mul_of_nonneg_left hx hg.le,
    mul_le_mul_of_nonneg_left hL (sq_nonneg g),mul_le_mul_of_nonneg_right hc hp.le,
    mul_pos (sq_pos_of_pos hg) hp]

theorem Large.afford (hB : Large m g) (hg : 0 < g) (ht : 0 < T) (ht' : T ≤ g^2/160)
    (hh : 2^12*g^2/((4*m+6:ℕ):ℝ)^2 ≤ h) :
    let N := (Fintype.card (Cube m):ℝ)
    3*T*Real.log (N+1) + 5*T + g ≤ 0.00004*h*N := by
  have he := surface_bound hg hB.length (hB.coupling hg) ht ht' (log_price m) hh
  dsimp only
  nth_rw 2 [Cubic.volume_eq]
  exact he

end SectorField

end Reduction

end Kondo
