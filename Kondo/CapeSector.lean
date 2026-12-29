module

public import Kondo.CapeSquare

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

open Kondo.Thermo Kondo.OrderingField

variable {m : ℕ} {o : Cube m → ℕ} {f : Cube m → ℝ} {g u T r k : ℝ}

set_option exponentiation.threshold 650

theorem decay {n r a y p : ℝ} (hn : 0 < n) (ha : 0 < a)
    (hy : y ≤ max (p*n*r) (6*r^2/(2^22*a)^2)) :
    y/n^2 ≤ max (p*(r/n)) ((6/(2^22)^2)*(r/(n*a))^2) := by
  rw [div_le_iff₀ (by positivity),max_mul_of_nonneg _ _ (sq_nonneg n)]
  exact hy.trans (max_le_max (by apply le_of_eq; field_simp) (by apply le_of_eq; field_simp))

theorem logarithmic :
    Tendsto (fun m : ℕ => let n := (Fintype.card (Cube m):ℝ); (1+Real.log (n+1))/n) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun m => ?_,?_⟩
  · have hn := Cubic.volume m
    have hr : 0 ≤ Real.log ((Fintype.card (Cube m):ℝ)+1) :=
      Real.log_nonneg (by linarith only [hn])
    exact ha.trans_le (by dsimp; positivity)
  intro e he
  filter_upwards [Fluctuation.log_small (show 0 < e/2 by positivity)] with m hm
  exact ((div_le_iff₀ (Cubic.volume m)).mpr hm).trans_lt (by linarith only [he])

end Impulse

end Reduction

end Kondo
