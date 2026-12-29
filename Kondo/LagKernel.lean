module

public import Kondo.LagRate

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

open Kondo.Gas

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y S : Op V} {a b p q r T g u s t dt : ℝ} {j i : V}
  {m n : ℕ} {k : Fin n} (L : Levels A)

theorem reverse_motion (ht : 0 < T) (t : ℝ) (hx : Xᵀ = X) (hy : Yᵀ = Y) :
    L.equilibrium T (Slab.motion A X t * Y) =
      L.equilibrium T (Slab.motion A X (1/T-t) * Y) := by
  have hu : (L.rep X)ᵀ = L.rep X := by rw [← L.rep_trans,hx]
  have hv : (L.rep Y)ᵀ = L.rep Y := by rw [← L.rep_trans,hy]
  rw [developed,developed,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [along_reverse L ht t j i,show L.rep X j i = L.rep X i j by
    exact congrArg (fun M : Op V => M i j) hu,
    show L.rep Y i j = L.rep Y j i by exact congrArg (fun M : Op V => M j i) hv]

def delay (T t : ℝ) := min t (1/T-t)

theorem delay_nn (hs : 0 ≤ t) (hl : t ≤ 1/T) : 0 ≤ delay T t :=
  le_min hs (sub_nonneg.mpr hl)

end Chrono

end Reduction

end Kondo
