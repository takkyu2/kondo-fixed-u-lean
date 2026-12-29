module

public import Kondo.GaugeActions

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.DOS

variable {m n : ℕ} {dt T s t q δ l u g : ℝ}
  {E : Levels (oneBody (cubeJ m))}
  {C U : Place m n → Place m n → ℝ}
  {V P Q : Place m n → Poly (Place m n) (Marked m n)}
  {D : Cube m → Cube m → ℝ}
variable {p : GaugeMap (Fin n)} {b : GaugeMap (Cube m)}
  {e : GaugeMap (MeshBox m n)} {r : Bool}
open GaugeMap Conduct
variable {R : Matrix (MeshBox m n) (MeshBox m n) ℝ}

def strideSpin (m n : ℕ) (d : Six) := ((GaugeMap.id (Fin n)).pair (stride m d)).spin

theorem stride_vec (u : MeshBox m n → ℝ) (i : Fin n) (x : Cube m) (d : Six) :
    (strideSpin m n d *ᵥ u) (i,x) = u (i,straight x d) := by
  simp [strideSpin,Matrix.mulVec,dotProduct,spin,ite_mul]
  rw [← stride_apply]
  simp [pair,GaugeMap.id,stride,add_assoc]

theorem across_spin (m n : ℕ) : across (Fin n) (spatial m * spatial m) =
    ∑ d, (1 + strideSpin m n d) := by
  apply Matrix.mulVec_injective
  funext u z
  rcases z with ⟨i,x⟩
  rw [across_vec,spatial_form,Matrix.sum_mulVec,Finset.sum_apply]
  refine sum_congr rfl fun d _ => ?_
  rw [add_mulVec,Pi.add_apply,one_mulVec,stride_vec]

theorem across_spin_comm (hc : ∀ d, strideSpin m n d * R = R * strideSpin m n d) :
    across (Fin n) (spatial m * spatial m) * R = R * across (Fin n) (spatial m * spatial m) := by
  rw [across_spin,sum_mul,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [add_mul,mul_add,one_mul,mul_one,hc]

end Reduction

end Kondo
