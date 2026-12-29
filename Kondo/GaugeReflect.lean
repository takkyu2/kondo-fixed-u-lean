module

public import Kondo.GaugeBox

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

namespace GaugeMap

theorem line_reverse (n : ℕ) (dt T v : ℝ) (i j : Fin n) :
    line n dt T v i.rev j.rev = line n dt T v j i := by
  have hi : (i.rev.val:ℝ) + i.val + 1 = n := by
    exact_mod_cast (show i.rev.val + i.val + 1 = n by rw [Fin.val_rev]; omega)
  have hj : (j.rev.val:ℝ) + j.val + 1 = n := by
    exact_mod_cast (show j.rev.val + j.val + 1 = n by rw [Fin.val_rev]; omega)
  have h : j.rev.val < i.rev.val ↔ i.val < j.val := by rw [Fin.val_rev,Fin.val_rev]; omega
  have he : (j.rev.val:ℝ)*dt-i.rev.val*dt = i.val*dt-j.val*dt := by
    linear_combination dt * (hj-hi)
  simp only [line,of_apply,h,he]

theorem half_reflect (n : ℕ) (dt T v : ℝ) (i j : Fin n) :
    halfLine n dt T v i.rev j.rev = -halfLine n dt T (-v) i j := by
  have h : i.rev = j.rev ↔ i = j :=
    (show Function.Injective (@Fin.rev n) from Function.LeftInverse.injective Fin.rev_rev).eq_iff
  simp only [halfLine,halfShift,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,h,
    smul_eq_mul,line_reverse]
  by_cases he : i = j
  · subst j
    simp [line,fermi_reflect]
    ring
  have ht : j.val < i.val ↔ ¬i.val < j.val := by omega
  rw [line,line,of_apply,of_apply,show ((j.val:ℝ)*dt-i.val*dt)* -v =
    ((i.val:ℝ)*dt-j.val*dt)*v by ring,neg_neg]
  simp only [ht,ite_eq_right he]
  split_ifs <;> ring

end GaugeMap

end Reduction

end Kondo
