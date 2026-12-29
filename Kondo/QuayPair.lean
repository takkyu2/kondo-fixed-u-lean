module

public import Kondo.FixedWindow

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

variable {V : Type} [Fintype V] {A B : Op V} {c : Bool} {T : ℝ}

open Thermo OrderingField

/-- Squared change of basis with the particle-number projection inserted.
Its row and column masses need not equal one. -/
def overlap (L : Levels A) (K : Levels B) (c : Bool) (i j : Config V) :=
  ((K.Uᵀ*selectQ V c*L.U) j i)^2

theorem overlap_swap (L : Levels A) (K : Levels B) (c : Bool) (i j : Config V) :
    overlap L K c i j = overlap K L c j i := by
  rw [overlap,overlap,← transpose_apply (K.Uᵀ * selectQ V c * L.U),
    transpose_mul,transpose_mul,transpose_transpose,select_t,Matrix.mul_assoc]

theorem row (L : Levels A) (K : Levels B) (c : Bool) (i : Config V) :
    ∑ j, overlap L K c i j = L.rep (selectQ V c) i i := by
  have h : (K.Uᵀ*selectQ V c*L.U)ᵀ * (K.Uᵀ*selectQ V c*L.U) = L.rep (selectQ V c) := by
    rw [L.rep_eq,transpose_mul,transpose_mul,transpose_transpose,select_t]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc K.U K.Uᵀ,K.right,one_mul,← Matrix.mul_assoc (selectQ V c),select_sq]
  simpa only [Matrix.mul_apply,transpose_apply,overlap,sq] using congrArg (fun X : Op V => X i i) h

theorem mean (L : Levels A) (K : Levels B) (c : Bool) (i : Config V) :
    ∑ j, overlap L K c i j * K.e j = L.rep (selectQ V c*B*selectQ V c) i i := by
  have h : (K.Uᵀ*selectQ V c*L.U)ᵀ * diagonal K.e * (K.Uᵀ*selectQ V c*L.U) =
      L.rep (selectQ V c*B*selectQ V c) := by
    rw [L.rep_eq,transpose_mul,transpose_mul,transpose_transpose,select_t,← K.rep_self,K.rep_eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc K.U K.Uᵀ,K.right,one_mul,
      ← Matrix.mul_assoc K.U K.Uᵀ,K.right,one_mul]
  rw [← h,Matrix.mul_apply]
  simp only [overlap,mul_diagonal,transpose_apply]
  exact sum_congr rfl fun _ _ => by ring

end SectorField

end Reduction

end Kondo
