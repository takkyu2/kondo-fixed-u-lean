module

public import Kondo.QuayError
public import Kondo.FieldEven

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Fluct

open OrderingField Thermo Reduction.SectorField Tiling

variable {V : Type} [Fintype V] {A B D : Op V} {c : Bool} {T : ℝ}

/-- The two measurements of energy can be separated by a signed
observable. Positivity is required only for the Boltzmann weights. -/
def link (L : Levels A) (K : Levels B) (c : Bool) (D : Op V) (i j : Config V) :=
  ((K.Uᵀ*D*selectQ V c*L.U) j i)^2

theorem swap (L : Levels A) (K : Levels B) (c : Bool) (hd : Dᵀ = D)
    (hq : totalQ V * D = D * totalQ V) (i j : Config V) :
    link L K c D i j = link K L c D j i := by
  rw [link,link,← transpose_apply (K.Uᵀ * D * selectQ V c * L.U),
    transpose_mul,transpose_mul,transpose_mul,transpose_transpose,select_t,hd,
    ← Matrix.mul_assoc (selectQ V c),select_comm hq c]
  simp only [Matrix.mul_assoc]

theorem rows (L : Levels A) (K : Levels B) (c : Bool) (hd : Dᵀ = D) (i : Config V) :
    ∑ j, link L K c D i j = L.rep (selectQ V c*(D*D)*selectQ V c) i i := by
  let P := K.Uᵀ*D*selectQ V c*L.U
  have he : Pᵀ * P = L.rep (selectQ V c*(D*D)*selectQ V c) := by
    rw [L.rep_eq]
    simp only [P,transpose_mul,transpose_transpose,select_t,hd,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc K.U K.Uᵀ,K.right,one_mul]
  simpa only [P,Matrix.mul_apply,transpose_apply,link,sq] using congrArg (fun X : Op V => X i i) he

theorem moment (L : Levels A) (K : Levels B) (c : Bool) (hd : Dᵀ = D) (i : Config V) :
    ∑ j, link L K c D i j * K.e j = L.rep (selectQ V c*(D*B*D)*selectQ V c) i i := by
  let P := K.Uᵀ*D*selectQ V c*L.U
  have he : Pᵀ * diagonal K.e * P = L.rep (selectQ V c*(D*B*D)*selectQ V c) := by
    rw [L.rep_eq,← K.rep_self,K.rep_eq]
    simp only [P,transpose_mul,transpose_transpose,select_t,hd,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc K.U K.Uᵀ,K.right,one_mul,
      ← Matrix.mul_assoc K.U K.Uᵀ,K.right,one_mul]
  rw [← he,Matrix.mul_apply]
  simp only [P,link,mul_diagonal,transpose_apply]
  exact sum_congr rfl fun _ _ => by ring

end Fluct

end Kondo
