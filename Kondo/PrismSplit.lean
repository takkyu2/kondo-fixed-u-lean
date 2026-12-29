module

public import Kondo.DrumBound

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

variable {I : Type} [Fintype I] {A B C D F G R U P H : Matrix I I ℝ}
  {i j : I} {s t u g q δ T dt a b p r : ℝ} {m n : ℕ}

theorem sandwich (h : Division F D C U) :
    F = C + U * D * Uᵀ := by
  rw [Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply]
  rw [h.rule]
  simp only [mul_comm]

theorem squash (hr : schur R ≤ 1) (hc : schur C ≤ a) :
    schur (R*C*Rᵀ) ≤ a := by
  have hh := (schur_sym R).le.trans hr
  exact (schur_prod (schur_prod hr hc) hh).trans_eq (by ring)

structure Gate (dt s : ℝ) (F R D : Matrix I I ℝ) : Prop where
  path : schur R ≤ 1
  high : schur (dt • (F-R*D*Rᵀ)) ≤ 677/s

theorem Gate.next (h : Gate dt s F R G) (hs : 0 < s)
    (hU : schur U ≤ 1) (hd : Division G D C U) (hc : schur (dt • C) ≤ 676/descend s) :
    Gate dt (descend s) F (R*U) D := by
  refine ⟨(schur_prod h.path hU).trans_eq (by norm_num),?_⟩
  have he : F - R*U*D*(R*U)ᵀ = F - R*G*Rᵀ + R*C*Rᵀ := by
    rw [sandwich hd]
    simp only [mul_add,add_mul,transpose_mul,Matrix.mul_assoc]
    abel
  rw [he,smul_add,← smul_mul_assoc,← mul_smul_comm]
  refine (schur_add _ _).trans ((add_le_add h.high (squash h.path hc)).trans ?_)
  unfold descend
  field_simp
  norm_num

end Chrono

end Reduction

end Kondo
