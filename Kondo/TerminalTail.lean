module

public import Kondo.TerminalBlocks

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {I : Type} [Fintype I] [DecidableEq I]
  {C A B U H D Ω : Matrix I I ℝ}
  {b dt a s t : ℝ}


theorem window_eq (p : Mesh.Frame Ω D H dt b) (ht : 0 < t) :
    1 - Mesh.cut Ω t = green Ω t * Ω := by
  have he := p.inv ht
  rw [Mesh.mass,mul_add,mul_smul_comm,mul_one] at he
  exact sub_eq_of_eq_add he.symm

theorem window_le [Nonempty I] (p : Mesh.Frame Ω D H dt b) (ht : 0 < t) :
    schur (1-Mesh.cut Ω t) ≤ 2 := by
  rw [sub_eq_add_neg]
  refine (schur_add ..).trans ?_
  rw [schur_one,show schur (-Mesh.cut Ω t) = schur (Mesh.cut Ω t) by simp [schur]]
  linarith only [p.cut_le ht]

theorem window_tail [Nonempty I] (p : Mesh.Frame Ω D H dt b) (ht : 0 < t) :
    schur (1-Mesh.cut Ω t) ≤ (2+schur Ω)/t := by
  have hh := schur_pos Ω
  rcases le_total t 1 with hu|hu
  · exact (window_le p ht).trans ((le_div_iff₀ ht).mpr (by linarith))
  rw [window_eq p ht]
  refine (schur_prod (p.soft ht) (le_refl _)).trans ?_
  field_simp
  nlinarith only [hu,hh]

theorem window_layer [Nonempty I] (p : Mesh.Frame Ω D H dt b) (ht : 0 < t)
    (hs : 0 < s) (hl : s ≤ 1) :
    schur ((1-Mesh.cut Ω t)* Mesh.cut Ω s) ≤ 2/t := by
  rcases le_total t 1 with hu|hu
  · exact (schur_prod (window_le p ht) (p.cut_le hs)).trans
      ((le_div_iff₀ ht).mpr (by linarith))
  have hi : Ω * green Ω s = green Ω s * Ω := by
    have hj := mul_eq_one_comm.mp (p.inv hs)
    have hk := (p.inv hs).trans hj.symm
    rw [Mesh.mass,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,
      add_left_inj] at hk
    exact hk.symm
  rw [window_eq p ht,Mesh.cut,mul_smul_comm,mul_assoc,hi,← window_eq p hs,
    schur_scale,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (schur_prod (p.soft ht) (window_le p hs))
    (sq_nonneg s)).trans ?_
  field_simp
  nlinarith only [hs,hl,hu]

end Reduction

end Kondo
