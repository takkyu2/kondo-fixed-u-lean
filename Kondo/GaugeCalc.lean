module

public import Kondo.GaugeSpin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {X Y : Type} {g u a dt s t : ℝ}
  {A B C D : Matrix X X ℝ} {e : GaugeMap X}

namespace GaugeMap

variable [Fintype X] [DecidableEq X]

theorem Matches.intertwine (h : e.Matches A (a • A)) (E : Levels A) (f : ℝ → ℝ) :
    E.rep e.spin * diagonal (fun i => f (E.e i)) =
      diagonal (fun i => f (a * E.e i)) * E.rep e.spin := by
  have he := congrArg E.rep h.comm
  rw [E.rep_mul,E.rep_mul,map_smul,E.rep_self,smul_mul_assoc] at he
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hz : E.rep e.spin i j = 0
  · simp [hz]
  have ht := congrArg (fun M : Matrix X X ℝ => M i j) he
  rw [Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_mul] at ht
  have hh : E.e j = a * E.e i := mul_right_cancel₀ hz
    (by rw [mul_comm (E.e j),ht,mul_assoc])
  rw [hh,mul_comm]

theorem Matches.spectral (h : e.Matches A (a • A)) (E : Levels A) (f : ℝ → ℝ) (x y : X) :
    ∑ k, E.U (e.perm x) k * E.U (e.perm y) k * f (E.e k) =
      e.sign x * e.sign y * ∑ k, E.U x k * E.U y k * f (a * E.e k) := by
  let L := fun g : ℝ → ℝ => E.U * diagonal (fun i => g (E.e i)) * E.Uᵀ
  have he : e.Matches (L f) (L (fun z => f (a*z))) := by
    apply matches_of
    have hh := congrArg (fun M => E.U * M * E.Uᵀ) (h.intertwine E f)
    simp only [E.rep_eq,mul_assoc,E.right,mul_one] at hh
    rw [← mul_assoc E.U E.Uᵀ,E.right,one_mul] at hh
    simpa only [L,mul_assoc] using hh
  have hl (g : ℝ → ℝ) (i j : X) :
      L g i j = ∑ k, E.U i k * E.U j k * g (E.e k) := by
    unfold L
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal,transpose_apply]; ring
  simpa only [hl] using he x y

end GaugeMap

end Reduction

end Kondo
