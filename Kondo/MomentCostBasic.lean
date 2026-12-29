module

public import Kondo.KuboWindow
public import Kondo.TableExchange
public import Kondo.TableNeutral

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace MomentCost

open Gas Readout Tiling

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A X Z : Op V} {g v u T h s : ℝ} {m : ℕ}

theorem square (i : V) : atSite i px * atSite i px = 1 := by
  rw [← lift_mul,px_sq,lift_one]

theorem local_flip (i : V) : atSite i px * atSite i locZ = -(atSite i locZ * atSite i px) := by
  have he := congrArg (fun B : Atom => (1/2:ℝ) • B) pz_px
  simp only [pz,smul_mul_assoc,mul_smul_comm,smul_neg,smul_smul] at he
  norm_num at he
  rw [← lift_mul,← lift_mul,he,lift_neg,neg_neg]

theorem electron (i : V) : atSite i px * atSite i elZ = atSite i elZ * atSite i px := by
  rw [← lift_mul,← lift_mul]
  congr 1
  rw [elZ,smul_mul_assoc,mul_smul_comm]
  simp +decide [px,raiseS,lower,transpose_add,transpose_sub,mul_sub,sub_mul,add_mul,mul_add,E_mul]
  module

theorem count (i j : V) : Commute (atSite i px) (atSite j charge) := by
  by_cases hij : i = j
  · subst j
    apply show atSite i px * atSite i charge = atSite i charge * atSite i px from ?_
    rw [← lift_mul,← lift_mul]
    congr 1
    simp +decide [px,raiseS,charge,transpose_add,mul_sub,sub_mul,add_mul,mul_add,E_mul]
    module
  exact disjoint_sites hij _ _

theorem invariant (o : V → ℕ) (J : V → V → ℝ) (u : ℝ) (i : V) :
    Commute (atSite i px) (H o J 0 u) := by
  have hk := neutral_kinetic o J i (axis 0)
  rw [switch_x] at hk
  unfold H
  refine Commute.add_right hk ?_
  apply Commute.sum_right
  intro j _
  rw [zero_smul,zero_add,lift_smul,lift_mul]
  exact ((count i j).mul_right (count i j)).smul_right _

theorem z_invariant (o : V → ℕ) (J : V → V → ℝ) (u : ℝ) (i : V) :
    Commute (H o J 0 u) (atSite i locZ) := by
  apply comm_eq.mp
  have hq : Commute locZ charge := z_charge
  rw [z_response,zero_smul,zero_add,comm_eq.mpr ((hq.mul_right hq).smul_right _).symm.eq,lift_zero]

end MomentCost

end Kondo
