module

public import Kondo.WardStable

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

/-- Orthogonal monomial transformation on a time grid or a lattice. -/
structure GaugeMap (X : Type) where
  perm : Equiv.Perm X
  sign : X → ℝ
  sq : ∀ x, sign x * sign x = 1

variable {X Y : Type} {g u a dt s t : ℝ}
  {A B C D : Matrix X X ℝ} {e : GaugeMap X}

namespace GaugeMap

def id (X : Type) : GaugeMap X := ⟨Equiv.refl _,fun _ => 1,fun _ => one_mul _⟩

def Matches (e : GaugeMap X) (A B : Matrix X X ℝ) :=
  ∀ i j, A (e.perm i) (e.perm j) = e.sign i * e.sign j * B i j

theorem id_matches (A : Matrix X X ℝ) : (id X).Matches A A := by
  intro i j
  simp [id]

theorem Matches.add (h : e.Matches A B) (k : e.Matches C D) : e.Matches (A+C) (B+D) := by
  intro i j
  rw [Matrix.add_apply,Matrix.add_apply,h,k,mul_add]

theorem Matches.sub (h : e.Matches A B) (k : e.Matches C D) : e.Matches (A-C) (B-D) := by
  intro i j
  rw [Matrix.sub_apply,Matrix.sub_apply,h,k,mul_sub]

theorem Matches.smul (h : e.Matches A B) (a : ℝ) : e.Matches (a • A) (a • B) := by
  intro i j
  simp only [Matrix.smul_apply,smul_eq_mul,h i j]
  ring

theorem Matches.transp (h : e.Matches A B) : e.Matches Aᵀ Bᵀ := by
  intro i j
  rw [transpose_apply,transpose_apply,h,mul_comm (e.sign j)]

theorem matches_one [DecidableEq X] (e : GaugeMap X) : e.Matches 1 1 := by
  intro i j
  simp only [Matrix.one_apply,e.perm.injective.eq_iff]
  split
  · subst j
    rw [e.sq,one_mul]
  rw [mul_zero]

theorem Matches.mul [Fintype X] (h : e.Matches A B) (k : e.Matches C D) :
    e.Matches (A*C) (B*D) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp e.perm,mul_sum]
  apply sum_congr rfl
  intro l _
  rw [h,k]
  linear_combination e.sign i * e.sign j * B i l * D l j * e.sq l

end GaugeMap

end Reduction

end Kondo
