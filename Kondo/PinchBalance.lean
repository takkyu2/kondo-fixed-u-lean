module

public import Kondo.LiebSmooth

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pinch

open Lieb

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y P : Op V} {g u T a b t : ℝ} {ω : Probe V}

variable (L : Levels A)

def toll (T : ℝ) := Real.exp (1024/T^2)

theorem toll_pos (T : ℝ) : 1 ≤ toll T := Real.one_le_exp (by positivity)

def second (T : ℝ) (X : Op V) := toll T • blur L (2048/T) X

theorem shift (T x : ℝ) :
    toll T * smooth (x-2048/T) = Real.exp (x/T) * smooth x := by
  rw [toll,smooth,smooth,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem balance (T : ℝ) (X : Op V) :
    heat A T * second L T X = blur L 0 X * heat A T := by
  apply Slab.rep_inj L
  ext i j
  simp only [second,blur,L.rep_mul,L.heat_rep,mul_diagonal,diagonal_mul,
    map_smul,Matrix.smul_apply,smul_eq_mul,paint_entry,sub_zero]
  rw [← mul_assoc (toll T),shift,← mul_assoc,← mul_assoc,← Real.exp_add,
    show -L.e i/T + (L.e i-L.e j)/T = -L.e j/T by ring]
  ring

def point (T : ℝ) (X : Op V) :=
  Xᵀ * blur L 0 X - second L T X * Xᵀ

def witness (o : V → ℕ) (T : ℝ) :=
  ∑ i : V × Bool, point L T (leg o i)

theorem point_identity (T : ℝ) (X R : Op V) :
    gibbs A T false (point L T X * R) =
      gibbs A T false (Xᵀ * comm (blur L 0 X) R) := by
  have hh : gibbs A T false (second L T X * (Xᵀ * R)) =
      gibbs A T false ((Xᵀ * R) * blur L 0 X) := by
    have he : trace (heat A T * (second L T X * (Xᵀ * R))) =
        trace (heat A T * ((Xᵀ * R) * blur L 0 X)) := by
      rw [← Matrix.mul_assoc,balance,Matrix.mul_assoc,← Matrix.mul_assoc (heat A T),
        ← Matrix.mul_assoc (heat A T) (Xᵀ * R),Matrix.trace_mul_comm _ (blur L 0 X),Matrix.mul_assoc]
    simp only [gibbs,LinearMap.coe_mk,AddHom.coe_mk,selectQ,Bool.false_eq_true,↓reduceIte,
      one_mul,mul_one,he]
  rw [point,Matrix.sub_mul,comm,Matrix.mul_sub,Matrix.mul_assoc,Matrix.mul_assoc (second L T X),
    map_sub,map_sub,hh,Matrix.mul_assoc]

end Pinch

end Kondo
