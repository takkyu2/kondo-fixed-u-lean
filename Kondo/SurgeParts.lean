module

public import Kondo.SurgeSeminorm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Surge

open Lieb Pinch

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y P D R : Op V} {g u T a b d t p q : ℝ} {ω : Probe V}

variable (L : Levels A)

theorem rotate (X Y : Op V) (T : ℝ) :
    gibbs A T false (Y*blur L 0 X) = gibbs A T false (second L T X * Y) := by
  have he : trace (heat A T * (Y*blur L 0 X)) = trace (heat A T * (second L T X * Y)) := by
    rw [← Matrix.mul_assoc,Matrix.trace_mul_comm,← Matrix.mul_assoc,← balance,Matrix.mul_assoc]
  simp only [gibbs,LinearMap.coe_mk,AddHom.coe_mk,selectQ,Bool.false_eq_true,↓reduceIte,
    one_mul,mul_one,he]

theorem shift (X Y D : Op V) (T : ℝ) :
    let Ω := gibbs A T false
    Ω (D * point L T X * Y) =
      Ω (D * Xᵀ * comm (blur L 0 X) Y) + Ω (comm (second L T X) D * Xᵀ * Y) := by
  intro Ω
  have hw : Ω (D*Xᵀ*Y*blur L 0 X) = Ω (second L T X*(D*Xᵀ*Y)) := rotate L X _ T
  simp only [point,comm,Matrix.mul_sub,Matrix.sub_mul,map_sub,Matrix.mul_assoc] at hw ⊢
  linear_combination hw

def main (T : ℝ) (D E : Op V) (o : V → ℕ) :=
  ∑ i : V × Bool, gibbs A T false
    (D * ((leg o i)ᵀ * comm (blur L 0 (leg o i)) E) * D)

def leftErr (T : ℝ) (D E : Op V) (o : V → ℕ) :=
  ∑ i : V × Bool, gibbs A T false
    (comm (second L T (leg o i)) D * (leg o i)ᵀ * (E*D))

def rightErr (T : ℝ) (D E : Op V) (o : V → ℕ) :=
  ∑ i : V × Bool, gibbs A T false
    (D * (leg o i)ᵀ * E * comm (blur L 0 (leg o i)) D)

/-- Weighted integration by parts with a spin density on either side. -/
theorem split (T : ℝ) (D E : Op V) (o : V → ℕ) :
    gibbs A T false (D * witness L o T * (E*D)) =
      main L T D E o + leftErr L T D E o + rightErr L T D E o := by
  rw [witness,Finset.mul_sum,Finset.sum_mul,map_sum,main,leftErr,rightErr,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [shift L _ _ _ T]
  simp only [comm_right,Matrix.mul_add,map_add,Matrix.mul_assoc]
  ring

end Surge

end Kondo
