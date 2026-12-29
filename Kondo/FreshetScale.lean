module

public import Kondo.FreshetTotalSpin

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

open MeasureTheory

variable {V : Type} [Fintype V] {J : V → V → ℝ}
  {E : Levels (oneBody J)} {x y i j : V}
  {a b c s t g u v T d : ℝ} {p f h : ℝ → ℝ} {U W Z Y : V → ℝ → ℝ}
  {z : Lab V}


variable {e r q : ℝ} {F G : ℝ → ℝ → ℝ}

variable {σ : ℝ → ℝ} {S : V → ℝ}

theorem modal_swap (E : Levels (oneBody J)) (x i : V) (F : ℝ → ℝ → ℝ) :
    modalPair E x i (fun e r => F r e) = modalPair E x i F := by
  unfold modalPair
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [mul_comm (overlap E x i l)]

theorem modal_scale (E : Levels (oneBody J)) (x i : V) (a : ℝ) (F : ℝ → ℝ → ℝ) :
    modalPair E x i (fun e r => a * (F e r + F r e)) = 2*a * modalPair E x i F := by
  have hm := modal_swap E x i F
  conv_rhs => rw [two_mul,add_mul,← hm];arg 1;rw [hm]
  simp only [modalPair,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

end Chrono

end Reduction

end Kondo
