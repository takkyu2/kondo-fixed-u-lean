module

public import Kondo.BrookDebt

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

def packet (E : Levels (oneBody J)) (x : V) (F : ℝ → ℝ → ℝ) (i : V) (t : ℝ) :=
  ∑ k, E.U x k * E.U i k * F (E.e k) t

theorem packet_cont (E : Levels (oneBody J)) (x : V) (hf : ∀ e, Continuous (F e)) (i : V) :
    Continuous (packet E x F i) := by
  unfold packet
  exact continuous_finsetSum _ (fun k _ => continuous_const.mul (hf _))

theorem packet_sq (E : Levels (oneBody J)) (x : V) (F : ℝ → ℝ → ℝ) (t : ℝ) :
    ∑ i, (packet E x F i t)^2 = ∑ k, E.U x k ^ 2 * F (E.e k) t ^ 2 := by
  simp only [packet,sq,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  have he (l : V) : (∑ i, E.U x k * E.U i k * F (E.e k) t *
      (E.U x l * E.U i l * F (E.e l) t)) =
      (if k=l then 1 else 0) * (E.U x k * E.U x l * (F (E.e k) t * F (E.e l) t)) := by
    rw [← orth_cols E k l,Finset.sum_mul]
    exact sum_congr rfl fun i _ => by ring
  simp only [he,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]

theorem row_unit (E : Levels (oneBody J)) (x : V) :
    ∑ k, E.U x k^2 = 1 := by simpa only [sq,ite_true] using orth_rows E x x

end Chrono

end Reduction

end Kondo
