module

public import Kondo.EstuaryCover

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

open DOS
variable {η : V → ℝ}

theorem InverseRow.tail (h : InverseRow E) (hj : ∀ i j, J i j = J j i)
    (x : V) (hs : 0 < s) (hd : s ≤ d) :
    ∑ i, (freeTail J s i x - freeTail J d i x) ≤ 2*d := by
  rw [sum_sub_distrib,← q_integral hj x hs,← q_integral hj x (hs.trans_le hd)]
  have hh := Kondo.Reverse.slice (C := 2) hd (qSq_int hj hs x)
    (fun _ ht => h.square_row hj x (hs.trans ht.1))
  linarith only [hh,hs]

def rawArea (J : V → V → ℝ) (x : V) (S : V → ℝ) (d : ℝ) :=
  ∑ i, bubbleTail J d i x * S i

theorem InverseRow.raw_limit (h : InverseRow E) (hj : ∀ i j, J i j = J j i)
    (x : V) (S : V → ℝ) :
    Tendsto (rawArea J x S) (𝓝[>] (0:ℝ)) (𝓝 (2*(-Real.pi) * staticSum E x S)) := by
  simp only [staticSum,Finset.mul_sum,← mul_assoc]
  exact tendsto_finsetSum univ fun i _ => (h.bubble hj x i).mul_const (S i)

end Chrono

end Reduction

end Kondo
