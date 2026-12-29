module

public import Kondo.EstuaryPair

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

theorem InverseRow.bubble (h : InverseRow E) (hj : ∀ i j, J i j = J j i) (x i : V) :
    Tendsto (fun d => bubbleTail J d i x) (𝓝[>] (0:ℝ))
      (𝓝 (2*(-Real.pi) * modalPair E x i exchangeWeight)) := by
  refine (h.area x i).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (bubble_area E hj hd x i).symm

end Chrono

end Reduction

end Kondo
