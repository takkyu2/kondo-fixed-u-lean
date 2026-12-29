module

public import Kondo.FreshetSwap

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

def staticSum (E : Levels (oneBody J)) (x : V) (S : V → ℝ) :=
  ∑ i, modalPair E x i exchangeWeight * S i

theorem frozen_limit (E : Levels (oneBody J)) (x : V) (S : V → ℝ) :
    Tendsto (frozen E x S) atTop (𝓝 (staticSum E x S)) := by
  unfold frozen
  simp only [folded_change,modal_interval E _ _ _ occupied_cont
    (G := fun e => occupied (-e)) (fun _ => occupied_cont _)]
  refine tendsto_finsetSum univ fun i _ => Tendsto.mul_const _ ?_
  exact modal_limit E x i
    (H := fun b e r => ∫ t in (0:ℝ)..b, occupied e t * occupied (-r) t)
    (fun _ _ => occupied_total _ _)

theorem Slow.static_sum (h : Slow z g) (he : InverseRow z.E) (hl : z.T ≤ 1/2^180)
    (x : V) :
    |z.stationary x x - 2*staticSum z.E x z.staticPair| ≤ 1/2^76 :=
  h.static_limit he hl x (frozen_limit _ _ _)

end Chrono

end Reduction

end Kondo
