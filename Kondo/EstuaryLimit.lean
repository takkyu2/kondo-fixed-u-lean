module

public import Kondo.EstuaryAt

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

theorem InverseRow.area (h : InverseRow E) (x i : V) :
    Tendsto (fun d => modalPair E x i (poleArea d)) (𝓝[>] (0:ℝ))
      (𝓝 (2*(-Real.pi) * modalPair E x i exchangeWeight)) := by
  rw [← modal_scale]
  exact modal_limit E x i (H := poleArea) (G := pairArea)
    (fun k j => area_limit (h.gap k) (h.gap j))

end Chrono

end Reduction

end Kondo
