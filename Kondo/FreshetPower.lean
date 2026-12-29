module

public import Kondo.FreshetMoment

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

def folded (b : ℝ) (S : V → ℝ) (U W : V → ℝ → ℝ) :=
  strip b (fun i t => U i t * W i t * S i)

theorem folded_swap (b : ℝ) (S : V → ℝ) (U W : V → ℝ → ℝ) :
    folded b S U W = folded b S W U := by
  unfold folded
  congr 1
  ext i t
  rw [mul_comm (U i t)]

theorem folded_sub (b : ℝ) (S : V → ℝ) (hu : ∀ i, Continuous (U i))
    (hw : ∀ i, Continuous (W i)) (hz : ∀ i, Continuous (Z i)) :
    folded b S U Z - folded b S W Z = folded b S (fun i t => U i t - W i t) Z := by
  unfold folded
  simp only [sub_mul]
  exact (strip_sub b (fun i => ((hu i).mul (hz i)).mul continuous_const)
    (fun i => ((hw i).mul (hz i)).mul continuous_const)).symm

end Chrono

end Reduction

end Kondo
