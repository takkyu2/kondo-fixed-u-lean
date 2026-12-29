module

public import Kondo.JettyValue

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

open Kondo.Gas

variable {I : Type} [Fintype I] {A B C D F R P : Matrix I I ℝ}
  {x y z w i j : I} {a b t s g u q δ dt : ℝ}
  {G H : List I → ℝ} {U : List (I → ℝ)} {m n : ℕ}

variable {V : Type} [Fintype V] {y₀ : Lab V}
  {L R₀ D₀ A₀ : Pane V n} {E : Levels (oneBody (cubeJ m))} {lab : Lab (Cube m)}

theorem Lab.outer_four (z : Lab V) (hf : Focus (z.F n) R₀ D₀ A₀ s) (hq : 0 < q)
    (hc : Safe q s (2*z.mass) (terminalPrice s) (z.group R₀ D₀)) (i j k l : Strand V n) :
    let P := R₀*A₀
    |spread (z.value (n:=n) []) [P i,P j,P k,P l]| ≤
      10 * (2*z.mass*ratio q s) * (terminalPrice s)^4 := by
  have hm := z.mass_pos
  have hr := ratio_pos hq hf.small
  refine spread_rows (A := A₀) (G := z.value (n:=n) []) hf.path (by positivity) [i,j,k,l] ?_
  intro Y hy
  obtain ⟨x,y,v,w,rfl⟩ := four_shape hy
  exact z.inner_four hf hc x y v w

end Chrono

end Reduction

end Kondo
