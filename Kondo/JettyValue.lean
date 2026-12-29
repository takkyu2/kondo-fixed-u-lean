module

public import Kondo.JettyWeight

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

theorem Lab.inner_four (z : Lab V) (hf : Focus (z.F n) R₀ D₀ A₀ s)
    (hc : Safe q s (2*z.mass) (terminalPrice s) (z.group R₀ D₀)) (i j k l : Strand V n) :
    |spread (z.value (n:=n) []) [A₀ i,A₀ j,A₀ k,A₀ l]| ≤
      10 * (2*z.mass*ratio q s) * (terminalPrice s)^4 := by
  let H := z.group R₀ D₀ []
  let G := fun W : List (Strand V n) => spread (z.value (n:=n) []) (W.map (fun i => A₀ i))
  let K := gap (z.F n) D₀ A₀
  have h (W) : H W = Noise.mix id (fun _ => 1) K W G := z.smooth_exact hf.cross hf.gap_add [] W
  have hk (x y) : |K x y| ≤ (terminalPrice s)^2 := by
    have hs := (amp_pos hf.small).le
    exact (hf.gap_two z.flip x y).trans (pow_le_pow_left₀ (by positivity)
      (by unfold terminalPrice;linarith only [hs]) _)
  have hn : |H []| ≤ 2*z.mass*ratio q s := by simpa [H] using hc.2 [] (by norm_num)
  exact recover_four h hk hn (fun x y => hc.2 [x,y] (by norm_num))
    (fun x y v w => hc.2 [x,y,v,w] (by norm_num)) i j k l

end Chrono

end Reduction

end Kondo
