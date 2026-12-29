module

public import Kondo.CreekCut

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

variable {I : Type} [Fintype I] {A B C D F G R U P H : Matrix I I ℝ}
  {i j : I} {s t u g q δ T dt a b p r : ℝ} {m n : ℕ}

variable {V : Type} [Fintype V] {l : Pick V n} {z : Lab V}

variable {g' u' c : ℝ} {x w : Strand V n} {a₀ : Dir}

set_option exponentiation.threshold 2048

theorem Clear.upper_four (h : Clear z g n) {P : Pane V n} (hp : Middle z g P) :
    HighFour P (z.value (n:=n) []) (2^52*z.mass*g) := by
  have hm := z.mass_pos
  have hg := h.pos
  intro i W hw
  have hh := hp.pass.field (fun k => z.value [] (k::W))
    (fun k => Wick.cut (z.F n) k W (z.value [])) (z.force [] W)
    (z.field_rule [] W) (a:=2^50*z.mass*g) (b:=126*z.mass*g)
    (by positivity) (by positivity) (h.contraction hw) (h.force hw) i
  exact hh.trans (by unfold middleScale;linarith only [mul_pos hm hg])

end Chrono

end Reduction

end Kondo
