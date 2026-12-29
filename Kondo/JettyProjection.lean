module

public import Kondo.JettyBounds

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

theorem Lab.shaded_both (z : Lab V) [Nonempty V] {A : Matrix (Slot V n) (Slot V n) ℝ}
    (hn : 0 < n) (hm : MildRow (z.dt n) z.g z.u 4) (he : Even n)
    (ha : 0 ≤ a) (hx : ∀ i, Light (damp V (z.dt n)) a (mist A i))
    (l : Pick V n) (hl : l.length ≤ 2) :
    Cells (conduit A * z.pairs l * (conduit A)ᵀ) (z.mass * a^2 + z.small 5 n (damp V (z.dt n))) := by
  intro i j
  have ht := z.short (δ := damp V (z.dt n)) (l:=l) (Y := [mist A i,mist A j]) hn hm he (damp_nn _ _) ha
    (by simp [hx]) (by norm_num) (r := 5) (by simp;omega)
  simp only [List.map_cons,List.map_nil,mist_conduit,List.length_cons,List.length_nil,
    Nat.reduceAdd] at ht
  rw [spread_two] at ht
  exact ht

end Chrono

end Reduction

end Kondo
