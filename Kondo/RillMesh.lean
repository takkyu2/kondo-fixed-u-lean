module

public import Kondo.RillCell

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

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y S : Op V} {a b p q r T g u s t dt : ℝ} {j i : V}
  {m n : ℕ} {k : Fin n} (L : Levels A)

variable {E : Levels (oneBody J)} (z : Lab V) {x y : V} {l : Fin n}

open MeasureTheory

def diagonalTape (t : Bool) (x y : V) : List (Gas.Field V) := [(true,x,t),(false,y,t)]

def Lab.two (t : Bool) (x y : V) := gibbs z.core z.T false
  ((c z.o x t)ᵀ * c z.o y t * z.S)

theorem Lab.two_limit (t : Bool) (x y : V) :
    Tendsto (z.electron (diagonalTape t x y)) atTop (𝓝 (z.mass*z.two t x y)) := by
  have he := z.equal_time (U:=diagonalTape t x y) (by norm_num [diagonalTape])
  rw [diagonalTape,letters_cons,letters_one] at he
  exact he

theorem Lab.two_at (hn : 2 ≤ n) (t : Bool) (x y : V) :
    z.electron (diagonalTape t x y) n = z.pairs (n:=n) []
      (true,(⟨1,by omega⟩,x),t) (false,(⟨0,by omega⟩,y),t) := by
  rw [electron,diagonalTape,schedule_pair hn]
  rfl

end Chrono

end Reduction

end Kondo
