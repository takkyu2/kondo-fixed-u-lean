module

public import Kondo.GlowData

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

variable {V : Type} [Fintype V] {l : Pick V n} (z : Lab V)

variable {g' u' c : ℝ} {x w : Strand V n} {a₀ : Dir}

def turn {X : Type} (a : Dir) (x : Gas.Field X) : Gas.Field X :=
  (!x.1,x.2.1,flip (axis a) x.2.2)

def coeff {X : Type} (g : ℝ) (a : Dir) (x : Gas.Field X) :=
  direction x.1 * angle g a * rotate x.1 a x.2.2

theorem turn_twice {X : Type} (a : Dir) (x : Gas.Field X) :
    turn a (turn a x) = x := by simp [turn,flip_twice]

theorem coeff_abs {X : Type} (g : ℝ) (a : Dir) (x : Gas.Field X) :
    |coeff g a x| = |g|/4 := by
  simp [coeff,abs_mul]

theorem coeff_turn {X : Type} (g : ℝ) (a : Dir) (x : Gas.Field X) :
    coeff g a (turn a x) = -coeff g a x := by
  rcases x with ⟨d,i,t⟩
  cases d <;> simp [coeff,turn,direction,rotate,flip_twice]

def turns {X : Type} (a : Dir) : Equiv.Perm (Gas.Field X) :=
  ⟨turn a,turn a,turn_twice a,turn_twice a⟩

end Chrono

end Reduction

end Kondo
