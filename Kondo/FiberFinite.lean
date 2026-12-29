module

public import Kondo.FiberTail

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

open Kondo.Gas Kondo.Gas.Hub

variable {V : Type} [Fintype V] {n m r k : ℕ}
  {s t b a dt T q δ g u : ℝ} {R D A : StrandMat V n}
  {W : List (Strand V n)} {l : Pick V n} (z : Lab V)

variable {E : Levels (oneBody (cubeJ m))} {U : GridV m n} {P : GridR m n}
  (y : Lab (Cube m))

def Aligned (E : Levels (oneBody (cubeJ m))) :=
  ∀ n, 0 < n → y.F n = start E n (y.dt n) y.T

theorem lab_terminal (hy : Aligned y E) (h : Detailed E n (y.dt n) y.T)
    (p : March E (y.dt n) y.T q δ y.g y.u s U P)
    (hz : y.ready t r n) (hen : Even n) (ht : 0 < t) (hs : t ≤ s)
    (l : Pick (Cube m) n) (W : List (Place m n)) (he : (-1:ℝ)^W.length = 1) :
    |unfoldWeight (y.seed n) (start E n (y.dt n) y.T) P
      (stage E n (y.dt n) y.T s) id l W| ≤
      2*y.mass * 2^l.length * (terminalPrice s)^W.length := by
  obtain ⟨A,hA,hb⟩ := focus_march h p
  have hf : y.F n = start E n (y.dt n) y.T := hy n h.npos
  rw [← hf] at hA ⊢
  exact y.external hz hen ht hs hA hb l W he

end Chrono

end Reduction

end Kondo
