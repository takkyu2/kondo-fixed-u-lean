module

public import Kondo.LagHeat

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

def along (T t : ℝ) (i j : Kondo.Config V) :=
  (L.eqm T).p i * Real.exp (t*(L.e i-L.e j))

theorem along_reverse (ht : 0 < T) (t : ℝ) (i j : Kondo.Config V) :
    along L T t i j = along L T (1/T-t) j i := by
  unfold along
  rw [← balance L ht i j,mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem drift_entry (ht : 0 < T) (hs : 0 ≤ t) (hl : t ≤ 1/T)
    (X Y : Op V) (i j : Kondo.Config V) :
    |(along L T t i j - (L.eqm T).p i) * (L.rep X i j * L.rep Y j i)| ≤
      t * (((L.eqm T).p i + (L.eqm T).p j) *
        (|L.rep (comm X A) i j| * |L.rep Y j i|)) := by
  rw [abs_mul,abs_mul,L.gap_rep,abs_mul,abs_sub_comm (L.e j)]
  exact (mul_le_mul_of_nonneg_right
    (drift ((L.eqm T).pos i) ((L.eqm T).pos j) (balance L ht i j) hs hl)
    (by positivity : 0 ≤ |L.rep X i j| * |L.rep Y j i|)).trans_eq (by ring)

end Chrono

end Reduction

end Kondo
