module

public import Kondo.GaugeMap

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {X Y : Type} {g u a dt s t : ℝ}
  {A B C D : Matrix X X ℝ} {e : GaugeMap X}

namespace GaugeMap

def spin [DecidableEq X] (e : GaugeMap X) : Matrix X X ℝ :=
  Matrix.of fun i j => if e.perm i = j then e.sign i else 0

variable [Fintype X] [DecidableEq X]

theorem spin_mul (e : GaugeMap X) (A : Matrix X X ℝ) (i j : X) :
    (e.spin * A) i j = e.sign i * A (e.perm i) j := by
  simp [Matrix.mul_apply,spin,ite_mul]

theorem mul_spin (e : GaugeMap X) (A : Matrix X X ℝ) (i j : X) :
    (A * e.spin) i (e.perm j) = A i j * e.sign j := by
  simp [Matrix.mul_apply,spin,mul_ite,e.perm.injective.eq_iff]

theorem Matches.comm (h : e.Matches A B) : e.spin * A = B * e.spin := by
  ext i j
  obtain ⟨j,rfl⟩ := e.perm.surjective j
  rw [spin_mul,mul_spin,h]
  linear_combination e.sign j * B i j * e.sq i

theorem matches_of (h : e.spin * A = B * e.spin) : e.Matches A B := by
  intro i j
  have h' := congrArg (fun M : Matrix X X ℝ => M i (e.perm j)) h
  rw [spin_mul,mul_spin] at h'
  linear_combination e.sign i * h' - A (e.perm i) (e.perm j) * e.sq i

theorem Matches.cut (h : e.Matches A A) (hp : Peak A D) (hs : 0 < s) :
    e.Matches (Mesh.cut A s) (Mesh.cut A s) :=
  (matches_of (hp.comm hs h.comm)).smul _

theorem Matches.screen (h : e.Matches A A) (hp : Peak A D) (hs : 0 < s) :
    e.Matches (Mesh.screen A s) (Mesh.screen A s) :=
  (h.cut hp hs).mul (h.cut hp hs)

end GaugeMap

end Reduction

end Kondo
