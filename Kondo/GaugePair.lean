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

variable {f : GaugeMap Y} {S T : Matrix Y Y ℝ}

def pair (e : GaugeMap X) (f : GaugeMap Y) : GaugeMap (X × Y) :=
  ⟨Equiv.prodCongr e.perm f.perm,fun i => e.sign i.1 * f.sign i.2,fun i => by
    rw [mul_mul_mul_comm,e.sq,f.sq,one_mul]⟩

theorem Matches.prod (h : e.Matches A B) (k : f.Matches S T) :
    (e.pair f).Matches (A ⊗ₖ S) (B ⊗ₖ T) := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  simp only [pair,Equiv.prodCongr_apply,Prod.map_apply,kronecker_apply,h i j,k x y]
  ring

theorem Matches.merge [DecidableEq X] [DecidableEq Y] (h : e.Matches A A) (k : f.Matches S S) :
    (e.pair f).Matches (Mesh.merge A S) (Mesh.merge A S) :=
  (h.prod f.matches_one).add (e.matches_one.prod k)

theorem Matches.double [Fintype X] (h : e.Matches A (a • A)) (ha : a*a=1) :
    e.Matches (A*A) (A*A) := by
  simpa only [smul_mul_assoc,mul_smul_comm,smul_smul,ha,one_smul] using h.mul h

end GaugeMap

end Reduction

end Kondo
