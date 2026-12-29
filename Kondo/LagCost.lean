module

public import Kondo.LagTorque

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

theorem lone_row (k : Fin n) (i : V) : markedRow [((k,i),2)] k = (2:ℝ) • atSite i locZ := by
  simp only [markedRow,spool,passSites,Set.notMem_empty,↓reduceIte,bandSites,backwards_map]
  rw [backwards_unique (i := i) _ (show (siteList V).Nodup from nodup_toList _) (by simp [siteList])]
  · simp [particle,impose,spinTag,switch_z,lift_smul]
  intro j hj
  have hh : impose [((k,i),2)] (blank (Slot V n) Mark) (k,j) = none :=
    impose_out _ (by simp [hj])
  simp only [particle,hh]

def silent (V : Type) (n : ℕ) : Script V n := fun _ => none

omit [Fintype V] in
theorem lone_mask (k : Fin n) (i : V) : Masked [((k,i),2)] {k} := by
  simp [Masked]

theorem Lab.lone (z : Lab V) (k : Fin n) (i : V) (a : Fin n) :
    z.play [((k,i),2)] (silent V n) a = markedRow [((k,i),2)] a := by
  rw [Lab.play,silent,fieldOperator,mul_one]

end Chrono

end Reduction

end Kondo
