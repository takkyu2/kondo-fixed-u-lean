module

public import Kondo.LagTape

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

def Lab.sample (x y i : V) (n : ℕ) (k : Fin n) : ℝ :=
  if h : 2 ≤ n then z.entry n (k,i) (⟨1,by omega⟩,x) *
    z.entry n (⟨0,by omega⟩,y) (k,i) * z.value [((k,i),2)] [] else 0

def Lab.traceLine (x y : V) (n : ℕ) :=
  z.dt n * ∑ k : Fin n, ∑ i, z.sample x y i n k

theorem Lab.trace_eq (hn : 2 ≤ n) (x y : V) :
    z.traceLine x y n =
      z.lineSum (n:=n) (⟨1,by omega⟩,x) (⟨0,by omega⟩,y) := by
  simp only [traceLine,lineSum,Slot,Fintype.sum_prod_type,sample,dite_eq_left hn]

theorem Lab.sample_at (x y i : V) (hk : 2 ≤ k.val) :
    z.sample x y i n k =
      -(wave z.E z.T x i (stampTime (z.dt n) k - z.dt n) *
        wave z.E z.T y i (1/z.T - stampTime (z.dt n) k)) * z.value [((k,i),2)] [] := by
  have hn : 2 ≤ n := by omega
  simp only [sample,dite_eq_left hn]
  rw [z.entry_forward (by exact hk : (⟨1,by omega⟩:Fin n).val < k.val),
    z.entry_reverse (by exact (show 0 < k.val by omega) : (⟨0,by omega⟩:Fin n).val < k.val)]
  simp [stampTime,mul_neg]

end Chrono

end Reduction

end Kondo
