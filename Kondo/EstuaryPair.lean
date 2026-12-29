module

public import Kondo.EstuaryFree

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

open MeasureTheory

variable {V : Type} [Fintype V] {J : V → V → ℝ}
  {E : Levels (oneBody J)} {x y i j : V}
  {a b c s t g u v T d : ℝ} {p f h : ℝ → ℝ} {U W Z Y : V → ℝ → ℝ}
  {z : Lab V}


variable {e r q : ℝ} {F G : ℝ → ℝ → ℝ}

variable {σ : ℝ → ℝ} {S : V → ℝ}

open DOS
variable {η : V → ℝ}

theorem pole_sum (hd : 0 < d) (E : Levels (oneBody J)) (x i : V) :
    (∫ s in Set.Ioi d, modalPair E x i (fun e r => doublePole e r s)) =
      modalPair E x i (poleArea d) := by
  let A := fun k l s => overlap E x i k * overlap E x i l * doublePole (E.e k) (E.e l) s
  have hc (k l : V) (_ : l ∈ univ) : IntegrableOn (A k l) (Set.Ioi d) :=
    (double_int hd _ _).const_mul _
  have ht (k : V) (_ : k ∈ univ) :
      IntegrableOn (fun s => ∑ l, A k l s) (Set.Ioi d) := integrable_finsetSum _ (hc k)
  unfold modalPair
  rw [integral_finsetSum _ ht]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ (hc k)]
  simp only [poleArea,A,integral_const_mul]

theorem bubble_area (E : Levels (oneBody J)) (hj : ∀ i j, J i j = J j i)
    (hd : 0 < d) (x i : V) :
    bubbleTail J d i x = modalPair E x i (poleArea d) := by
  rw [bubbleTail,← pole_sum hd]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ h => bubble_modes E hj (hd.trans h) x i

end Chrono

end Reduction

end Kondo
