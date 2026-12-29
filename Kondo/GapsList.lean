module

public import Kondo.GapsPair

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Gaps

variable {V : Type} [Fintype V] {A B D E X Y : Op V} {L P Q : List (Op V)} {n k : ℕ}
  {S : Set (Op V)} {r : ℝ}

def run (E : Op V) (L : List (Op V)) := (L.map fun X => X * E).prod
def gap (E : Op V) (L : List (Op V)) := E * run E L
def score (E : Op V) (L : List (Op V)) := |trace (run E L)|
def mirror (L : List (Op V)) := L.reverse.map Matrix.transpose
def reflect (L : List (Op V)) := 1 :: (mirror L ++ 1 :: L)

theorem run_cons (E A : Op V) (L : List (Op V)) :
    run E (A::L) = A * gap E L := by simp [run,gap,Matrix.mul_assoc]
theorem run_append (E : Op V) (P Q : List (Op V)) :
    run E (P++Q) = run E P * run E Q := by simp [run]
theorem score_rotate (E : Op V) (P Q : List (Op V)) :
    score E (P++Q) = score E (Q++P) := by rw [score,score,run_append,run_append,trace_mul_comm]

theorem gap_mirror (he : Eᵀ = E) (L : List (Op V)) :
    gap E (mirror L) = (gap E L)ᵀ := by
  induction L with
  | nil => simp [mirror,gap,run,he]
  | cons A L ih =>
    have eq : mirror (A::L) = mirror L ++ [Aᵀ] := by simp [mirror]
    rw [eq,gap,run_append,← Matrix.mul_assoc,← gap,ih,show gap E (A::L) = E * run E (A::L) from rfl,run_cons E A L,
      transpose_mul,transpose_mul,he]
    simp [run,Matrix.mul_assoc]

theorem score_reflect (he : Eᵀ = E) (L : List (Op V)) :
    score E (reflect L) = trace ((gap E L)ᵀ * gap E L) := by
  rw [score,reflect,run_cons,one_mul,gap,run_append,← Matrix.mul_assoc,← gap,
    gap_mirror he,run_cons,one_mul,abs_of_nonneg (hs_nn _)]

theorem two_scores (he : Eᵀ = E) (ha : Cap A 1) (hb : Cap B 1) (P Q : List (Op V)) :
    2*score E ((A::P)++(B::Q)) ≤ score E (reflect P) + score E (reflect Q) := by
  rw [score_reflect he,score_reflect he,score,run_append,run_cons,run_cons]
  exact hs_reflect ha hb _ _

end Gaps

end Reduction

end Kondo
