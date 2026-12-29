module

public import Kondo.GaugeNetwork

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.DOS

variable {m n : ℕ} {dt T s t q δ l u g : ℝ}
  {E : Levels (oneBody (cubeJ m))}
  {C U : Place m n → Place m n → ℝ}
  {V P Q : Place m n → Poly (Place m n) (Marked m n)}
  {D : Cube m → Cube m → ℝ}
variable {p : GaugeMap (Fin n)} {b : GaugeMap (Cube m)}
  {e : GaugeMap (MeshBox m n)} {r : Bool}

namespace GaugeMap

theorem constant_clock {X : Type} {f : Fin n → X}
    (h : ∀ j, f (finRotate n j) = f j) (i j : Fin n) : f i = f j := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    have hf (a : Fin (k+1)) : f a = f 0 := by
      induction a using Fin.induction with
      | zero => rfl
      | succ t ih =>
        have ht : finRotate (k+1) t.castSucc = t.succ := by
          rw [Fin.ext_iff,next_val,Fin.val_succ,Fin.val_castSucc]
          split <;> omega
        rw [← ht,h,ih]
    exact (hf i).trans (hf j).symm

theorem marked_shift (h : SymmetricFlow E dt T V) (he : e.Proper r E dt T)
    (i : Fin n) (x : Cube m) (o a : Bool) (q : ℝ) (f : Cube m → ℝ)
    (σ : Cube m → Cube m) (hp : ∀ z, (e.perm z).2 = σ z.2) :
    budgetF (cables V (o,e.perm (i,x),a)) (markedBill locale q f) =
      budgetF (cables V (o,(i,x),a)) (markedBill locale q (fun y => f (σ y))) := by
  have hh := (e.lift r).link_budget V (o,(i,x),a) (markedBill locale q f)
  rw [h.lift he,lift_fields] at hh
  rw [hh]
  congr 1
  ext k
  have hm (w : Marked m n) : locale ((e.lift r).marks w) = σ (locale w) := hp _
  simp only [markedBill,Warp.link_apply,ticket,hits,List.length_map,List.map_map,
    Function.comp_def,hm]

end GaugeMap

end Reduction

end Kondo
