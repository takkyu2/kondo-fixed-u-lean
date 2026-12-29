module

public import Kondo.TieLimit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas Kondo.Gas.Hub

namespace Tied

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ}
variable {η : V → ℝ} {g u h dt : ℝ} {n : ℕ} {E : Levels (oneBody J)}
  {L : Slot V n → Slot V n → ℝ}

theorem records_grid (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) (hn : 0 < n) (E : Levels (oneBody J)) (η : V → ℝ) (g u h : ℝ)
    (U : V → Mono) :
    records Prod.snd (ticks V n) (rowStep T n) g u (fieldAmp Prod.snd η h (rowStep T n))
      (onGrid E T n) U [] =
      trace (sliceOp o J η g u T h n * Gas.packet U) / trace (heat (kinetic o J) T) := by
  have hw : Ordered Prod.snd (clock (rowStep T n)) (ticks V n) [] := by
    constructor <;> simp
  have e := records_trace (r := u) (g := g) (dt:=rowStep T n)
    (φ := fieldAmp Prod.snd η h (rowStep T n)) ho hj ht E U
    (tick_order _ _ (step_pos ht hn)) (tick_surface _ _).1 hw
  rw [product_factors _ _ _ _ _ _ _ ho] at e
  have he := time_product (kinetic o J) (piece η g u h (rowStep T n)) (rowStep T n) n
  rw [step_exact T hn,← neg_div] at he
  simpa only [onGrid,evalWord,List.map_nil,Wick.product_nil,gibbs,partitionQ,LinearMap.coe_mk,AddHom.coe_mk,
    selectQ,Bool.false_eq_true,↓reduceIte,one_mul,mul_one,heat,← mul_assoc,he,sliceOp,matrixProduct]
    using e

open Kondo.DOS

theorem contact_grid {m : ℕ} (ht : 0 < T) (hn : 0 < n)
    (E : Levels (oneBody (cubeJ m))) (φ : MeshBox m n → ℝ) (g u : ℝ) (U : Cube m → Mono) :
    gridValue E (ticks _ n) (rowStep T n) T g u φ (Gas.history Prod.snd (ticks _ n) U) =
      records Prod.snd (ticks _ n) (rowStep T n) g u φ (onGrid (selectModes (to_free E)) T n) U [] := by
  rw [records,on_grid E ht hn,marked_all _ (step_pos ht hn) (tick_surface _ _)]
  rfl

end Tied

end Reduction

end Kondo
