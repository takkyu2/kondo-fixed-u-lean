module

public import Kondo.BreakSteps

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Impulse

open Kondo.Gas Kondo.DOS

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ} {w : V → ℝ} {g u h a dt : ℝ}
  {m n : ℕ} {E : Levels (oneBody J)}

open Kondo.Gas.Hub Tied

theorem value_trace (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (ht : 0 < T)
    (E : Levels (oneBody J)) (w : V → ℝ) (g u a : ℝ) (n : ℕ) (U : V → Mono) :
    val E w g u T a n U =
      trace (slices o J w g u T a n * Gas.packet U) / trace (heat (kinetic o J) T) := by
  have hn : 0 < n+1 := Nat.succ_pos _
  unfold val
  have hw : Ordered Prod.snd (clock (rowStep T (n+1))) (ticks V (n+1)) [] := by
    constructor <;> simp
  have e := records_trace (r := u) (g := g) (dt:=rowStep T (n+1))
    (φ := spike w a n) ho hj ht E U
    (tick_order _ _ (step_pos ht hn)) (tick_surface _ _).1 hw
  rw [spike_row ho J w g u a (step_pos ht hn) n] at e
  have he := split (kinetic o J) (Tied.piece w g u 0 (rowStep T (n+1)))
    (edge w g u a (rowStep T (n+1))) (rowStep T (n+1)) n
  rw [step_exact T hn,← neg_div] at he
  simpa only [onGrid,evalWord,List.map_nil,Wick.product_nil,gibbs,partitionQ,LinearMap.coe_mk,AddHom.coe_mk,
    selectQ,Bool.false_eq_true,↓reduceIte,one_mul,mul_one,heat,← mul_assoc,he,slices,Tied.matrixProduct]
    using e

end Impulse

end Reduction

end Kondo
