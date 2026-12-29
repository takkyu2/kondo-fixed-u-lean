module

public import Kondo.WardTally
public import Kondo.WardMatch

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick

variable {I M D : Type} {C U d : I → I → ℝ} {V J P Q R : I → Poly I M}
  {G : Input I M} {X Y : Poly I M} {q p dt a b : ℝ} {i j : I} {m : List M}
  {A B L : List I} {k u : Key I M}
variable {e f : Warp I M}

namespace Warp

variable [Fintype I]

theorem Fits.join_eval (he : e.Fits C U d V) (dt : ℝ) (i : I) (l : Key I M → ℝ) :
    evalF (joined dt C V (e.fields i)) l =
      e.field i * evalF (joined dt C V i) (e.twist l) := by
  rw [joined_eval,joined_eval,← Equiv.sum_comp e.fields,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [he.cov,fixed_eval he.fixed,root]
  have h : (e.parity*e.field j)*(e.parity*e.field j) = 1 := e.root_sq j
  linear_combination (dt*e.field i * C i j * evalF (V j) (e.twist l)) * h

omit [Fintype I] in
theorem layer_eval (X : Poly I M) (G : Input I M) (u : Key I M) (A : List I) :
    layerTest X G u A = evalF X (fun k => G (markKey k u) (k.2++A)) := by
  simp only [layerTest,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

theorem Fits.layer (he : e.Fits C U d V) (ho : ∀ i, InSector 1 (V i))
    (dt : ℝ) (G : Input I M) (u : Key I M) (i : I) (A : List I) :
    layerTest (joined dt C V i) (e.pull G) u A = e.tally u (i::A) *
      layerTest (joined dt C V (e.fields i)) G (e.key u) (A.map e.fields) := by
  rw [layer_eval,layer_eval,he.join_eval,← mul_assoc,← evalF_factor]
  apply evalF_same
  intro k hk
  simp only [twist,pull,key_apply,markKey,List.map_append]
  have ht := e.tally_mark u i A (InSector.joined ho dt C i k hk)
  rw [markKey] at ht
  rw [ht]
  ring

theorem Fits.tail (he : e.Fits C U d V) (G : Input I M) (u : Key I M)
    (i : I) (A : List I) :
    tailTest U (e.pull G) u i A = e.tally u (i::A) *
      tailTest U G (e.key u) (e.fields i) (A.map e.fields) := by
  simp only [tailTest,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  conv_rhs => rw [← Equiv.sum_comp e.fields]
  apply sum_congr rfl
  intro j _
  rw [pull,e.tally_tail u i j A,he.pass]
  simp only [tailKey,key_apply,List.map_cons,List.length_map]
  ring

end Warp

end Reduction

end Kondo
