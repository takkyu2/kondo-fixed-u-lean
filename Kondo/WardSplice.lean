module

public import Kondo.WardCables
public import Kondo.WardOperations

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

theorem extend_phase (e : Warp I M) (m : List M) (k : Key I M) :
    e.phase (extendMark m k) = signs e.tag m * e.phase k := by
  simp only [extendMark,phase,signs_append]
  ring

theorem extend_twist (e : Warp I M) (l : Key I M → ℝ) (m : List M) (k : Key I M) :
    e.twist l (extendMark m k) =
    signs e.tag m * e.twist (fun x => l (extendMark (m.map e.marks) x)) k := by
  rw [twist,twist,extend_phase,mul_assoc]
  simp only [extendMark,key_apply,List.map_append]

def ordinary (e : Warp I M) (P Q : I → Poly I M) :=
  ∀ i l, evalF (Q (e.fields i)) l = e.field i * evalF (P i) (e.twist l)

theorem transport_splice (h : e.act V = V) (he : e.ordinary P Q) (i : I) (l : Key I M → ℝ) :
    evalF (splice (cables V (e.fields i)) Q) l =
      e.root i * evalF (splice (cables V i) P) (e.twist l) := by
  have hh := e.link_eval V i (fun k => evalF (Q k.2) (fun u => l (extendMark k.1 u)))
  rw [h] at hh
  rw [splice_eval,hh,splice_eval]
  apply congrArg (e.root i * ·)
  apply evalF_same
  intro k _
  simp only [link_apply,he _ _,extend_twist,evalF_factor]
  rw [← mul_assoc, mul_assoc (signs _ _),field_square,mul_one]

variable [Fintype I]

theorem Fits.free (he : e.Fits C U d V) :
    e.ordinary (mix U letter) (mix U letter) := by
  intro i l
  rw [mix_eval,mix_eval,← Equiv.sum_comp e.fields,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [he.pass]
  simp [twist,phase,key_apply,letter,evalF_single,mul_assoc]
  exact Or.inl (by ring)

theorem Fits.fire (he : e.Fits C U d V) (P : I → Poly I M) (dt : ℝ) :
    e.ordinary (mix (weighted dt C) P) (mix (weighted dt C) (e.act P)) := by
  intro i l
  rw [mix_eval,mix_eval,← Equiv.sum_comp e.fields,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [weighted,he.cov,act_eval,root,weighted]
  have hh : (e.parity*e.field j)*(e.parity*e.field j) = 1 := e.root_sq j
  linear_combination (dt * e.field i * C i j * evalF (P j) (e.twist l)) * hh

theorem Fits.push (he : e.Fits C U d V) (h : e.act Q = Q) : e.act (Reduction.push U Q) = Reduction.push U Q := by
  apply fixed_of
  intro i l
  simp only [Reduction.push,evalF_sum,evalF_scale]
  rw [← Equiv.sum_comp e.fields,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [he.pass,fixed_eval h,root,root]
  linear_combination (e.field i * e.parity * U j i * evalF (Q j) (e.twist l)) *
    e.field_square j

end Warp

end Reduction

end Kondo
