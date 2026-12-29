module

public import Kondo.SiteRGGradient

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Gas Kondo.Gas.Hub

variable {X L I M : Type} {dt u g : ℝ} {G : List I → ℝ}
  {C : I → I → ℝ} {B : L → L → ℝ} {φ : X → ℝ} {s : List X}
  {x : X} {a b : Fork I} {T : Gas.Field X → I} {f : Obs X}
variable {H : Gas.State X Mark I} {m : List (Token X)} {Y : List I}

theorem relay_at (C : I → I → ℝ) (z : I) (T : Gas.Field X → I)
    (dt g : ℝ) (φ : X → ℝ) (x : X) (H : Gas.State X Mark I) (f : Obs X)
    (m : List (Token X)) (Y : List I) :
    (sourceData T dt g φ).link C z x H (attach m f) Y =
      ∑ o : Bool, ∑ t : Bool, dt*C z (T (o,x,t)) *
        evalF (coupling g (o,x,t)) (insertions (history H f) T m Y) := by
  rw [Gas.Data.link_at,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [coupling,evalF_sum,evalF_single,Finset.mul_sum,Pi.add_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]
  conv_rhs =>
    enter [2,o]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  have h0 : (sourceData T dt g φ).fork x none = none := rfl
  rw [h0,show hit C z none = 0 by rfl,LinearMap.zero_apply,Pi.zero_apply,mul_zero,zero_add]
  apply sum_congr rfl
  intro a _
  conv_rhs =>
    rw [Fintype.sum_bool]
    lhs
    rw [sign_swap (axis a)]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  simp only [sourceData,Option.map_some,hit_at,history,insertions,rotate,direction,angle,
    Bool.false_eq_true,ite_true,ite_false,flip_twice,Bool.not_true,Bool.not_false,
    List.cons_append,List.nil_append,List.map_cons,List.map_nil,attach_cons]
  ring

end Reduction

end Kondo
