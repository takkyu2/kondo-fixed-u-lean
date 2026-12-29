module

public import Kondo.SiteRGVertex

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

def history (H : Gas.State X Mark I) (f : Obs X) (m : List (Token X)) := H (attach m f)

theorem slope4_at (C : I → I → ℝ) (z : I) (T : Gas.Field X → I)
    (dt u : ℝ) (x : X) (H : Gas.State X Mark I) (f : Obs X) (m : List (Token X))
    (Y : List I) :
    slope4 C z T (dt*u) x (H (attach m f)) Y =
      ∑ o : Bool, ∑ t : Bool, dt*C z (T (o,x,t)) *
        evalF (hubbard u (o,x,t)) (insertions (history H f) T m Y) := by
  simp only [slope4,grad4,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.comp_apply,
    Pi.smul_apply,smul_eq_mul,Pi.add_apply,twin,hit_at,prependPair_at,Fintype.sum_bool,
    hubbard,evalF_single,insertions,cubicWord,history,List.nil_append,List.map_cons,
    List.map_nil,List.cons_append,Bool.not_true,Bool.not_false,direction,ite_true,
    Bool.false_eq_true,ite_false]
  ring

theorem sign_swap (p : Gas.Tag) (F : Bool → ℝ) :
    (∑ t, F t) = ∑ t, F (flip p t) :=
  (Equiv.sum_comp (⟨flip p,flip p,flip_twice p,flip_twice p⟩ : Bool ≃ Bool) F).symm

end Reduction

end Kondo
