module

public import Kondo.TieFour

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

variable {I X : Type} {C D : I → I → ℝ} {x y u v : I} {R : List I}
  {A B : Gas.Field X → Gas.Field X → ℝ} {Z : List X} {i : X} {b c : Bool}
  {W Y : List (Gas.Field X)} {f : Obs X} {φ : X → ℝ} {dt g h r a : ℝ}

def localForm (v : ℝ) (i : X) (G : List (Gas.Field X) → ℝ) (W : List (Gas.Field X)) :=
  (1-v/4)*G W + (v/2)*(G (countPair i true ++ W) + G (countPair i false ++ W))
    - v*G (quartet i ++ W)

theorem local_form (hc : ∀ x y, A y x = -A x y) (hi : i ∉ Z) (hw : Off i W) :
    quartic (dt*r) (twin id i true) (twin id i false) (expand id Z dt g r φ (both i A) f) W =
      localForm (dt*r) i (expand id Z dt g r φ A f) W := by
  change expand id Z dt g r φ (both i A) f W -
    dt*r*expand id Z dt g r φ (both i A) f (countPair i false ++ (countPair i true ++ W)) = _
  rw [expand_clear hi hw,expand_four hc hi hw,localForm]
  ring

theorem coincident_zero {G : List (Gas.Field X) → ℝ} (hg : Skew G) (i : X) (b c : Bool) :
    G (countPair i false ++ (countPair i true ++ ((true,i,c)::(false,i,b)::W))) = 0 := by
  by_contra h
  cases c <;> simpa [countPair] using hg.nodup h

theorem local_cross (hc : ∀ x y, A y x = -A x y) (hi : i ∉ Z) (hw : Off i W) (z : Dir) :
    (∑ b, sg (axis z) b * quartic (dt*r) (twin id i true) (twin id i false)
      (expand id Z dt g r φ (both i A) f) (legPair i z b ++ W)) =
    ∑ b, sg (axis z) b * expand id Z dt g r φ A f (legPair i z b ++ W) := by
  have he (b : Bool) :
      quartic (dt*r) (twin id i true) (twin id i false)
        (expand id Z dt g r φ (both i A) f) (legPair i z b ++ W) =
      expand id Z dt g r φ (both i A) f (legPair i z b ++ W) := by
    change _ - dt*r * expand id Z dt g r φ (both i A) f
      (countPair i false ++ (countPair i true ++ (legPair i z b ++ W))) = _
    exact sub_eq_self.mpr (mul_eq_zero_of_right _ (coincident_zero
      (expand_skew (dt:=dt) (g:=g) (φ:=φ) _ id r Z (both_flip hc i) f) i b (Gas.flip (axis z) b)))
  have hs := sg_trace (axis z)
  rw [ite_eq_right (axis_ne z)] at hs
  simp only [he]
  simp only [legPair,List.cons_append,List.nil_append,expand_leg hc hi hw,mul_sub,
    sum_sub_distrib,sub_eq_self]
  simpa only [mul_ite,ite_mul,Finset.sum_mul,zero_mul,mul_zero,one_mul] using
    congrArg (· * (1/2*expand id Z dt g r φ A f W)) hs

end Tied

end Reduction

end Kondo
