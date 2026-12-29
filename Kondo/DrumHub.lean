module

public import Kondo.DrumCharge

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

open Slab

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y S : Op V} {a b p q r T g u : ℝ} {i j : V} {d t : Bool}
  {k n : ℕ} {F ω : Op V →ₗ[ℝ] ℝ} {x : Gas.Field V} {W U : List (Gas.Field V)}

theorem onsite_atom (o : V → ℕ) (i : V) (u : ℝ) (L : Atom)
    (hs : comm Kondo.charge L = a • L) :
    let X := jw o i * atSite i L
    jw o i * atSite i (comm (vertex 0 u) L) =
      (u/2*a) • (atSite i Kondo.charge * X + X * atSite i Kondo.charge) := by
  dsimp only
  rw [vertex,zero_smul,zero_add,comm_smul,comm_left,hs,mul_smul_comm,smul_mul_assoc,
    ← smul_add,smul_smul,lift_smul,lift_add,lift_mul,lift_mul,mul_smul_comm,mul_add,
    ← mul_assoc, jw_here, mul_assoc, mul_assoc]

theorem onsite_field (o : V → ℕ) (u : ℝ) (d : Bool) (i : V) (t : Bool) :
    let X := glyph o (d,i,t)
    comm (onsite V u) X = (u/2*(if d then 1 else -1)) •
      (atSite i Kondo.charge * X + X * atSite i Kondo.charge) := by
  dsimp only [onsite,glyph_eq]
  cases d
  · change comm _ (c o i t) = (u/2*(-1)) • _
    rw [total_c (vertex_even 0 u)]
    exact onsite_atom o i u (lower t) (by rw [charge_lower,neg_one_smul])
  · change comm _ (c o i t)ᵀ = (u/2*1) • _
    rw [total_ct (vertex_even 0 u)]
    simp only [orient,ite_true,c_trans]
    exact onsite_atom o i u (lower t)ᵀ (by rw [charge_raise,one_smul])

end Chrono

end Reduction

end Kondo
