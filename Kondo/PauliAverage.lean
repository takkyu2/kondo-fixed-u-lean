module

public import Kondo.PauliPair

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas

variable {X I M : Type} {a : Dir} {d e : Bool} {x : X} {g u dt s q δ r : ℝ}
  {C U H : I → I → ℝ} {V P Q : I → Poly I M} {A B L : Poly I M} {k : Key I M}
  {F : Warp I M} {l : List (Token X)}

theorem Warp.turn_cost (F : Warp I M) (A : Poly I M) (w : Key I M → ℝ) :
    budgetF (F.turn A) w = budgetF A (fun k => w (F.key k)) := by
  have hs : (F.turn A).support ⊆ A.support.map F.key.toEmbedding := by
    intro k hk
    obtain ⟨x,rfl⟩ := F.key.surjective k
    refine mem_map.mpr ⟨x,Finsupp.mem_support_iff.mpr ?_,rfl⟩
    intro he
    exact Finsupp.mem_support_iff.mp hk (by rw [F.turn_at,he,mul_zero])
  rw [budgetF,Finsupp.sum_of_support_subset _ hs _ (by simp),sum_map]
  simp only [Equiv.coe_toEmbedding,Warp.turn_at,abs_mul,Warp.phase_abs,one_mul]
  rfl

def symPair (d : Bool) (a : Dir) (A : VertexPoly X) :=
  (1/2:ℝ) • (A + reflectPair d a A)

theorem sym_cost (d : Bool) (a : Dir) (A : VertexPoly X) {w : Key (Gas.Field X) (Token X) → ℝ}
    (hw : ∀ i, 0 ≤ w i) (he : ∀ k, w ((pauliWarp X d).key k) = w k) :
    budgetF (symPair d a A) w ≤ budgetF A w := by
  rw [symPair,budgetF_scale,abs_of_pos (by norm_num)]
  refine (mul_le_mul_of_nonneg_left (budgetF_add _ _ hw) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  simp only [reflectPair,budgetF_scale,pauli_abs,one_mul,Warp.turn_cost,he]
  linarith

theorem sym_scalar (d : Bool) (a : Dir) (A : VertexPoly X) (l : List (Token X)) :
    symPair d a A (l,[]) =
      (1/2) * (1 + pauliChar d (axis a) * pauliChar d (chargeSum l)) * A (l,[]) := by
  have hk : (pauliWarp X d).key (l,[]) = (l,[]) := by simp [Warp.key_apply,pauliWarp]
  have hm := (pauliWarp X d).turn_at A (l,[])
  rw [hk,pauli_scalar] at hm
  simp only [symPair,reflectPair,Finsupp.smul_apply,smul_eq_mul,Finsupp.add_apply,hm]
  ring

end Reduction

end Kondo
