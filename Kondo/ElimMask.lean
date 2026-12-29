module

public import Kondo.ElimDual

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Noise

variable {I M L : Type} {d : I → I → ℝ} {f g : I → ℝ}
  {a b h k p q r s t u v w z : ℝ} {A B W : List I} {m : List M} {i x y : I}
variable {C U : I → I → ℝ} {J : I → Poly I M} {G : Input I M}
  {v₀ : Poly I M} {L₀ : Key I M}

variable [Fintype I] [Fintype M]

def sector (n : ℕ) (k : Key I M) : Prop := k.2.length % 2 = n

def InSector (n : ℕ) (P : Poly I M) : Prop := ∀ k ∈ P.support, sector n k

def sieve (n : ℕ) (G : Input I M) (k : Key I M) (A : List I) :=
  if (k.2.length + A.length) % 2 = n then G k A else 0

theorem Step.sieve (h : Step C U J G) (ho : ∀ i, InSector 1 (J i)) (n : ℕ) :
    Step C U J (sieve n G) := by
  constructor
  · intro k A B R
    simp only [Reduction.sieve,List.length_append,h.skew k A B R,add_comm A.length B.length]
    split <;> simp
  · intro k A hn
    exact h.finite k A (fun he => hn (by simp [Reduction.sieve,he]))
  intro k i
  funext A
  let z : ℝ := if (k.2.length + (A.length+1)) % 2 = n then 1 else 0
  have rem : remainder C (Reduction.sieve n G k) i A = z * remainder C (G k) i A := by
    have hh : cut C i A (Reduction.sieve n G k) = cut C i A (fun B => z • G k B) := by
      apply cut_congr
      intro B hB
      have hp : (k.2.length+B.length)%2 = (k.2.length+(A.length+1))%2 := by omega
      simp only [Reduction.sieve,hp,z,ite_smul,one_smul,zero_smul]
    rw [remainder,hh,cut_factor,remainder,mul_sub]
    simp [Reduction.sieve,List.length_cons,z,ite_mul]
  rw [rem,h.root]
  simp only [Pi.add_apply,mul_add,tailTest,layerTest,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro j _
    have hp : (k.2.length + 1 + A.length)%2 = (k.2.length+(A.length+1))%2 := by omega
    simp only [Reduction.sieve,tailKey,List.length_cons,hp,z]
    split <;> simp
  apply sum_congr rfl
  intro j hj
  have ht : j.2.length%2 = 1 := ho i j hj
  have hp : (k.2.length+(j.2.length + A.length))%2 = (k.2.length+(A.length+1))%2 := by omega
  simp only [Reduction.sieve,markKey,List.length_append,hp,z]
  split <;> simp

end Reduction

end Kondo
