module

public import Kondo.ShellBound
public import Kondo.PortUpdate

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {X : Type} {dt : ℝ} {A B H U : Matrix X X ℝ}

def conduit (U : Matrix X X ℝ) : Matrix (Gas.Field X) (Gas.Field X) ℝ :=
  Matrix.of fun i j => if i.1 = j.1 ∧ i.2.2 = j.2.2 then U i.2.1 j.2.1 else 0

def packet (dt : ℝ) (A : Matrix X X ℝ) : Gas.Field X → Gas.Field X → ℝ :=
  Gas.kernel (raw dt A)

theorem packet_flip (dt : ℝ) (A : Matrix X X ℝ) (i j : Gas.Field X) :
    packet dt A j i = -packet dt A i j := pairing_skew _ _ _

theorem packet_add (dt : ℝ) (A B : Matrix X X ℝ) :
    packet dt (A+B) = packet dt A + packet dt B := by
  funext i j
  rcases i with ⟨o,x,a⟩
  rcases j with ⟨v,y,b⟩
  cases o <;> cases v <;> simp [packet,Gas.kernel,pairing,Gas.diagonalSpin,raw,add_div] <;>
    split <;> ring

theorem conduit_sym (h : Uᵀ = U) : (conduit U)ᵀ = conduit U := by
  ext i j
  simp only [Matrix.transpose_apply,conduit,Matrix.of_apply,eq_comm (a := j.1),
    eq_comm (a := j.2.2)]
  have he := congrArg (fun A : Matrix X X ℝ => A i.2.1 j.2.1) h
  exact congrArg (fun e : ℝ => if i.1 = j.1 ∧ i.2.2 = j.2.2 then e else 0) he

variable [Fintype X]

theorem conduit_apply (U : Matrix X X ℝ) (i : Gas.Field X) (f : Gas.Field X → ℝ) :
    ∑ j, conduit U i j * f j = ∑ y, U i.2.1 y * f (i.1,y,i.2.2) := by
  rcases i with ⟨o,x,a⟩
  simp [Gas.Field,Gas.Point,Fintype.sum_prod_type,conduit,ite_mul,ite_and]

theorem conduit_sum (U : Matrix X X ℝ) (i : Gas.Field X) (f : X → ℝ) :
    ∑ j, |conduit U i j| * f j.2.1 = ∑ y, |U i.2.1 y| * f y := by
  rcases i with ⟨o,x,a⟩
  simp [Gas.Field,Gas.Point,Fintype.sum_prod_type,conduit,apply_ite abs,ite_mul,ite_and]

theorem conduit_mul (A B : Matrix X X ℝ) :
    conduit (A*B) = conduit A * conduit B := by
  ext i j
  rw [Matrix.mul_apply,conduit_apply]
  simp only [conduit,Matrix.of_apply,Matrix.mul_apply,mul_ite,mul_zero]
  split <;> simp_all

theorem packet_split (he : A = H + U*B*Uᵀ) (dt : ℝ) :
    Division (packet dt A) (packet dt B) (packet dt H) (conduit U) := by
  refine ⟨packet_flip _ _,?_⟩
  intro i j
  rw [he,packet_add,Pi.add_apply]
  rw [conduit_apply]
  simp_rw [conduit_apply]
  rcases i with ⟨o,x,a⟩
  rcases j with ⟨v,y,b⟩
  cases o <;> cases v <;> simp [packet,Gas.kernel,pairing,Gas.diagonalSpin,raw,Matrix.mul_apply] <;>
    split <;> simp_all [Finset.sum_div,mul_sum,sum_mul]
  · rw [sum_comm]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring

end Reduction

end Kondo
