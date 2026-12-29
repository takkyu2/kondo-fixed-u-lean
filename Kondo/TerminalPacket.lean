module

public import Kondo.MarchReach

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {I : Type} [Fintype I] [DecidableEq I]
  {C A B U H D Ω : Matrix I I ℝ}
  {b dt a s t : ℝ}

def stamp (dt : ℝ) (A : Matrix I I ℝ) := Matrix.of (weighted dt (packet dt A))

omit [Fintype I] [DecidableEq I] in
theorem stamp_flip (dt : ℝ) (A : Matrix I I ℝ) : (stamp dt A)ᵀ = -stamp dt A := by
  ext i j
  simp only [stamp,Matrix.transpose_apply,Matrix.of_apply,weighted,packet_flip dt A i j,
    Matrix.neg_apply,mul_neg]

omit [DecidableEq I] in
theorem stamp_left (hu : Uᵀ = U) (hc : A * U = U * A) (dt : ℝ) :
    conduit U * stamp dt A = stamp dt (U*A) := by
  ext i j
  rw [Matrix.mul_apply,conduit_apply]
  rcases i with ⟨o,x,z⟩
  rcases j with ⟨v,y,w⟩
  have hs (x y) : U x y = U y x :=
    congrArg (fun B : Matrix I I ℝ => B y x) hu
  cases o <;> cases v <;> by_cases hv : z=w <;>
    simp [stamp,weighted,packet,Gas.kernel,pairing,Gas.diagonalSpin,raw,hv,
      eq_comm (a:=w) (b:=z)]
  · simp only [Matrix.mul_apply,Finset.sum_div,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [← hc]
  simp only [Matrix.mul_apply,Finset.sum_div,mul_sum]
  exact sum_congr rfl fun i _ => by rw [hs x i]; ring

omit [DecidableEq I] in
theorem stamp_comm (hu : Uᵀ = U) (hc : A * U = U * A) (dt : ℝ) :
    stamp dt A * conduit U = conduit U * stamp dt A := by
  have he := congrArg Matrix.transpose (stamp_left hu hc dt)
  rw [transpose_mul,stamp_flip,conduit_sym hu,neg_mul,stamp_flip,neg_inj] at he
  rw [he,stamp_left hu hc]

omit [Fintype I] [DecidableEq I] in
theorem stamp_sub (dt : ℝ) (A B : Matrix I I ℝ) :
    stamp dt (A-B) = stamp dt A - stamp dt B := by
  have hx := packet_add dt (A-B) B
  rw [sub_add_cancel] at hx
  ext i j
  simp only [stamp,Matrix.of_apply,weighted,Matrix.sub_apply,hx,Pi.add_apply,mul_add,
    add_sub_cancel_right]

end Reduction

end Kondo
