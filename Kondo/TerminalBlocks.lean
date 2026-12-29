module

public import Kondo.TerminalPacket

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

theorem conduit_le (h : schur A ≤ a) : ‖conduit A‖ ≤ a := by
  apply Mesh.from_rows ((schur_pos _).trans h)
  intro i
  have he := conduit_sum A i (fun _ => 1)
  simp only [mul_one] at he
  exact he.trans_le ((Mesh.schur_row _ _).trans h)

omit [Fintype I] in
theorem conduit_gap (A : Matrix I I ℝ) :
    1 - conduit A = conduit (1-A) := by
  ext ⟨o,x,z⟩ ⟨v,y,w⟩
  simp only [Matrix.sub_apply,conduit,Matrix.of_apply,Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

theorem stamp_le (hd : 0 < dt) (h : schur A ≤ a) : ‖stamp dt A‖ ≤ a := by
  apply Mesh.from_rows ((schur_pos _).trans h)
  rintro ⟨o,x,z⟩
  have he (e : ℝ) : dt*(e/dt) = e := mul_div_cancel₀ _ hd.ne'
  cases o <;> simp [stamp,weighted,packet,Gas.kernel,pairing,Gas.diagonalSpin,Gas.Field,Gas.Point,
    Fintype.sum_prod_type,raw,mul_ite,apply_ite abs,he,neg_ite]
  · exact (Mesh.schur_row _ _).trans h
  exact (Mesh.schur_col _ _).trans h

omit [DecidableEq I] in
theorem stamp_square (hd : 0 < dt) (ha : Mesh.Rows A a) (hb : Mesh.Rows Aᵀ a) :
    Mesh.Rows (stamp dt A)ᵀ a := by
  rintro ⟨o,x,z⟩
  have he (e : ℝ) : dt*(e/dt) = e := mul_div_cancel₀ _ hd.ne'
  rw [stamp_flip]
  cases o <;> simp [stamp,weighted,packet,Gas.kernel,pairing,Gas.diagonalSpin,Gas.Field,Gas.Point,
    Fintype.sum_prod_type,raw,mul_ite,ite_pow,he,neg_ite]
  · exact ha x
  exact hb x

omit [DecidableEq I] in
theorem conduit_square (ha : Mesh.Rows A a) : Mesh.Rows (conduit A) a := by
  rintro ⟨o,x,z⟩
  simpa [conduit,Gas.Field,Gas.Point,Fintype.sum_prod_type,ite_pow,ite_and] using ha x

theorem stamp_upper (hu : Uᵀ = U) (hc : A * U = U * A) (hd : 0 < dt)
    (h : schur ((1-U)*A) ≤ a) : ‖stamp dt A * (1-conduit U)‖ ≤ a := by
  rw [mul_sub,mul_one,stamp_comm hu hc,stamp_left hu hc,← stamp_sub,← show (1-U)*A = A-U*A by rw [sub_mul,one_mul]]
  exact stamp_le hd h

end Reduction

end Kondo
