module

public import Kondo.RateMove
public import Kondo.RateSpin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {X : Type} {dt s r a b : ℝ} {A B H U : Matrix X X ℝ} {d : X → X → ℝ}

def liftedDist (d : X → X → ℝ) (a : ℝ) (i j : Gas.Field X) := a*d i.2.1 j.2.1

theorem Travel.lift (hd : Travel d) (ha : 0 ≤ a) :
    Travel (liftedDist d a) :=
  ⟨fun i j => (hd.scale ha).nn i.2.1 j.2.1,fun i => (hd.scale ha).diag i.2.1,
    fun i j => (hd.scale ha).sym i.2.1 j.2.1,
    fun i j k => (hd.scale ha).tri i.2.1 j.2.1 k.2.1⟩

variable [Fintype X]

theorem amount_row (hd : Travel d) (ha : 0 ≤ a)
    (h : schur A ≤ b) (hu : schur (momentMatrix d A) ≤ s) (x : X) :
    ∑ y, |A x y| * (1+a*d x y) ≤ b+a*s := by
  refine le_trans ?_ (add_le_add ((Mesh.schur_row A x).trans h) (mul_le_mul_of_nonneg_left
    ((Mesh.schur_row _ x).trans hu) ha))
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  simp only [momentMatrix,Matrix.of_apply,abs_mul,abs_of_nonneg (hd.nn x y)]
  exact le_of_eq (by ring)

theorem amount_col (hd : Travel d) (ha : 0 ≤ a)
    (h : schur A ≤ b) (hu : schur (momentMatrix d A) ≤ s) (x : X) :
    ∑ y, |A y x| * (1+a*d x y) ≤ b+a*s := by
  refine le_trans ?_ (add_le_add ((Mesh.schur_col A x).trans h) (mul_le_mul_of_nonneg_left
    ((Mesh.schur_col _ x).trans hu) ha))
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  simp only [momentMatrix,Matrix.of_apply,abs_mul,abs_of_nonneg (hd.nn x y),hd.sym y x]
  exact le_of_eq (by ring)

theorem conduit_rows (hd : Travel d) (ha : 0 ≤ a)
    (h : schur A ≤ b) (hu : schur (momentMatrix d A) ≤ s) :
    Rows (conduit A) (liftedDist d a) (b+a*s) := by
  intro i
  exact (conduit_sum A i (fun y => 1+a*d i.2.1 y)).trans_le (amount_row hd ha h hu _)

theorem packet_rows (ht : 0 < dt) (hd : Travel d) (ha : 0 ≤ a)
    (h : schur A ≤ b) (hu : schur (momentMatrix d A) ≤ s) :
    Rows (fun i j => dt*packet dt A i j) (liftedDist d a) (b+a*s) := by
  rintro ⟨o,x,z⟩
  have he (e : ℝ) : dt*(e/dt) = e := mul_div_cancel₀ _ ht.ne'
  cases o <;> simp [packet,Gas.kernel,pairing,Gas.diagonalSpin,Gas.Field,Gas.Point,
    Fintype.sum_prod_type,raw,liftedDist,mul_ite,apply_ite abs,ite_mul,he,neg_ite]
  · exact amount_row hd ha h hu _
  exact amount_col hd ha h hu _

end Reduction

end Kondo
