module

public import Kondo.BeamPay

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

open Kondo.Gas Kondo.Gas.Hub

variable {V : Type} [Fintype V] {o : V → ℕ} {n : ℕ} {k : Fin n}
  {l : Pick V n} {M : Set (Fin n)} {s : Finset (Fin n)} {L : List (Fin n)}
  {p w : Fin n → V → ℝ} {q : Fin n → Bool × Bool} {v : V → ℝ} {a b : ℝ}

variable {U : List (Beam V n)} {r : ℕ} (z : Lab V)

variable {δ d : ℝ} {x : Fog V n} {Y : List (Fog V n)}

structure Light (δ d : ℝ) (x : Fog V n) : Prop where
  price : rate x ≤ d
  total : fare x ≤ 1
  peak : ∀ k, rent (singleTime x k) ≤ δ

theorem tax_fogs (h : ∀ x ∈ Y, Light δ d x) : ((Y.map veil).map tax).prod ≤ 1 := by
  induction Y with
  | nil => exact le_rfl
  | cons x Y ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (mul_le_of_le_one_right (tax_nn _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))).trans
      ((veil_tax _).trans (h x (by simp)).total)

theorem Lab.cap_cost (hn : 0 < n) (hm : MildRow (z.dt n) z.g z.u 4) (l : Pick V n)
    (hy : ∀ x ∈ Y, Light δ d x) (hr : U.length + Y.length ≤ r) :
    |spread (z.value l) (U.map enc ++ Y.map veil)| ≤
      z.allowance r * (U.map rent).prod := by
  refine (z.gross hn hm l _ (r := r) (by simpa using hr)).trans ?_
  rw [List.map_append,List.prod_append,List.map_map]
  apply mul_le_mul_of_nonneg_left _ (z.allowance_pos _).le
  refine (mul_le_of_le_one_right (product_nn (fun b => tax_nn (enc b)) _) (tax_fogs hy)).trans ?_
  exact product_le (fun b => tax_nn (enc b)) (fun _ => tax_ray _ _ _) _

end Chrono

end Reduction

end Kondo
