module

public import Kondo.DrumDiff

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

theorem Measured.pair (h : Measured ω o j b) (hu : U.length%2 = 1)
    (hw : W.length%2 = 1) (n : ℕ) :
    |testing ω j n (letters o U) (letters o W)| ≤ 2*b*512^U.length*512^W.length := by
  change |ω (Slab.pair _ _ _ * _)| ≤ _
  obtain ⟨L,hL,hl⟩ := adjoint_letters o U
  obtain ⟨R,hR,hr⟩ := adjoint_letters o W
  rw [Slab.pair,sub_mul,smul_mul_assoc,map_sub,map_smul,smul_eq_mul,hL,hR]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  refine (add_le_add (h.product (U := L) (by rw [hl]; exact hu) hw)
    (h.product hu (W := R) (by rw [hr];exact hw))).trans_eq ?_
  rw [hl,hr]
  ring

def OddCost (o : V → ℕ) (X : Op V) (b : ℝ) :=
  0 ≤ b ∧ ∀ (F : Op V →ₗ[ℝ] ℝ) (a : ℝ), 0 ≤ a →
    (∀ k, Trial o k F a) → |F X| ≤ a*b

theorem OddCost.pair (h : Measured ω o j b) (hb : 0 ≤ b)
    (hx : OddCost o X p) (hy : OddCost o Y q) (n : ℕ) :
    |testing ω j n X Y| ≤ (2*b*p)*q := by
  apply hy.2 _ _ (mul_nonneg (by positivity) hx.1)
  intro k W hw _
  have he := hx.2 ((testing ω j n).flip (letters o W)) (2*b*512^W.length) (by positivity)
    (fun _ U hu _ => (h.pair hu hw n).trans_eq (by ring))
  exact he.trans_eq (by ring)

end Chrono

end Reduction

end Kondo
