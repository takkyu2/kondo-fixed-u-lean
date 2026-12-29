module

public import Kondo.DrumNest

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

theorem adjoint_letters (o : V → ℕ) (U : List (Gas.Field V)) :
    ∃ W, (letters o U)ᵀ = letters o W ∧ W.length = U.length := by
  induction U with
  | nil =>
    refine ⟨[],?_,rfl⟩
    exact transpose_one
  | cons x U ih =>
    obtain ⟨W,hw,hl⟩ := ih
    obtain ⟨d,i,t⟩ := x
    refine ⟨W ++ [(!d,i,t)],?_,by simp [hl]⟩
    rw [letters_append,letters_one,letters_cons,transpose_mul,hw]
    congr 1
    change (orient d (c o i t))ᵀ = orient (!d) (c o i t)
    cases d <;> simp [orient]

def Measured (ω : Op V →ₗ[ℝ] ℝ) (o : V → ℕ) (j : V) (b : ℝ) :=
  ∀ U : List (Gas.Field V), U.length % 2 = 0 →
    |ω (letters o U * atSite j locZ)| ≤ b*512^U.length

theorem measured_gibbs (hw : Words o A (atSite j locZ) T g) :
    Measured (gibbs A T false) o j (2^51*g) := hw

theorem Measured.product (h : Measured ω o j b) (hu : U.length%2 = 1)
    (hw : W.length%2 = 1) :
    |ω (letters o U * letters o W * atSite j locZ)| ≤ b*512^U.length*512^W.length := by
  rw [← letters_append,mul_assoc,← pow_add,← List.length_append]
  exact h _ (by rw [List.length_append];omega)

end Chrono

end Reduction

end Kondo
