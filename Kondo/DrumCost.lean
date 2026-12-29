module

public import Kondo.DrumHub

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

theorem onsite_rate (o : V → ℕ) (hu : 0 ≤ u) : Derives o (onsite V u) (2^20*u) := by
  rintro F b hb hf ⟨d,i,t⟩
  rw [onsite_field]
  rw [map_smul,map_add,smul_eq_mul,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ u/2)]
  have hh : |(if d then 1 else -1 : ℝ)| = 1 := by cases d <;> norm_num
  rw [hh,mul_one]
  obtain ⟨h₁,h₂⟩ := hf.cost hb (d,i,t) i
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₁ h₂))
    (by positivity : 0 ≤ u/2)).trans_eq (by ring)

theorem Derives.sum (ha : Derives o A a) (hb : Derives o B b) :
    Derives o (A+B) (a+b) := by
  intro F p hp hf x
  have he : comm (A+B) (glyph o x) = comm A (glyph o x) + comm B (glyph o x) := by
    simp only [comm,add_mul,mul_add];abel
  rw [he,map_add,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ha _ _ hp hf x) (hb _ _ hp hf x))

end Chrono

end Reduction

end Kondo
