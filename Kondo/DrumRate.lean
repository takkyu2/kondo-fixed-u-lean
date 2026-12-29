module

public import Kondo.DrumFree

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

theorem Derives.mono (ha : Derives o A a) (hb : a ≤ b) : Derives o A b :=
  fun F p hp hf x => (ha F p hp hf x).trans (mul_le_mul_of_nonneg_right hb hp)

structure Rates (o : V → ℕ) (A B : Op V) (p : ℝ) : Prop where
  nn : 0 ≤ p
  old : Derives o A 7
  new : Derives o (A+B) 7
  change : Derives o B (7*p)

theorem rates (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hw : ∀ i, ∑ l, |J i l| ≤ 6) (hu : 0 ≤ u) (hl : 2^20*u ≤ 1) :
    Rates o (kinetic o J) (onsite V u) (2^20*u) := by
  have hr := free_rate ho hj hw
  have ht := onsite_rate o hu
  exact ⟨by positivity,hr.mono (by norm_num),(hr.sum ht).mono (by linarith only [hl]),
    ht.mono (by linarith only [hu])⟩

def Trial (o : V → ℕ) (k : ℕ) (F : Op V →ₗ[ℝ] ℝ) (b : ℝ) :=
  ∀ W : List (Gas.Field V), W.length % 2 = 1 → W.length ≤ 2*k →
    |F (letters o W)| ≤ b * 512^W.length

end Chrono

end Reduction

end Kondo
