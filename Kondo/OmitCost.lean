module

public import Kondo.TempoPhase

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

open Kondo.Gas

variable {X I : Type} {x : X} {f : Obs X} {T : Gas.Field X → I}
  {a b c d g u dt p t : ℝ} {Z : List X} {Y : List I} {C : I → I → ℝ}
  {A B H : Gas.State X Mark I}

def Paid (a : ℝ) (f : Obs X) := ∀ b, |f b| ≤ a

theorem Paid.pos (h : Paid a f) : 0 ≤ a := (abs_nonneg _).trans (h (blank _ _))

theorem Paid.atSlot (h : Paid a f) (x : X) (m : Mark) : Paid a (addAt x m f) := by
  intro b
  rw [addAt_apply]
  split
  · exact h _
  simpa using h.pos

theorem Paid.tagged (h : Paid a f) (l : List (Token X)) : Paid a (attach l f) := by
  induction l with
  | nil => exact h
  | cons i l ih => exact ih.atSlot _ _

/-- No price is placed on the fixed external word Y. -/
def Uniform (T : Gas.Field X → I) (Y : List I) (p d : ℝ) (A : Gas.State X Mark I) :=
  0 ≤ d ∧ ∀ ⦃a f⦄, Paid a f → ∀ W : List (Gas.Field X), |A f (W.map T ++ Y)| ≤ a*d*p^W.length

theorem Uniform.raise (h : Uniform T Y p d A) (hp : 0 ≤ p) (hb : d ≤ b) :
    Uniform T Y p b A := by
  refine ⟨h.1.trans hb,fun a f hf W => ?_⟩
  exact (h.2 hf W).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb hf.pos) (pow_nonneg hp _))

theorem Uniform.add (h : Uniform T Y p d A) (k : Uniform T Y p b B) :
    Uniform T Y p (d+b) (A+B) := by
  refine ⟨add_nonneg h.1 k.1,fun a f hf W => ?_⟩
  rw [LinearMap.add_apply,Pi.add_apply]
  exact (abs_add_le _ _).trans ((add_le_add (h.2 hf W) (k.2 hf W)).trans_eq (by ring))

theorem Uniform.zero (T : Gas.Field X → I) (Y : List I) (p : ℝ) :
    Uniform T Y p 0 0 := by
  refine ⟨le_rfl,fun _ _ _ _ => ?_⟩
  simp

def sweep (T : Gas.Field X → I) (dt g u : ℝ) (x : X) :
    Gas.State X Mark I →ₗ[ℝ] Gas.State X Mark I where
  toFun A := (quartic (dt*u) (twin T x true) (twin T x false)).comp
    ((sourceData T dt g 0).layer x A)
  map_add' A B := by rw [map_add,LinearMap.comp_add]
  map_smul' a A := by ext; simp

end Chrono

end Reduction

end Kondo
