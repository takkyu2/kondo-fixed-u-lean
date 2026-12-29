module

public import Kondo.TieSow

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas Kondo.Gas.Hub

namespace Tied

variable {I X : Type} {C D : I → I → ℝ} {x y u v : I} {R : List I}
  {A B : Gas.Field X → Gas.Field X → ℝ} {Z : List X} {i : X} {b c : Bool}
  {W Y : List (Gas.Field X)} {f : Obs X} {φ : X → ℝ} {dt g h r a : ℝ}

theorem product_same {P Q G : List (Gas.Field X) → ℝ} (hi : i ∉ Z) (hy : Off i Y)
    (he : ∀ W, Off i W → P W = Q W - a * G W) :
    product4 id r Z P Y = product4 id r Z Q Y - a * product4 id r Z G Y := by
  induction Z generalizing Y with
  | nil => exact he _ hy
  | cons x Z ih =>
    obtain ⟨hx,hz⟩ : i ≠ x ∧ i ∉ Z := by simpa using hi
    simp only [product4_cons,quartic_at,twin,prependPair_at,id_eq,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul]
    rw [ih hz hy,ih hz (off_pair (off_pair hy (Ne.symm hx) _ _) (Ne.symm hx) _ _)]
    ring

theorem expand_same {D : Gas.Field X → Gas.Field X → ℝ} {U : List (Gas.Field X)}
    (hi : i ∉ Z)
    (he : ∀ P, Off i P → pf A (P++W) = pf B (P++Y) - a * pf D (P++U)) :
    expand id Z dt g r φ A f W =
      expand id Z dt g r φ B f Y - a * expand id Z dt g r φ D f U := by
  rw [← attach_nil f,← seed_read,← seed_read,← seed_read]
  apply product_same hi (by simp [Off])
  intro L hL
  apply sow_same hi hL
  simpa [readout] using he

def addHalf (i : X) (b : Bool) (A : Gas.Field X → Gas.Field X → ℝ) :=
  contact (true,i,b) (false,i,b) A

theorem off_notMem (h : Off i Y) (o b : Bool) : (o,i,b) ∉ Y := fun hm => h _ hm rfl

end Tied

end Reduction

end Kondo
