module

public import Kondo.GaugeCancel

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.DOS

variable {m n : ℕ} {dt T s t q δ l u g : ℝ}
  {E : Levels (oneBody (cubeJ m))}
  {C U : Place m n → Place m n → ℝ}
  {V P Q : Place m n → Poly (Place m n) (Marked m n)}
  {D : Cube m → Cube m → ℝ}
  {R : Place m n → Place m n → ℝ} {w : ℝ}

abbrev GridV (m n : ℕ) := Place m n → Poly (Place m n) (Marked m n)
abbrev GridR (m n : ℕ) := Place m n → Place m n → ℝ

def Begin (E : Levels (oneBody (cubeJ m))) (dt T q δ g u : ℝ) (P Q : GridV m n) :=
  Solved dt (hard E n dt T (descend 1)) (identityRow _) (travelPrice dt 1)
    q δ 1 (interaction g u) P Q

def Continue (E : Levels (oneBody (cubeJ m))) (dt T q δ s : ℝ) (V P Q : GridV m n) :=
  Solved dt (band E n dt T s (descend s)) (shutter m n dt s) (travelPrice dt s)
    q δ s V P Q

abbrev Feed (E : Levels (oneBody (cubeJ m))) (dt T q δ s : ℝ) (V : GridV m n) :=
  AtScale V dt q δ s ∧ SymmetricFlow E dt T V

theorem begin_flow (z : Detailed E n dt T)
    (hq : 0 < q) (hd : 0 < δ) (hδ : δ ≤ 1/2^29)
    (hg : |g| * q ≤ δ/2) (hu : |u| ≤ δ/2^102) :
    ∃ P Q : GridV m n, Begin E dt T q δ g u P Q ∧
      Feed E dt T q δ (descend 1) (push (identityRow _) Q) := by
  obtain ⟨P,Q,k,h⟩ := Warp.choose_both (first_account z hq hd hδ hg hu).1 (gate_first z)
  have hp : SymmetricFlow E dt T P := fun f hf => (h f (hf.entry g u)).1
  have hr : SymmetricFlow E dt T Q := fun f hf => (h f (hf.entry g u)).2.1
  have hs : SymmetricFlow E dt T (push (identityRow _) Q) := fun f hf => (h f (hf.entry g u)).2.2
  exact ⟨P,Q,k,k.initial z hg (hr.homogeneous z) (fun l hl _ => k.cancel hp z l hl)
    (hs.comm z),hs⟩

theorem continue_flow (z : Detailed E n dt T) (h : Feed E dt T q δ s V) :
    ∃ P Q : GridV m n, Continue E dt T q δ s V P Q ∧
      Feed E dt T q δ (descend s) (push (shutter m n dt s) Q) := by
  have hs := h.1.1.scale
  obtain ⟨P,Q,k,hk⟩ := Warp.choose_both h.1.1 (gate_grid z hs h.1.1.unit)
  have hp : SymmetricFlow E dt T P := fun f hf => (hk f (hf.fits h.2 hs)).1
  have hr : SymmetricFlow E dt T Q := fun f hf => (hk f (hf.fits h.2 hs)).2.1
  have hu : SymmetricFlow E dt T (push (shutter m n dt s) Q) :=
    fun f hf => (hk f (hf.fits h.2 hs)).2.2
  exact ⟨P,Q,k,k.regular z h.1.2 (hr.homogeneous z) (fun l hl _ => k.cancel hp z l hl)
    (hu.comm z),hu⟩

end Reduction

end Kondo
