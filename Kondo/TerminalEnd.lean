module

public import Kondo.TerminalBill

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

def extendRead {I M : Type} (Λ : (List I → ℝ) →ₗ[ℝ] ℝ)
    (G : List M → List I → ℝ) (k : Key I M) :=
  Λ (fun Y => G k.1 (k.2 ++ Y))

theorem map_evalF {D X : Type} (Λ : (X → ℝ) →ₗ[ℝ] ℝ) (P : D →₀ ℝ) (R : X → D → ℝ) :
    Λ (fun x => evalF P (R x)) = evalF P (fun k => Λ (fun x => R x k)) := by
  have he : (fun x => evalF P (R x)) = ∑ k ∈ P.support, P k • (fun x => R x k) := by
    funext x
    simp [evalF,Finsupp.sum]
  rw [he,map_sum]
  simp only [map_smul,smul_eq_mul,evalF,Finsupp.sum]

open Kondo.DOS

variable {m n : ℕ} {dt T s t q δ l u g : ℝ}
  {E : Levels (oneBody (cubeJ m))}
  {C U R : GridR m n} {V P Q : GridV m n}
  {D : Cube m → Cube m → ℝ}

abbrev LastState (m n : ℕ) := List (Marked m n) → List (Place m n) → ℝ

theorem AtScale.source (h : AtScale V dt q δ s) (z : Detailed E n dt T)
    (hd : TicketMap D) (ht : EndScale q δ s T) {G : LastState m n}
    (hg : Law dt (stage E n dt T s) id V G)
    (Λ : (List (Place m n) → ℝ) →ₗ[ℝ] ℝ)
    (hl : MarkTests (via locale D) q s (extendRead Λ G)) (i : Place m n) :
    |Λ (Wick.remainder (lastCov E dt T s V) (G []) i)| ≤ 128*amp s/4 := by
  have he : Wick.remainder (lastCov E dt T s V) (G []) i =
      ∑ j, lastMatrix E dt T s V i j •
        (fun Y => evalF (leftover V j) (insertions G id [] Y)) := by
    funext Y
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact hg.terminal (h.terminal z) z.step [] i Y
  rw [he,map_sum]
  simp only [map_smul,smul_eq_mul,map_evalF,insertions,List.append_nil,List.map_id]
  exact h.remainder_le z hd ht hl i

theorem AtScale.control {Z : Type} [Fintype Z] (h : AtScale V dt q δ s) (z : Detailed E n dt T)
    (hd : TicketMap D) (ht : EndScale q δ s T) {G : Z → LastState m n}
    (hg : ∀ e, Law dt (stage E n dt T s) id V (G e))
    (h₀ : ∀ e, |G e [] []| ≤ 1)
    (hl : ∀ Λ : (List (Place m n) → ℝ) →L[ℝ] ℝ,
      DualTest (fun e => G e []) (highPrice s) Λ →
        ∀ e, MarkTests (via locale D) q s (extendRead Λ.toLinearMap (G e)))
    (e : Z) (Y : List (Place m n)) :
    |G e [] Y| ≤ (highPrice s)^Y.length := by
  have ha := amp_pos h.1.scale
  have hx : highPrice s = 128*amp s + 128*amp s := by unfold highPrice;ring
  rw [hx]
  apply asym_coupled (U:=fun i => G i []) (h.noise z) (fun i => (hg i).skew [])
    (by positivity) (by positivity) h₀ _ e Y
  intro j i Λ hΛ
  rw [← hx] at hΛ
  exact h.source z hd ht (hg j) Λ.toLinearMap (hl Λ hΛ j) i

end Reduction

end Kondo
