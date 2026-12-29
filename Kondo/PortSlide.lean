module

public import Kondo.PortSector

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick

variable {I L M D : Type} {C U F : I → I → ℝ} {B : L → L → ℝ}
  {T : I → L} {A : D → L} {Z : I → D} {dt : ℝ} {i : I}
  {G : List M → List L → ℝ} {V J R : I → Poly I M}

variable [Fintype I] [Fintype M]

variable {P : Poly I M} {m : List M} {X : List I} {Y : List D} {k : Key I M}

theorem Law.layer (h : Law dt B T V G) (hp : InSector 1 P)
    (T' : I → L) (A : D → L) (Z : I → D) (m : List M) (Y : List D)
    (k : Key I M) (X : List I) :
    evalF P (insertions G T' (k.1++m) (k.2.map (A ∘ Z) ++ (X.map T' ++ Y.map A))) =
      (-1:ℝ)^k.2.length * layerTest P (window G T' A Z m Y) k X := by
  simp only [evalF,Finsupp.sum,layerTest,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  apply sum_congr rfl
  intro l hl
  have ho : (-1:ℝ)^(l.2.map T').length = -1 := by
    rw [List.length_map]
    exact sector_one (hp l hl)
  rw [insertions,(h.skew _).swap _ _ _ ho,List.length_map,mul_left_comm]
  simp only [window,markKey,List.append_assoc,List.map_append]

theorem Law.window_finite (h : Law dt B T V G) (hh : window G T A Z m Y k X ≠ 0) :
    k.1.length ≤ Fintype.card M ∧ k.2.length ≤ Fintype.card I := by
  have hl := h.finite _ _ hh
  rw [List.length_append] at hl
  have hs : Skew (fun W => G (k.1++m) (W ++ (X.map T ++ Y.map A))) :=
    fun P Q R => by
      simpa only [List.append_assoc] using h.skew (k.1++m) P Q (R ++ (X.map T ++ Y.map A))
  have hn := (hs.map (A ∘ Z)).nodup (A := k.2) hh
  exact ⟨by omega,hn.length_le_card⟩

theorem Law.window_skew (h : Law dt B T V G) (k : Key I M) :
    Skew (window G T A Z m Y k) := by
  intro P Q R
  have hs := (h.skew (k.1++m)).tail (k.2.map (A ∘ Z)) (P.map T) (Q.map T)
    (R.map T ++ Y.map A)
  simpa only [window,List.map_append,List.append_assoc,List.length_map] using hs

end Reduction

end Kondo
